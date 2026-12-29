import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s24662 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 27405621264) (lf 3589) (lf 3589)) (node (lf 10770135703634962) (lf 16795911120916) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 25473621) (lf 8601223407130636) (lf 25473621) (lf 25473621)) (node (lf 34023009005) (lf 8601230118017086) (lf 34023009005) (lf 34023009005))) (node (node (lf 13764332424324) (lf 21231582236) (lf 13764332424324) (lf 13764332424324)) (node (lf 50166427) (lf 31730751544) (lf 50166427) (lf 50166427)) (node (lf 124647) (lf 8388194101403668) (lf 124647) (lf 124647)) (lf 218397)) (node (node (lf 28628560531) (lf 8953894180286494) (lf 28628560531) (lf 28628560531)) (node (lf 8036632260609156) (lf 6626087655197704) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61707947) (lf 16240104992806) (lf 61707947) (lf 61707947)) (lf 215409)) (node (node (lf 25442841) (lf 14523736024072) (lf 25442841) (lf 25442841)) (node (lf 6020685853485730830) (lf 7329638200133644) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34022484709) (lf 8597929972496434) (lf 34022484709) (lf 34022484709)) (lf 34142485600))) (node (node (node (lf 83603) (lf 12527360030744) (lf 83603) (lf 83603)) (node (lf 15719492147) (lf 16795915315236) (lf 15719492147) (lf 15719492147)) (node (lf 63069) (lf 12938336301070) (lf 63069) (lf 63069)) (node (lf 6886012574028577854) (lf 9023998516062316) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 7610893) (lf 17478939338780) (lf 7610893) (lf 7610893)) (node (lf 17205419922586) (lf 17622165946428) (lf 17205419922586) (lf 17205419922586)) (node (lf 30722629) (lf 12254093272100) (lf 30722629) (lf 30722629)) (lf 199979)) (node (node (lf 48050839) (lf 17488066179118) (lf 48050839) (lf 48050839)) (node (lf 28104298121) (lf 14311925772296) (lf 28104298121) (lf 28104298121)) (node (lf 33349199) (lf 9023439365003302) (lf 33349199) (lf 33349199)) (lf 211325)) (node (node (lf 60115589) (lf 16247762769928) (lf 60115589) (lf 60115589)) (node (lf 21274129) (lf 9018625511934988) (lf 21274129) (lf 21274129)) (node (lf 31780407) (lf 16243326221368) (lf 31780407) (lf 31780407)) (lf 17475181228048))) (node (node (node (lf 43324037) (lf 12527360039960) (lf 43324037) (lf 43324037)) (node (lf 32930883237) (lf 28364533802) (lf 32930883237) (lf 32930883237)) (node (lf 8811378329097370) (lf 6907426805663764) (lf 8811378329097370) (lf 8811378329097370)) (lf 33881697)) (node (node (lf 27824823947) (lf 17482429013020) (lf 27824823947) (lf 27824823947)) (node (lf 17062194719) (lf 17624188387438) (lf 17062194719) (lf 17062194719)) (node (lf 29150759) (lf 6909078220601380) (lf 29150759) (lf 29150759)) (lf 202053)) (node (node (lf 29031214216) (lf 8880230121902134) (lf 29031214216) (lf 29031214216)) (node (lf 54367883) (lf 8317823746088968) (lf 54367883) (lf 54367883)) (node (lf 33873513) (lf 6697972791801898) (lf 33873513) (lf 33873513)) (lf 42778640)) (node (node (lf 84617) (lf 14526153000972) (lf 84617) (lf 84617)) (node (lf 109141) (lf 13075507343372) (lf 109141) (lf 109141)) (node (lf 17345860153) (lf 8316593774820412) (lf 17345860153) (lf 17345860153)) (lf 13765120637968))) (node (node (node (lf 43851399) (lf 14176638508056) (lf 43851399) (lf 43851399)) (node (lf 13081309170838) (lf 17622161227818) (lf 13081309170838) (lf 13081309170838)) (node (lf 65119) (lf 8597238751192084) (lf 65119) (lf 65119)) (lf 207763)) (node (node (lf 21242377) (lf 8738115021727774) (lf 21242377) (lf 21242377)) (node (lf 35395) (lf 9016838268655624) (lf 35395) (lf 35395)) (node (lf 65393381) (lf 9023164218658852) (lf 65393381) (lf 65393381)) (lf 217441)) (node (node (lf 5155429569463331854) (lf 8954175500646478) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 29717011085) (lf 8594763776269324) (lf 29717011085) (lf 29717011085)) (node (lf 64874163) (lf 9021515756511274) (lf 64874163) (lf 64874163)) (lf 21918957598)) (node (node (lf 16009741) (lf 29967806478) (lf 16009741) (lf 16009741)) (node (lf 6165082517612825622) (lf 7331424906542092) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 129787) (lf 8389848737566780) (lf 129787) (lf 129787)) (lf 12531118139408)))) (node (node (node (node (lf 69253) (lf 17344989535248) (lf 69253) (lf 69253)) (node (lf 47539859) (lf 15348377084964) (lf 47539859) (lf 47539859)) (node (lf 25473609) (lf 5992632319232014) (lf 25473609) (lf 25473609)) (node (lf 34560404157) (lf 8317831799152708) (lf 34560404157) (lf 34560404157))) (node (node (lf 11279883) (lf 24172846108) (lf 11279883) (lf 11279883)) (node (lf 49632923) (lf 34415116344) (lf 49632923) (lf 49632923)) (node (lf 120515) (lf 9023986704902164) (lf 120515) (lf 120515)) (lf 198949)) (node (node (lf 28635902613) (lf 24452820014) (lf 28635902613) (lf 28635902613)) (node (lf 60658375) (lf 11700579357704) (lf 60658375) (lf 60658375)) (node (lf 64109) (lf 8175715893671974) (lf 64109) (lf 64109)) (lf 199029)) (node (node (lf 18979) (lf 15349711927304) (lf 18979) (lf 18979)) (node (lf 27836386959) (lf 8596275604768780) (lf 27836386959) (lf 27836386959)) (node (lf 33484556981) (lf 8601228507404338) (lf 33484556981) (lf 33484556981)) (lf 20408446992))) (node (node (node (lf 3412485) (lf 17337741752344) (lf 3412485) (lf 3412485)) (node (lf 8202250789) (lf 14522670142502) (lf 8202250789) (lf 8202250789)) (node (lf 113355) (lf 8175712672446478) (lf 113355) (lf 113355)) (lf 34560925375)) (node (node (lf 37033092) (lf 17341768297500) (lf 37033092) (lf 37033092)) (node (lf 16017949) (lf 16246167885892) (lf 16017949) (lf 16017949)) (node (lf 64344805) (lf 8386134664569892) (lf 64344805) (lf 64344805)) (lf 208179)) (node (node (lf 48053911) (lf 8739492364062772) (lf 48053911) (lf 48053911)) (node (lf 31329723081) (lf 7331286930716680) (lf 31329723081) (lf 31329723081)) (node (lf 6597710727469374510) (lf 6697285597029418) (lf 6597710727469374510) (lf 6597710727469374510)) (lf 217469)) (node (node (lf 10351222040579618) (lf 14519710525452) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 25469513) (lf 6696731814679564) (lf 25469513) (lf 25469513)) (node (lf 65400551) (lf 16244131530808) (lf 65400551) (lf 65400551)) (lf 24441796624))) (node (node (node (lf 51714693) (lf 12389932099608) (lf 51714693) (lf 51714693)) (node (lf 32932981397) (lf 14525355555882) (lf 32932981397) (lf 32932981397)) (node (lf 32817757) (lf 8596276678510612) (lf 32817757) (lf 32817757)) (lf 33878625)) (node (node (lf 27690344074) (lf 33855422492) (lf 27690344074) (lf 27690344074)) (node (lf 97951) (lf 5216926054750216) (lf 97951) (lf 97951)) (node (lf 64872167) (lf 8386821859342372) (lf 64872167) (lf 64872167)) (lf 214345)) (node (node (lf 41760403) (lf 17341768319030) (lf 41760403) (lf 41760403)) (node (lf 10891856397) (lf 8319473013542920) (lf 10891856397) (lf 10891856397)) (node (lf 28627537) (lf 8316453919946794) (lf 28627537) (lf 28627537)) (lf 26212352024)) (node (node (lf 31182112904) (lf 15972885909516) (lf 31182112904) (lf 31182112904)) (node (lf 32940337861) (lf 16236615331852) (lf 32940337861) (lf 32940337861)) (node (lf 34559349465) (lf 7331843665856572) (lf 34559349465) (lf 34559349465)) (lf 21231582224))) (node (node (node (lf 70153) (lf 17337741787160) (lf 70153) (lf 70153)) (node (lf 16930540702870) (lf 14526162962482) (lf 16930540702870) (lf 16930540702870)) (node (lf 114335) (lf 14313536385044) (lf 114335) (lf 114335)) (lf 200969)) (node (node (lf 47001235) (lf 14040004859934) (lf 47001235) (lf 47001235)) (node (lf 11428729413) (lf 8313288260590600) (lf 11428729413) (lf 11428729413)) (node (lf 120427) (lf 9023988852385828) (lf 120427) (lf 120427)) (lf 200035)) (node (node (lf 15277104901262) (lf 17488066179168) (lf 15277104901262) (lf 15277104901262)) (node (lf 31867640461) (lf 8172963624921100) (lf 31867640461) (lf 31867640461)) (node (lf 16271074869) (lf 8390121199556650) (lf 16271074869) (lf 16271074869)) (lf 17480961031198)) (node (node (lf 8468059687) (lf 15352397864974) (lf 8468059687) (lf 8468059687)) (node (lf 126681) (lf 8598062311177228) (lf 126681) (lf 126681)) (node (lf 128755) (lf 8601229849581628) (lf 128755) (lf 128755)) (lf 17341499861008)))) (node (node (node (node (lf 99973) (lf 33855422480) (lf 99973) (lf 99973)) (node (lf 8527149196461202) (lf 15349719267364) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 31765017) (lf 5992769758186510) (lf 31765017) (lf 31765017)) (node (lf 34021423805) (lf 9023993147353156) (lf 34021423805) (lf 34021423805))) (node (node (lf 53287563) (lf 25189404) (lf 53287563) (lf 53287563)) (node (lf 65896115) (lf 14527776202812) (lf 65896115) (lf 65896115)) (node (lf 117349) (lf 11704337454116) (lf 117349) (lf 117349)) (lf 208165)) (node (node (lf 14592728181394) (lf 27674057774) (lf 14592728181394) (lf 14592728181394)) (node (lf 14112034373) (lf 7330049980126216) (lf 14112034373) (lf 14112034373)) (node (lf 34019330765) (lf 9020140830095398) (lf 34019330765) (lf 34019330765)) (lf 203659)) (node (node (lf 84643) (lf 15350785673224) (lf 84643) (lf 84643)) (node (lf 8389164252632206) (lf 6626088192068620) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8883537143515348) (lf 13494268229688) (lf 8883537143515348) (lf 8883537143515348)) (lf 12527360028688))) (node (node (node (lf 5511685) (lf 6414433812757528) (lf 5511685) (lf 5511685)) (node (lf 15718443557) (lf 14525086070822) (lf 15718443557) (lf 15718443557)) (node (lf 128735) (lf 9020137608869902) (lf 128735) (lf 128735)) (lf 9024756338244798)) (node (node (lf 53549700) (lf 14595394670620) (lf 53549700) (lf 53549700)) (node (lf 21732013664284) (lf 16248993536104) (lf 21732013664284) (lf 21732013664284)) (node (lf 62245573) (lf 13078728568868) (lf 62245573) (lf 62245573)) (lf 205113)) (node (node (lf 14955029) (lf 14592713467956) (lf 14955029) (lf 14955029)) (node (lf 8177095005538440) (lf 8597924335351816) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 34154075366) (lf 13079533875242) (lf 34154075366) (lf 34154075366)) (lf 213375)) (node (node (lf 60649127) (lf 14522663326732) (lf 60649127) (lf 60649127)) (node (lf 54893772) (lf 8315212942824460) (lf 54893772) (lf 54893772)) (node (lf 66973415) (lf 16248963387448) (lf 66973415) (lf 66973415)) (lf 28476192784))) (node (node (node (lf 6907426824589445) (lf 7190139271932952) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 16792832788628) (lf 15971283161130) (lf 16792832788628) (lf 16792832788628)) (node (lf 24418845) (lf 11702189970452) (lf 24418845) (lf 24418845)) (lf 67500793)) (node (node (lf 4464141) (lf 17488603052060) (lf 4464141) (lf 4464141)) (node (lf 66944671) (lf 9638995040264) (lf 66944671) (lf 66944671)) (node (lf 60657319) (lf 8386959298296868) (lf 60657319) (lf 60657319)) (lf 214357)) (node (node (lf 79499) (lf 14045642004552) (lf 79499) (lf 79499)) (node (lf 31864494795) (lf 9023985094289416) (lf 31864494795) (lf 31864494795)) (node (lf 25305976199248) (lf 7331428933073962) (lf 25305976199248) (lf 25305976199248)) (lf 51141660)) (node (node (lf 61691531) (lf 16795909023756) (lf 61691531) (lf 61691531)) (node (lf 32939281045) (lf 6697968765270028) (lf 32939281045) (lf 32939281045)) (node (lf 17144231350488) (lf 8598481070491708) (lf 17144231350488) (lf 17144231350488)) (lf 24441805840))) (node (node (node (lf 9293625257364484) (lf 8954168252889112) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 16255314457) (lf 16797529598002) (lf 16255314457) (lf 16255314457)) (node (lf 58983) (lf 7331288541329428) (lf 58983) (lf 58983)) (lf 199949)) (node (node (lf 7121154581) (lf 8951007962242078) (lf 7121154581) (lf 7121154581)) (node (lf 28642218693) (lf 8313700577454088) (lf 28642218693) (lf 28642218693)) (node (lf 62773995) (lf 7330054006658086) (lf 62773995) (lf 62773995)) (lf 201065)) (node (node (lf 7824008685366414) (lf 15343269451784) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8318658068976780) (lf 9017388561344524) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 16271059509) (lf 14317562916914) (lf 16271059509) (lf 16271059509)) (lf 24201969716)) (node (node (lf 14914706987) (lf 17622153887758) (lf 14914706987) (lf 14914706987)) (node (lf 108183) (lf 8598474628040716) (lf 108183) (lf 108183)) (node (lf 17346910781) (lf 9023992073611324) (lf 17346910781) (lf 17346910781)) (lf 17341768297488)))) (node (node (node (node (lf 99975) (lf 17488603052048) (lf 99975) (lf 99975)) (node (lf 7664330261) (lf 15352403632164) (lf 7664330261) (lf 7664330261)) (node (lf 65385161) (lf 6626363338413070) (lf 65385161) (lf 65385161)) (node (lf 8918858818762940) (lf 8390129521055848) (lf 8918858818762940) (lf 8918858818762940))) (node (node (lf 44906123) (lf 14042952394780) (lf 44906123) (lf 44906123)) (node (lf 65889963) (lf 16383604743228) (lf 65889963) (lf 65889963)) (node (lf 27576869) (lf 8174478674646052) (lf 27576869) (lf 27576869)) (lf 204071)) (node (node (lf 14433815) (lf 33317503022) (lf 14433815) (lf 14433815)) (node (lf 14112033289) (lf 9018899852973064) (lf 14112033289) (lf 14112033289)) (node (lf 33885115596) (lf 8317827772620838) (lf 33885115596) (lf 33885115596)) (lf 215971)) (node (node (lf 84517) (lf 15352396292104) (lf 84517) (lf 84517)) (node (lf 21274189) (lf 8174200575511564) (lf 21274189) (lf 21274189)) (node (lf 8883330578753716) (lf 16380497262648) (lf 8883330578753716) (lf 8883330578753716)) (lf 14588952195088))) (node (node (node (lf 18098693) (lf 10878103600152) (lf 18098693) (lf 18098693)) (node (lf 15719492117) (lf 16246160021542) (lf 15719492117) (lf 15719492117)) (node (lf 108187) (lf 6274108103346196) (lf 108187) (lf 108187)) (lf 33881725)) (node (node (lf 10615529999) (lf 17069842143260) (lf 10615529999) (lf 10615529999)) (node (lf 66419381) (lf 16386966215788) (lf 66419381) (lf 66419381)) (node (lf 60132005) (lf 16377276035108) (lf 60132005) (lf 60132005)) (lf 209815)) (node (node (lf 20574709896) (lf 8883528388374580) (lf 20574709896) (lf 20574709896)) (node (lf 20748875) (lf 7331836686534664) (lf 20748875) (lf 20748875)) (node (lf 17486886587598) (lf 16240641863722) (lf 17486886587598) (lf 17486886587598)) (lf 51132432)) (node (node (lf 85669) (lf 29967282188) (lf 85669) (lf 85669)) (node (lf 109267) (lf 6626912825795596) (lf 109267) (lf 109267)) (node (lf 127609) (lf 17624968783928) (lf 127609) (lf 127609)) (lf 34124347408))) (node (node (node (lf 10231303) (lf 7191376222523416) (lf 10231303) (lf 10231303)) (node (lf 8470687271) (lf 16383600024618) (lf 8470687271) (lf 8470687271)) (node (lf 66435789) (lf 9018901463585812) (lf 66435789) (lf 66435789)) (lf 201607)) (node (node (lf 21242383) (lf 17475986545694) (lf 21242383) (lf 21242383)) (node (lf 97981) (lf 7327988395808776) (lf 97981) (lf 97981)) (node (lf 12674634408839240) (lf 8388196248887332) (lf 12674634408839240) (lf 12674634408839240)) (lf 214359)) (node (node (lf 8194894349) (lf 17344721109068) (lf 8194894349) (lf 8194894349)) (node (lf 29717011141) (lf 9776970865676) (lf 29717011141) (lf 29717011141)) (node (lf 32303731) (lf 8598066337709098) (lf 32303731) (lf 32303731)) (lf 33874049052)) (node (node (lf 28595749) (lf 15346492262414) (lf 28595749) (lf 28595749)) (node (lf 8599858840176788) (lf 8316449893414924) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33356411) (lf 8388199470112828) (lf 33356411) (lf 33356411)) (lf 25189392))) (node (node (node (lf 27017941639) (lf 13765120637980) (lf 27017941639) (lf 27017941639)) (node (lf 21456597838872) (lf 28369779768) (lf 21456597838872) (lf 21456597838872)) (node (lf 120549) (lf 9020138414176276) (lf 120549) (lf 120549)) (lf 199957)) (node (node (lf 4973805503337735172) (lf 17063668138014) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 30791801541) (lf 7329637663262728) (lf 30791801541) (lf 30791801541)) (node (lf 65920747) (lf 8596691411293222) (lf 65920747) (lf 65920747)) (lf 197999)) (node (node (lf 8139281) (lf 14522125405192) (lf 8139281) (lf 8139281)) (node (lf 14919441935) (lf 11288799365132) (lf 14919441935) (lf 14919441935)) (node (lf 34022484723) (lf 17616110383154) (lf 34022484723) (lf 34022484723)) (lf 17341778556982)) (node (node (lf 14910508559) (lf 14525081352212) (lf 14910508559) (lf 14910508559)) (node (lf 126663) (lf 8319473550413836) (lf 126663) (lf 126663)) (node (lf 6849983639570135100) (lf 8317830993846334) (lf 6849983639570135100) (lf 6849983639570135100)) (lf 26868748304))))) (node (node (node (node (node (lf 5639) (lf 17069842143248) (lf 5639) (lf 5639)) (node (lf 10774259140945442) (lf 17620544847892) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 23374409) (lf 9023435875342348) (lf 23374409) (lf 23374409)) (node (lf 34023008957) (lf 9023442586228798) (lf 34023008957) (lf 34023008957))) (node (node (lf 71179) (lf 17063668104220) (lf 71179) (lf 71179)) (node (lf 49637035) (lf 31733897272) (lf 49637035) (lf 49637035)) (node (lf 118467) (lf 8601224480872468) (lf 118467) (lf 118467)) (lf 220445)) (node (node (lf 28635900563) (lf 8954169058195486) (lf 28635900563) (lf 28635900563)) (node (lf 8036632797480068) (lf 7329775102217224) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 121453) (lf 6697972254930982) (lf 121453) (lf 121453)) (lf 216433)) (node (node (lf 25442833) (lf 28355620872) (lf 25442833) (lf 25442833)) (node (lf 28105873039) (lf 8174063136557068) (lf 28105873039) (lf 28105873039)) (node (lf 34022484693) (lf 9020142440708146) (lf 34022484693) (lf 34022484693)) (lf 17350645315704))) (node (node (node (lf 99987) (lf 14039194286104) (lf 99987) (lf 99987)) (node (lf 7126927893) (lf 16797525927972) (lf 7126927893) (lf 7126927893)) (node (lf 63051) (lf 16236883767310) (lf 63051) (lf 63051)) (node (lf 6886012574026480702) (lf 9023998784497774) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 20193805) (lf 13768341875740) (lf 20193805) (lf 20193805)) (node (lf 17205148865690) (lf 15971288404030) (lf 17205148865690) (lf 17205148865690)) (node (lf 30722597) (lf 6626916047021092) (lf 30722597) (lf 30722597)) (lf 197939)) (node (node (lf 41758355) (lf 17488603052078) (lf 41758355) (lf 41758355)) (node (lf 31327621829) (lf 16236078460936) (lf 31327621829) (lf 31327621829)) (node (lf 33349167) (lf 8601364335746086) (lf 33349167) (lf 33349167)) (lf 212349)) (node (node (lf 15692243223684) (lf 16795907975176) (lf 15692243223684) (lf 15692243223684)) (node (lf 21273161) (lf 6274519346467852) (lf 21273161) (lf 21273161)) (node (lf 33353271) (lf 16793084132408) (lf 33353271) (lf 33353271)) (lf 21214279696))) (node (node (node (lf 51712645) (lf 20426284056) (lf 51712645) (lf 51712645)) (node (lf 32930883221) (lf 29975146538) (lf 32930883221) (lf 32930883221)) (node (lf 113245) (lf 7329639273875476) (lf 113245) (lf 113245)) (lf 33880697)) (node (node (lf 27824823943) (lf 28479367196) (lf 27824823943) (lf 27824823943)) (node (lf 17062190623) (lf 17624990548084) (lf 17062190623) (lf 17062190623)) (node (lf 62771943) (lf 7331290688813092) (lf 62771943) (lf 62771943)) (lf 204101)) (node (node (lf 29031213192) (lf 14043226085430) (lf 29031213192) (lf 29031213192)) (node (lf 8247326714725514) (lf 8388192490790920) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29151825) (lf 6909079025907754) (lf 29151825) (lf 29151825)) (lf 51167248)) (node (node (lf 119461) (lf 14527763619852) (lf 119461) (lf 119461)) (node (lf 15725791765) (lf 13487825776652) (lf 15725791765) (lf 15725791765)) (node (lf 6777925770117435480) (lf 8386962519522364) (lf 6777925770117435480) (lf 6777925770117435480)) (lf 14039999593488))) (node (node (node (lf 52240007) (lf 14588955371544) (lf 52240007) (lf 52240007)) (node (lf 16930540709030) (lf 28366630962) (lf 16930540709030) (lf 16930540709030)) (node (lf 48671) (lf 9019451219403796) (lf 48671) (lf 48671)) (lf 209815)) (node (node (lf 13380115) (lf 8878852511131678) (lf 13380115) (lf 13380115)) (node (lf 101059) (lf 5991119685426184) (lf 101059) (lf 101059)) (node (lf 61197001) (lf 8390120394250276) (lf 61197001) (lf 61197001)) (lf 218465)) (node (node (lf 21381328527) (lf 17070915895380) (lf 21381328527) (lf 21381328527)) (node (lf 31864494733) (lf 5780426305054732) (lf 31864494733) (lf 31864494733)) (node (lf 65922739) (lf 8319477576945706) (lf 65922739) (lf 65922739)) (lf 26213924894)) (node (node (lf 28604965) (lf 14525079779342) (lf 28604965) (lf 28604965)) (node (lf 111315) (lf 8175849842965516) (lf 111315) (lf 111315)) (node (lf 66975475) (lf 8600954971672636) (lf 66975475) (lf 66975475)) (lf 14180391872528)))) (node (node (node (node (lf 71301) (lf 28479367184) (lf 71301) (lf 71301)) (node (lf 63793843) (lf 28362960932) (lf 63793843) (lf 63793843)) (node (lf 31769177) (lf 6625951021549582) (lf 31769177) (lf 31769177)) (node (lf 34560400093) (lf 8601230923323460) (lf 34560400093) (lf 34560400093))) (node (node (lf 37558923) (lf 24441805852) (lf 37558923) (lf 37558923)) (node (lf 65895083) (lf 34418262072) (lf 65895083) (lf 65895083)) (node (lf 120483) (lf 11429459545124) (lf 120483) (lf 120483)) (lf 199973)) (node (node (lf 28635900549) (lf 14183076237358) (lf 28635900549) (lf 28635900549)) (node (lf 60661447) (lf 6626362533106696) (lf 60661447) (lf 60661447)) (node (lf 55885) (lf 8316453383075878) (lf 55885) (lf 55885)) (lf 200053)) (node (node (lf 20003) (lf 14525346642952) (lf 20003) (lf 20003)) (node (lf 32132404879) (lf 9018488072980492) (lf 32132404879) (lf 32132404879)) (node (lf 33484548789) (lf 9023440975616050) (lf 33484548789) (lf 33484548789)) (lf 10878086295568))) (node (node (node (lf 5509637) (lf 17475181230104) (lf 5509637) (lf 5509637)) (node (lf 8202250773) (lf 15347303863334) (lf 8202250773) (lf 8202250773)) (node (lf 128733) (lf 8316450161850382) (lf 128733) (lf 128733)) (lf 34291441343)) (node (node (lf 27417449604) (lf 17479207775260) (lf 27417449604) (lf 27417449604)) (node (lf 32799285) (lf 15972903735376) (lf 32799285) (lf 32799285)) (node (lf 61196997) (lf 8597240898675748) (lf 61196997) (lf 61196997)) (lf 214327)) (node (node (lf 48049799) (lf 14042957649972) (lf 48049799) (lf 48049799)) (node (lf 31327621769) (lf 8175711867140104) (lf 31327621769) (lf 31327621769)) (node (lf 34288293583) (lf 8315766725174314) (lf 34288293583) (lf 34288293583)) (lf 219517)) (node (node (lf 10351220965000198) (lf 15346491738124) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 21271057) (lf 6907838048785420) (lf 21271057) (lf 21271057)) (node (lf 65400503) (lf 17618526308408) (lf 65400503) (lf 65400503)) (lf 26862434320))) (node (node (node (lf 43330181) (lf 8738114216421400) (lf 43330181) (lf 43330181)) (node (lf 32930876053) (lf 15349989276714) (lf 32930876053) (lf 32930876053)) (node (lf 25475613) (lf 9018489146722324) (lf 25475613) (lf 25475613)) (lf 34560932601)) (node (node (lf 27690344070) (lf 34124382236) (lf 27690344070) (lf 27690344070)) (node (lf 130751) (lf 5779876012365832) (lf 130751) (lf 130751)) (node (lf 62770887) (lf 8597928093448228) (lf 62770887) (lf 62770887)) (lf 210255)) (node (node (lf 41760395) (lf 17479207796790) (lf 41760395) (lf 41760395)) (node (lf 14651005453) (lf 8390116636153864) (lf 14651005453) (lf 14651005453)) (node (lf 33872465) (lf 8386822664648746) (lf 33872465) (lf 33872465)) (lf 17343520503832)) (node (node (lf 87595) (lf 16246153205772) (lf 87595) (lf 87595)) (node (lf 29181184661) (lf 16374054809612) (lf 29181184661) (lf 29181184661)) (node (lf 9024343486091480) (lf 8176268602279996) (lf 9024343486091480) (lf 9024343486091480)) (lf 17063668104208))) (node (node (node (lf 9804456457) (lf 17475181264920) (lf 9804456457) (lf 9804456457)) (node (lf 7664855577) (lf 15971285258290) (lf 7664855577) (lf 7664855577)) (node (lf 33866321) (lf 16237689073684) (lf 33866321) (lf 33866321)) (lf 204041)) (node (node (lf 7400970914441363) (lf 8880501778585630) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5840188786643076100) (lf 5991532002289672) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29153899) (lf 11704605889574) (lf 29153899) (lf 29153899)) (lf 207203)) (node (node (lf 15281266963606) (lf 17488603052128) (lf 15281266963606) (lf 15281266963606)) (node (lf 8318658068976836) (lf 8313701114325004) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 15733664309) (lf 9023439901874218) (lf 15733664309) (lf 15733664309)) (lf 42778670)) (node (node (lf 6319525391) (lf 15972886433806) (lf 6319525391) (lf 6319525391)) (node (lf 111255) (lf 7331837223405580) (lf 111255) (lf 111255)) (node (lf 128747) (lf 9023442317793340) (lf 128747) (lf 128747)) (lf 14043220831248)))) (node (node (node (node (lf 71303) (lf 34124382224) (lf 71303) (lf 71303)) (node (lf 92725) (lf 14525353983012) (lf 92725) (lf 92725)) (node (lf 56994505) (lf 6626088460504078) (lf 56994505) (lf 56994505)) (node (lf 9024618900871356) (lf 9023170124238928) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 40705675) (lf 33317477404) (lf 40705675) (lf 40705675)) (node (lf 50157211) (lf 15971287879740) (lf 50157211) (lf 50157211)) (node (lf 28627557) (lf 6626366291203108) (lf 28627557) (lf 28627557)) (lf 197927)) (node (node (lf 7471476828873860) (lf 17344989535278) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 14114132549) (lf 8174474916549640) (lf 14114132549) (lf 14114132549)) (node (lf 17349179197644) (lf 8316590822030374) (lf 17349179197644) (lf 17349179197644)) (lf 211321)) (node (node (lf 85667) (lf 14311926571016) (lf 85667) (lf 85667)) (node (lf 8389164252630158) (lf 6696456936770572) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8883537143515316) (lf 14318905096248) (lf 8883537143515316) (lf 8883537143515316)) (lf 13764315328528))) (node (node (node (lf 9705989) (lf 7047752515075096) (lf 9705989) (lf 9705989)) (node (lf 15718443541) (lf 15349719791654) (lf 15718443541) (lf 15718443541)) (node (lf 114331) (lf 8386956345506830) (lf 114331) (lf 114331)) (lf 8989227831901374)) (node (node (lf 73231) (lf 26868748316) (lf 73231) (lf 73231)) (node (lf 96949) (lf 16386432490600) (lf 96949) (lf 96949)) (node (lf 62245541) (lf 14315683868708) (lf 62245541) (lf 62245541)) (lf 207161)) (node (node (lf 7656974857) (lf 17066620928052) (lf 7656974857) (lf 7656974857)) (node (lf 8177644761352328) (lf 9020136803563528) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32139496654) (lf 13491852308522) (lf 32139496654) (lf 32139496654)) (lf 215423)) (node (node (lf 60640903) (lf 14523737072652) (lf 60640903) (lf 60640903)) (node (lf 54893768) (lf 8385581687526412) (lf 54893768) (lf 54893768)) (node (lf 66973367) (lf 16386939738168) (lf 66973367) (lf 66973367)) (lf 25180176))) (node (node (node (lf 69127) (lf 12527371054104) (lf 69127) (lf 69127)) (node (lf 93751) (lf 15972893773866) (lf 93751) (lf 93751)) (node (lf 32815645) (lf 6626364143719444) (lf 32815645) (lf 32815645)) (lf 34560669944)) (node (node (lf 10876100109) (lf 14177439079454) (lf 10876100109) (lf 10876100109)) (node (lf 50163359) (lf 6624300948789256) (lf 50163359) (lf 50163359)) (node (lf 8671741968485542) (lf 9020278000614436) (lf 8671741968485542) (lf 8671741968485542)) (lf 217429)) (node (node (lf 7612941) (lf 14595397822536) (lf 7612941) (lf 7612941)) (node (lf 28105348749) (lf 5780013988191244) (lf 28105348749) (lf 28105348749)) (node (lf 25305976197200) (lf 8175853869497386) (lf 25305976197200) (lf 25305976197200)) (lf 24201947164)) (node (node (lf 31451858058) (lf 17620542750732) (lf 31451858058) (lf 31451858058)) (node (lf 8600134121530564) (lf 6909074999375884) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17625670865112) (lf 9020693538703420) (lf 17625670865112) (lf 17625670865112)) (lf 26862443536))) (node (node (node (lf 9293625259201030) (lf 21218475036) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 21448141334552) (lf 17622163324978) (lf 21448141334552) (lf 21448141334552)) (node (lf 58947) (lf 8316450967156756) (lf 58947) (lf 58947)) (lf 203021)) (node (node (lf 11416121877) (lf 14589760677918) (lf 11416121877) (lf 11416121877)) (node (lf 27567426181) (lf 9017388024473608) (lf 27567426181) (lf 27567426181)) (node (lf 65919723) (lf 8174478943081510) (lf 65919723) (lf 65919723)) (lf 204137)) (node (node (lf 8141337) (lf 15343537888264) (lf 8141337) (lf 8141337)) (node (lf 8318657665534092) (lf 5851894561392652) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 16807930421) (lf 16241715605554) (lf 16807930421) (lf 16807930421)) (lf 26219692084)) (node (node (lf 14910510607) (lf 14522128550932) (lf 14910510607) (lf 14910510607)) (node (lf 114375) (lf 9020687096252428) (lf 114375) (lf 114375)) (node (lf 16807942717) (lf 7331843934292030) (lf 16807942717) (lf 16807942717)) (lf 17479207775248)))) (node (node (node (node (lf 75403) (lf 10878086297624) (lf 75403) (lf 75403)) (node (lf 15718443571) (lf 16246159497252) (lf 15718443571) (lf 15718443571)) (node (lf 56988313) (lf 8174475721856014) (lf 56988313) (lf 56988313)) (node (lf 9024618093459644) (lf 8601235755161704) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 53302923) (lf 24184383516) (lf 53302923) (lf 53302923)) (node (lf 13081980261530) (lf 16385215355964) (lf 13081980261530) (lf 13081980261530)) (node (lf 30726757) (lf 8315216164049956) (lf 30726757) (lf 30726757)) (lf 207143)) (node (node (lf 40185491) (lf 33855422510) (lf 40185491) (lf 40185491)) (node (lf 14114132489) (lf 6626912288924680) (lf 14114132489) (lf 14114132489)) (node (lf 17349179197644) (lf 8599302751428646) (lf 17349179197644) (lf 17349179197644)) (lf 219513)) (node (node (lf 10280715586651140) (lf 15971274248200) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 13040393801) (lf 8314938064915468) (lf 13040393801) (lf 13040393801)) (node (lf 8883537139837108) (lf 16792815695928) (lf 8883537139837108) (lf 8883537139837108)) (lf 20426272784))) (node (node (node (lf 18106885) (lf 8736602387921944) (lf 18106885) (lf 18106885)) (node (lf 15717386773) (lf 16385209588774) (lf 15717386773) (lf 15717386773)) (node (lf 128715) (lf 11289873106964) (lf 128715) (lf 128715)) (lf 17347443297)) (node (node (lf 10615537167) (lf 17482160576540) (lf 10615537167) (lf 10615537167)) (node (lf 97855) (lf 16799283079276) (lf 97855) (lf 97855)) (node (lf 8601235784829092) (lf 16789594468388) (lf 8601235784829092) (lf 8601235784829092)) (lf 222127)) (node (node (lf 14863981684872) (lf 8953897133076532) (lf 14863981684872) (lf 14863981684872)) (node (lf 54368971) (lf 8387367857063944) (lf 54368971) (lf 54368971)) (node (lf 29153897) (lf 16378081341482) (lf 29153897) (lf 29153897)) (lf 21918923792)) (node (node (lf 61165221) (lf 14525079255052) (lf 61165221) (lf 61165221)) (node (lf 108227) (lf 8315762698642444) (lf 108227) (lf 108227)) (node (lf 17345866345) (lf 6909218880781372) (lf 17345866345) (lf 17345866345)) (lf 21218475024))) (node (node (node (lf 37556871) (lf 13764321644568) (lf 37556871) (lf 37556871)) (node (lf 7664848407) (lf 16385210637354) (lf 7664848407) (lf 7664848407)) (node (lf 33880910028) (lf 12251945788436) (lf 33880910028) (lf 33880910028)) (lf 203659)) (node (node (lf 4463113) (lf 6415946446563358) (lf 4463113) (lf 4463113)) (node (lf 131775) (lf 8172413332232200) (lf 131775) (lf 131775)) (node (lf 33481412297) (lf 9021514951204900) (lf 33481412297) (lf 33481412297)) (lf 207763)) (node (node (lf 5119330265992800268) (lf 8951426721556558) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 31864494789) (lf 6624438924614668) (lf 31864494789) (lf 31864494789)) (node (lf 30729779) (lf 8598478654572586) (lf 30729779) (lf 30729779)) (lf 34134096924)) (node (node (lf 16012813) (lf 15346760698894) (lf 16012813) (lf 16012813)) (node (lf 8600133718083732) (lf 8386818638116876) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66976507) (lf 8599305704218684) (lf 66976507) (lf 66976507)) (lf 33317477392))) (node (node (node (lf 40178309) (lf 14039999593500) (lf 40178309) (lf 40178309)) (node (lf 21456597837848) (lf 28371355704) (lf 21456597837848) (lf 21456597837848)) (node (lf 124645) (lf 8386957150813204) (lf 124645) (lf 124645)) (lf 205077)) (node (node (lf 4974933052512019460) (lf 17338547093534) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 28642216581) (lf 8314800089090056) (lf 28642216581) (lf 28642216581)) (node (lf 62772939) (lf 9018903879504934) (lf 62772939) (lf 62772939)) (lf 205711)) (node (node (lf 25443865) (lf 15346759126024) (lf 25443865) (lf 25443865)) (node (lf 6020685853485732934) (lf 6625950753114124) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33484564181) (lf 8175717504284722) (lf 33484564181) (lf 33484564181)) (lf 33337176160)) (node (node (lf 14914706959) (lf 14526155098132) (lf 14914706959) (lf 14914706959)) (node (lf 102039) (lf 8600948529221644) (lf 102039) (lf 102039)) (node (lf 6849983639568037948) (lf 8388199738548286) (lf 6849983639568037948) (lf 6849983639568037948)) (lf 17069305270288))))) (node (node (node (node (node (lf 9735) (lf 17482160576528) (lf 9735) (lf 9735)) (node (lf 5516420680164066322) (lf 14522669618212) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 31765077) (lf 9023985631160332) (lf 31765077) (lf 31765077)) (node (lf 34023004861) (lf 8601367556971582) (lf 34023004861) (lf 34023004861))) (node (node (lf 3938827) (lf 17338547059740) (lf 3938827) (lf 3938827)) (node (lf 49637019) (lf 32804497464) (lf 49637019) (lf 49637019)) (node (lf 118435) (lf 9023436949084180) (lf 118435) (lf 118435)) (lf 210207)) (node (node (lf 24333593221) (lf 24184383534) (lf 24333593221) (lf 24333593221)) (node (lf 20746823) (lf 8314937528044552) (lf 20746823) (lf 20746823)) (node (lf 55909) (lf 6909078489036838) (lf 55909) (lf 55909)) (lf 218023)) (node (node (lf 25440785) (lf 29966233608) (lf 25440785) (lf 25440785)) (node (lf 32132931271) (lf 8314800625960972) (lf 32132931271) (lf 32132931271)) (node (lf 34022484661) (lf 8316592432643122) (lf 34022484661) (lf 34022484661)) (lf 17488084270200))) (node (node (node (lf 6836920372497540) (lf 14588952197144) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 15717393957) (lf 17620549042212) (lf 15717393957) (lf 15717393957)) (node (lf 114397) (lf 6697969033705486) (lf 114397) (lf 114397)) (lf 6886012573489609790)) (node (node (lf 20199949) (lf 14043220831260) (lf 20199949) (lf 20199949)) (node (lf 17205417301146) (lf 16385215880254) (lf 17205417301146) (lf 17205417301146)) (node (lf 26511909) (lf 7330603494040612) (lf 26511909) (lf 26511909)) (lf 199987)) (node (node (lf 48049811) (lf 7190143030029364) (lf 48049811) (lf 48049811)) (node (lf 28104297097) (lf 17610473238536) (lf 28104297097) (lf 28104297097)) (node (lf 29138479) (lf 12254898578474) (lf 29138479) (lf 29138479)) (lf 213919)) (node (node (lf 85543) (lf 17622152314888) (lf 85543) (lf 85543)) (node (lf 25469517) (lf 11701116228620) (lf 25469517) (lf 25469517)) (node (lf 65400563) (lf 17617720998968) (lf 65400563) (lf 65400563)) (lf 12072976))) (node (node (node (lf 39131781) (lf 17475181239320) (lf 39131781) (lf 39131781)) (node (lf 25414683285) (lf 14525087119402) (lf 25414683285) (lf 25414683285)) (node (lf 25475669) (lf 8314801699702804) (lf 25475669) (lf 25475669)) (lf 17346916961)) (node (node (lf 21243958406) (lf 17483234322460) (lf 21243958406) (lf 21243958406)) (node (lf 21861263498270) (lf 17624993693812) (lf 21861263498270) (lf 21861263498270)) (node (lf 64869095) (lf 8175715625236516) (lf 64869095) (lf 64869095)) (lf 206149)) (node (node (lf 79387) (lf 8880504999811126) (lf 79387) (lf 79387)) (node (lf 105037) (lf 8599298724896776) (lf 105037) (lf 105037)) (node (lf 33873489) (lf 7331291494119466) (lf 33873489) (lf 33873489)) (lf 34134096912)) (node (node (lf 61164169) (lf 15352397340684) (lf 61164169) (lf 61164169)) (node (lf 6128983214411523140) (lf 14312462643212) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6777925770117427256) (lf 8598068753628220) (lf 6777925770117427256) (lf 6777925770117427256)) (lf 14177439071248))) (node (node (node (lf 52252295) (lf 8740313239693336) (lf 52252295) (lf 52252295)) (node (lf 16930540709014) (lf 29977243698) (lf 16930540709014) (lf 16930540709014)) (node (lf 114383) (lf 12939141607444) (lf 114383) (lf 114383)) (lf 215971)) (node (node (lf 40708755) (lf 12528176360478) (lf 40708755) (lf 40708755)) (node (lf 104131) (lf 6624438387743752) (lf 104131) (lf 104131)) (node (lf 65393353) (lf 8601226628356132) (lf 65393353) (lf 65393353)) (lf 220075)) (node (node (lf 25677346447) (lf 17345794850900) (lf 25677346447) (lf 25677346447)) (node (lf 31867640517) (lf 10189287729164) (lf 31867640517) (lf 31867640517)) (node (lf 8813030826419378) (lf 8600952555753514) (lf 8813030826419378) (lf 8813030826419378)) (lf 17068644167710)) (node (node (lf 28592653) (lf 15349713500174) (lf 28592653) (lf 28592653)) (node (lf 114393) (lf 8316587332369420) (lf 114393) (lf 114393)) (node (lf 66975467) (lf 9023167439884348) (lf 66975467) (lf 66975467)) (lf 24184383504)))) (node (node (node (node (lf 75397) (lf 17070915889168) (lf 75397) (lf 75397)) (node (lf 48064147) (lf 29973573668) (lf 48064147) (lf 48064147)) (node (lf 25473561) (lf 8314800894396430) (lf 25473561) (lf 25473561)) (node (lf 34021432029) (lf 9023443391535172) (lf 34021432029) (lf 34021432029))) (node (node (lf 40704651) (lf 27400363036) (lf 40704651) (lf 40704651)) (node (lf 50161323) (lf 15349993995324) (lf 50161323) (lf 50161323)) (node (lf 124579) (lf 6626091413294116) (lf 124579) (lf 124579)) (lf 204069)) (node (node (lf 12389946041476) (lf 26868748334) (lf 12389946041476) (lf 12389946041476)) (node (lf 54365831) (lf 6696731277808648) (lf 54365831) (lf 54365831)) (node (lf 32823885) (lf 8386822127777830) (lf 32823885) (lf 32823885)) (lf 205173)) (node (node (lf 22051) (lf 15349980363784) (lf 22051) (lf 22051)) (node (lf 8389164252632262) (lf 5992769489751052) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34021427925) (lf 9023990731434034) (lf 34021427925) (lf 34021427925)) (lf 20413165584))) (node (node (node (lf 9703941) (lf 10878090492952) (lf 9703941) (lf 9703941)) (node (lf 15719494197) (lf 28363485222) (lf 15719494197) (lf 15719494197)) (node (lf 113307) (lf 8386818906552334) (lf 113307) (lf 113307)) (lf 9024756340350174)) (node (node (lf 53549706) (lf 14045636759580) (lf 53549706) (lf 53549706)) (node (lf 16793233949) (lf 17622171189328) (lf 16793233949) (lf 16793233949)) (node (lf 61196965) (lf 9019453366887460) (lf 61196965) (lf 61196965)) (lf 198969)) (node (node (lf 78361) (lf 8739767241971764) (lf 78361) (lf 78361)) (node (lf 8177645701663940) (lf 8316449356544008) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 34288291535) (lf 8597241703982122) (lf 34288291535) (lf 34288291535)) (lf 210303)) (node (node (lf 10351222038742022) (lf 14522126453772) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 25469457) (lf 7330050516997132) (lf 25469457) (lf 25469457)) (node (lf 66973427) (lf 16245742149688) (lf 66973427) (lf 66973427)) (lf 27400353808))) (node (node (node (lf 51718789) (lf 8878851705825304) (lf 51718789) (lf 51718789)) (node (lf 12943601780884) (lf 14526160865322) (lf 12943601780884) (lf 12943601780884)) (node (lf 32815701) (lf 6626089265810452) (lf 32815701) (lf 32815701)) (lf 67501821)) (node (node (lf 14177456166022) (lf 17350626701340) (lf 14177456166022) (lf 14177456166022)) (node (lf 50163359) (lf 5850244757067784) (lf 50163359) (lf 50163359)) (node (lf 62770855) (lf 9020140561659940) (lf 62770855) (lf 62770855)) (lf 215375)) (node (node (lf 81563) (lf 8883528656810038) (lf 81563) (lf 81563)) (node (lf 14649952781) (lf 8601222870259720) (lf 14649952781) (lf 14649952781)) (node (lf 33870417) (lf 9020141366966314) (lf 33870417) (lf 33870417)) (lf 17480959458328)) (node (node (lf 28073515) (lf 16247763818508) (lf 28073515) (lf 28073515)) (node (lf 29718055573) (lf 16786373242892) (lf 29718055573) (lf 29718055573)) (node (lf 17625670871272) (lf 8317006091683900) (lf 17625670871272) (lf 17625670871272)) (lf 17338547059728))) (node (node (node (lf 9290325648739332) (lf 8883524630278168) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 16255315509) (lf 16246163167282) (lf 16255315509) (lf 16255315509)) (node (lf 6345578553394901072) (lf 16787446984724) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 206089)) (node (node (lf 76309) (lf 14177443814430) (lf 76309) (lf 76309)) (node (lf 5840189336398889988) (lf 6624850704607240) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28628523) (lf 6626366559638566) (lf 28628523) (lf 28628523)) (lf 209251)) (node (node (lf 15281266963598) (lf 8954181137791096) (lf 15281266963598) (lf 15281266963598)) (node (lf 7754883078391948) (lf 8384069859026956) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 16808995413) (lf 9023989657692202) (lf 16808995413) (lf 16808995413)) (lf 51167278)) (node (node (lf 14910510631) (lf 16246153730062) (lf 14910510631) (lf 14910510631)) (node (lf 108231) (lf 8316999649232908) (lf 108231) (lf 108231)) (node (lf 129661) (lf 8601367288536124) (lf 129661) (lf 129661)) (lf 24452819984)))) (node (node (node (node (lf 75399) (lf 17350626701328) (lf 75399) (lf 75399)) (node (lf 8202250803) (lf 15349987703844) (lf 8202250803) (lf 8202250803)) (node (lf 65385173) (lf 8314938333350926) (lf 65385173) (lf 65385173)) (node (lf 9024618900863164) (lf 9023445002147920) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 44899979) (lf 34124356636) (lf 44899979) (lf 44899979)) (node (lf 65896107) (lf 16246165788732) (lf 65896107) (lf 65896107)) (node (lf 30724709) (lf 6696735035905060) (lf 30724709) (lf 30724709)) (lf 200999)) (node (node (lf 14592727393412) (lf 17482429013038) (lf 14592727393412) (lf 14592727393412)) (node (lf 10890807817) (lf 8315212405953544) (lf 10890807817) (lf 10890807817)) (node (lf 33885115620) (lf 7331840713066534) (lf 33885115620) (lf 33885115620)) (lf 213369)) (node (node (lf 87715) (lf 14527762571272) (lf 87715) (lf 87715)) (node (lf 8389164117101710) (lf 6907563170876428) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8883537143507124) (lf 15968178829368) (lf 8883537143507124) (lf 8883537143507124)) (lf 14039194284048))) (node (node (node (lf 18094597) (lf 7188490004479000) (lf 18094597) (lf 18094597)) (node (lf 8201194005) (lf 15971282112550) (lf 8201194005) (lf 8201194005)) (node (lf 108235) (lf 9023985899595790) (lf 108235) (lf 108235)) (lf 131713)) (node (node (lf 6316368399) (lf 17481623703580) (lf 6316368399) (lf 6316368399)) (node (lf 129725) (lf 16798746208360) (lf 129725) (lf 129725)) (node (lf 64342725) (lf 15964957601828) (lf 64342725) (lf 64342725)) (lf 199997)) (node (node (lf 14955017) (lf 17341499883572) (lf 14955017) (lf 14955017)) (node (lf 8177645701663880) (lf 7331424369671176) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 34154075342) (lf 14316489175082) (lf 34154075342) (lf 34154075342)) (lf 217471)) (node (node (lf 31052353159) (lf 15348370793484) (lf 31052353159) (lf 31052353159)) (node (lf 54892744) (lf 9018900389843980) (lf 54892744) (lf 54892744)) (node (lf 64868023) (lf 16799258171448) (lf 64868023) (lf 64868023)) (lf 33317468176))) (node (node (node (lf 3936775) (lf 8738251655375896) (lf 3936775) (lf 3936775)) (node (lf 8470687283) (lf 16246161070122) (lf 8470687283) (lf 8470687283)) (node (lf 58043085) (lf 6907839122527252) (lf 58043085) (lf 58043085)) (lf 199555)) (node (node (lf 4464137) (lf 21231590430) (lf 4464137) (lf 4464137)) (node (lf 66944695) (lf 6694669693491208) (lf 66944695) (lf 66944695)) (node (lf 119401) (lf 7331840444631076) (lf 119401) (lf 119401)) (lf 218453)) (node (node (lf 16005653) (lf 17344184238152) (lf 16005653) (lf 16005653)) (node (lf 31863445189) (lf 5850382732893196) (lf 31863445189) (lf 31863445189)) (node (lf 25305975672912) (lf 8316591358901290) (lf 25305975672912) (lf 25305975672912)) (lf 51167260)) (node (node (lf 16012837) (lf 17622153363468) (lf 16012837) (lf 16012837)) (node (lf 7755433910044820) (lf 7331287467587596) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 17625670340824) (lf 8177093236006972) (lf 17625670340824) (lf 17625670340824)) (lf 27400363024))) (node (node (node (lf 9293625259201028) (lf 12390725860380) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 21456597838900) (lf 28369254456) (lf 21456597838900) (lf 21456597838900)) (node (lf 6381115388755739682) (lf 8386819711858708) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 197903)) (node (node (lf 11422413333) (lf 8740314044999710) (lf 11422413333) (lf 11422413333)) (node (lf 30791799493) (lf 5992631513925640) (lf 30791799493) (lf 30791799493)) (node (lf 62248651) (lf 8315216432485414) (lf 62248651) (lf 62248651)) (lf 207209)) (node (node (lf 8141329) (lf 14519709476872) (lf 8141329) (lf 8141329)) (node (lf 8318658068973708) (lf 5992632050796556) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 6705727369736931380) (lf 16379155083314) (lf 6705727369736931380) (lf 6705727369736931380)) (lf 24470405174)) (node (node (lf 8468057615) (lf 14522665423892) (lf 8468057615) (lf 8468057615)) (node (lf 126687) (lf 8317824282959884) (lf 126687) (lf 126687)) (node (lf 6849983639570143324) (lf 8317006360119358) (lf 6849983639570143324) (lf 6849983639570143324)) (lf 14045636759568)))) (node (node (node (node (lf 83595) (lf 20413167640) (lf 83595) (lf 83595)) (node (lf 8201201189) (lf 16247770109988) (lf 8201201189) (lf 8201201189)) (node (lf 65385113) (lf 8315213211259918) (lf 65385113) (lf 65385113)) (node (lf 130687) (lf 9023448223373416) (lf 130687) (lf 130687))) (node (node (lf 72205) (lf 17066620905500) (lf 72205) (lf 72205)) (node (lf 17205419926698) (lf 16795921606716) (lf 17205419926698) (lf 17205419926698)) (node (lf 28625477) (lf 8385584908751908) (lf 28625477) (lf 28625477)) (lf 208167)) (node (node (lf 41759383) (lf 34124382254) (lf 41759383) (lf 41759383)) (node (lf 5912387943877872648) (lf 7330599735944200) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33885112524) (lf 8319477040074790) (lf 33885112524) (lf 33885112524)) (lf 199555)) (node (node (lf 47532677) (lf 15972884860936) (lf 47532677) (lf 47532677)) (node (lf 21274185) (lf 8385306809617420) (lf 21274185) (lf 21274185)) (node (lf 126583) (lf 17617452562488) (lf 126583) (lf 126583)) (lf 17062862794768))) (node (node (node (lf 37032581) (lf 8877339877325848) (lf 37032581) (lf 37032581)) (node (lf 25414690469) (lf 17622160179238) (lf 25414690469) (lf 25414690469)) (node (lf 104091) (lf 6625951826855956) (lf 104091) (lf 104091)) (lf 33881721)) (node (node (lf 4865508142411944966) (lf 14596199980060) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8470158879) (lf 17623916806252) (lf 8470158879) (lf 8470158879)) (node (lf 118375) (lf 17614231334948) (lf 118375) (lf 118375)) (lf 198981)) (node (node (lf 29031214228) (lf 8954172010985524) (lf 29031214228) (lf 29031214228)) (node (lf 61709003) (lf 9020686559381512) (lf 61709003) (lf 61709003)) (node (lf 33873517) (lf 16790399774762) (lf 33873517) (lf 33873517)) (lf 26213891088)) (node (node (lf 85641) (lf 15349712975884) (lf 85641) (lf 85641)) (node (lf 124627) (lf 8597237677450252) (lf 124627) (lf 124627)) (node (lf 17345866297) (lf 7331431348993084) (lf 17345866297) (lf 17345866297)) (lf 12390725860368))) (node (node (node (lf 43848327) (lf 14039199553560) (lf 43848327) (lf 43848327)) (node (lf 15986880039) (lf 16795916888106) (lf 15986880039) (lf 15986880039)) (node (lf 49759) (lf 7330601346556948) (lf 49759) (lf 49759)) (lf 205711)) (node (node (lf 10876099081) (lf 7471477617092638) (lf 10876099081) (lf 10876099081)) (node (lf 131773) (lf 8313150821636104) (lf 131773) (lf 131773)) (node (lf 65393383) (lf 8319476771639332) (lf 65393383) (lf 65393383)) (lf 211297)) (node (node (lf 81439) (lf 17070110589006) (lf 81439) (lf 81439)) (node (lf 28105345677) (lf 6694807669316620) (lf 28105345677) (lf 28105345677)) (node (lf 65923827) (lf 9020691122784298) (lf 65923827) (lf 65923827)) (lf 34142485532)) (node (node (lf 28604971) (lf 14522663851022) (lf 28604971) (lf 28604971)) (node (lf 61017) (lf 9020137340434444) (lf 61017) (lf 61017)) (node (lf 66451187) (lf 9021518172430396) (lf 66451187) (lf 66451187)) (lf 33855396880))) (node (node (node (lf 52761221) (lf 14177439071260) (lf 52761221) (lf 52761221)) (node (lf 50166451) (lf 29985120312) (lf 50166451) (lf 50166451)) (node (lf 117411) (lf 8598063384919060) (lf 117411) (lf 117411)) (lf 206101)) (node (node (lf 4974933053049678340) (lf 17475986571294) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 7473132551373956) (lf 9018487536109576) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62772907) (lf 8315766188303398) (lf 62772907) (lf 62772907)) (lf 211313)) (node (node (lf 25443857) (lf 14522662278152) (lf 25443857) (lf 25443857)) (node (lf 6020121941324106766) (lf 6696319497816076) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34021435093) (lf 8316454993688626) (lf 34021435093) (lf 34021435093)) (lf 33874049120)) (node (node (lf 7395894803) (lf 15971277393940) (lf 7395894803) (lf 7395894803)) (node (lf 126615) (lf 9023160997433356) (lf 126615) (lf 126615)) (node (lf 6849983638762731580) (lf 8599305972654142) (lf 6849983638762731580) (lf 6849983638762731580)) (lf 17344184225808))))) (node (node (node (node (node (lf 4650039322884967428) (lf 27674057744) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 48065203) (lf 14523743364132) (lf 48065203) (lf 48065203)) (node (lf 23374361) (lf 8595176361568270) (lf 23374361) (lf 23374361)) (node (lf 34560404205) (lf 9023992342046782) (lf 34560404205) (lf 34560404205))) (node (node (lf 11278859) (lf 17475986537500) (lf 11278859) (lf 11278859)) (node (lf 65895091) (lf 32807643192) (lf 65895091) (lf 65895091)) (node (lf 124651) (lf 9023574388038676) (lf 124651) (lf 124651)) (lf 205089)) (node (node (lf 28628560517) (lf 13768341875758) (lf 28628560517) (lf 28628560517)) (node (lf 54366919) (lf 6274518809596936) (lf 54366919) (lf 54366919)) (node (lf 32823885) (lf 7331290957248550) (lf 32823885) (lf 32823885)) (lf 219505)) (node (node (lf 19795243184144) (lf 14525078206472) (lf 19795243184144) (lf 19795243184144)) (node (lf 32132931215) (lf 8385169370662924) (lf 32132931215) (lf 32132931215)) (node (lf 33484557013) (lf 9020279879662642) (lf 33484557013) (lf 33484557013)) (lf 17488621141116))) (node (node (node (lf 68101) (lf 20426274840) (lf 68101) (lf 68101)) (node (lf 15717393941) (lf 17622159654948) (lf 15717393941) (lf 15717393941)) (node (lf 113363) (lf 7331287736023054) (lf 113363) (lf 113363)) (lf 34560931567)) (node (node (lf 4830534739116168196) (lf 24452819996) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 96829) (lf 17622166470718) (lf 96829) (lf 96829)) (node (lf 62247653) (lf 8315765919867940) (lf 62247653) (lf 62247653)) (lf 205107)) (node (node (lf 41758343) (lf 12531129150516) (lf 41758343) (lf 41758343)) (node (lf 31325522569) (lf 6697968228399112) (lf 31325522569) (lf 31325522569)) (node (lf 17074789935) (lf 6626916852327466) (lf 17074789935) (lf 17074789935)) (lf 215421)) (node (node (lf 10347922430116870) (lf 15343538936844) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 21273105) (lf 6626363069977612) (lf 21273105) (lf 21273105)) (node (lf 66974455) (lf 14319978842168) (lf 66974455) (lf 66974455)) (lf 24172836880))) (node (node (node (lf 43326085) (lf 7049264343574552) (lf 43326085) (lf 43326085)) (node (lf 32932981413) (lf 15349720840234) (lf 32932981413) (lf 32932981413)) (node (lf 25475661) (lf 8385170444404756) (lf 25475661) (lf 25475661)) (lf 33880673)) (node (node (lf 27686409350) (lf 33317503004) (lf 27686409350) (lf 27686409350)) (node (lf 97975) (lf 5005819820644360) (lf 97975) (lf 97975)) (node (lf 61198023) (lf 8316453114640420) (lf 61198023) (lf 61198023)) (lf 209221)) (node (node (lf 8141339) (lf 17066889363510) (lf 8141339) (lf 8141339)) (node (lf 14651005509) (lf 9021511193108488) (lf 14651005509) (lf 14651005509)) (node (lf 33872489) (lf 8175716430542890) (lf 33872489) (lf 33872489)) (lf 26212317208)) (node (node (lf 119433) (lf 15971275296780) (lf 119433) (lf 119433)) (node (lf 6128983214411523092) (lf 15961736376332) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34559355625) (lf 9020281221839932) (lf 34559355625) (lf 34559355625)) (lf 14589757504528))) (node (node (node (lf 6977933276680327) (lf 17062862831640) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 16929599868054) (lf 14525089216562) (lf 16929599868054) (lf 16929599868054)) (node (lf 130783) (lf 13076581085204) (lf 130783) (lf 130783)) (lf 198921)) (node (node (lf 47000211) (lf 13765126950942) (lf 47000211) (lf 47000211)) (node (lf 100933) (lf 7328125834763272) (lf 100933) (lf 100933)) (node (lf 17073763371208) (lf 9023439096567844) (lf 17073763371208) (lf 17073763371208)) (lf 197987)) (node (node (lf 25677344399) (lf 17350626701408) (lf 25677344399) (lf 25677344399)) (node (lf 31863442061) (lf 6906326220285964) (lf 31863442061) (lf 31863442061)) (node (lf 125557) (lf 9023165023965226) (lf 125557) (lf 125557)) (lf 17343522076702)) (node (node (lf 28604941) (lf 15349981936654) (lf 28604941) (lf 28604941)) (node (lf 111303) (lf 8386956077071372) (lf 111303) (lf 111303)) (node (lf 130811) (lf 8390123615475772) (lf 130811) (lf 130811)) (lf 17066620905488)))) (node (node (node (node (lf 83589) (lf 33317502992) (lf 83589) (lf 83589)) (node (lf 63794867) (lf 14525085546532) (lf 63794867) (lf 63794867)) (node (lf 31765065) (lf 8385169639098382) (lf 31765065) (lf 31765065)) (node (lf 34021431997) (lf 9023580830489668) (lf 34021431997) (lf 34021431997))) (node (node (lf 44898955) (lf 27669322780) (lf 44898955) (lf 44898955)) (node (lf 50161307) (lf 14526165583932) (lf 50161307) (lf 50161307)) (node (lf 8530729332999330) (lf 6274522567693348) (lf 8530729332999330) (lf 8530729332999330)) (lf 207141)) (node (node (lf 14588969297028) (lf 14596199980078) (lf 14588969297028) (lf 14588969297028)) (node (lf 102985) (lf 6907837511914504) (lf 102985) (lf 102985)) (node (lf 34019333837) (lf 8597928361883686) (lf 34019333837) (lf 34019333837)) (lf 207221)) (node (node (lf 26147) (lf 14526151952392) (lf 26147) (lf 26147)) (node (lf 7825252091006094) (lf 11426238319628) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34021419701) (lf 13081949796408) (lf 34021419701) (lf 34021419701)) (lf 12389920550928))) (node (node (node (lf 18092549) (lf 6344065068055576) (lf 18092549) (lf 18092549)) (node (lf 7664323093) (lf 29974097958) (lf 7664323093) (lf 7664323093)) (node (lf 114379) (lf 8597925140658190) (lf 114379) (lf 114379)) (lf 9024756340341950)) (node (node (lf 27417449604) (lf 14183076237340) (lf 27417449604) (lf 27417449604)) (node (lf 32799261) (lf 16248990390376) (lf 32799261) (lf 32799261)) (node (lf 64346853) (lf 12941289091108) (lf 64346853) (lf 64346853)) (lf 201017)) (node (node (lf 6564361) (lf 8880504731375668) (lf 6564361) (lf 6564361)) (node (lf 7614145052117128) (lf 8386818101245960) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 17486886587598) (lf 12942094397482) (lf 17486886587598) (lf 17486886587598)) (lf 211867)) (node (node (lf 48057991) (lf 15346760174604) (lf 48057991) (lf 48057991)) (node (lf 28105874121) (lf 8174475453420556) (lf 28105874121) (lf 28105874121)) (node (lf 64874167) (lf 17620136927288) (lf 64874167) (lf 64874167)) (lf 27669313552))) (node (node (node (lf 51726981) (lf 7049401782529048) (lf 51726981) (lf 51726981)) (node (lf 16792832795812) (lf 14527771484202) (lf 16792832795812) (lf 16792832795812)) (node (lf 24422941) (lf 6274520420209684) (lf 24422941) (lf 24422941)) (lf 67501817)) (node (node (lf 2285640201) (lf 17488066179100) (lf 2285640201) (lf 2285640201)) (node (lf 66944695) (lf 5990982246471688) (lf 66944695) (lf 66944695)) (node (lf 64868007) (lf 8316590553594916) (lf 64868007) (lf 64868007)) (lf 212309)) (node (node (lf 79507) (lf 7262026287585352) (lf 79507) (lf 79507)) (node (lf 28105348805) (lf 9023435338471432) (lf 28105348805) (lf 28105348805)) (node (lf 25305976199272) (lf 6909216464862250) (lf 25305976199272) (lf 25305976199272)) (lf 26213891100)) (node (node (lf 10492233332311050) (lf 16385202773004) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 32941386389) (lf 17611010109452) (lf 32941386389) (lf 32941386389)) (node (lf 17625670871256) (lf 8387374836385852) (lf 17625670871256) (lf 17625670871256)) (lf 17475986537488))) (node (node (node (lf 9293624183622660) (lf 8953893374980120) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 16255315481) (lf 16795918985266) (lf 16255315481) (lf 16255315481)) (node (lf 52837) (lf 17612083851284) (lf 52837) (lf 52837)) (lf 208137)) (node (node (lf 11422411283) (lf 8880639217540126) (lf 11422411283) (lf 11422411283)) (node (lf 5840189336935760900) (lf 7328538151626760) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 29152811) (lf 6907841538446374) (lf 29152811) (lf 29152811)) (lf 199017)) (node (node (lf 15281266961550) (lf 14518635730952) (lf 15281266961550) (lf 15281266961550)) (node (lf 8317833031813260) (lf 8595176093132812) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 16808995381) (lf 12943168139314) (lf 16808995381) (lf 16808995381)) (lf 34134096942)) (node (node (lf 8468059663) (lf 16385203297294) (lf 8468059663) (lf 8468059663)) (node (lf 126675) (lf 8387368393934860) (lf 126675) (lf 126675)) (node (lf 17346914877) (lf 9023579756747836) (lf 17346914877) (lf 17346914877)) (lf 17066889341968)))) (node (node (node (node (lf 83591) (lf 17488066179088) (lf 83591) (lf 83591)) (node (lf 7664330277) (lf 14527769911332) (lf 7664330277) (lf 7664330277)) (node (lf 56994457) (lf 11701384664078) (lf 56994457) (lf 56994457)) (node (lf 9024618898766012) (lf 9023994757965904) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 53288587) (lf 12531118139420) (lf 53288587) (lf 53288587)) (node (lf 47011483) (lf 16247776401468) (lf 47011483) (lf 47011483)) (node (lf 27576901) (lf 7330053738222628) (lf 27576901) (lf 27576901)) (lf 202023)) (node (node (lf 14592728181380) (lf 17483234322478) (lf 14592728181380) (lf 14592728181380)) (node (lf 14116229701) (lf 8596687384761352) (lf 14116229701) (lf 14116229701)) (node (lf 31871060172) (lf 8317003138893862) (lf 31871060172) (lf 31871060172)) (lf 214393)) (node (node (lf 91811) (lf 14311929716744) (lf 91811) (lf 91811)) (node (lf 107089) (lf 7329775639088140) (lf 107089) (lf 107089)) (node (lf 8742593090398388) (lf 16243057784888) (lf 8742593090398388) (lf 8742593090398388)) (lf 14176633761808))) (node (node (node (lf 9710085) (lf 7258858749180952) (lf 9710085) (lf 9710085)) (node (lf 15719492133) (lf 15972892725286) (lf 15719492133) (lf 15719492133)) (node (lf 128723) (lf 5992633124538388) (lf 128723) (lf 128723)) (lf 17347443321)) (node (node (lf 10611335695) (lf 27405621276) (lf 10611335695) (lf 10611335695)) (node (lf 66419381) (lf 17623379935336) (lf 66419381) (lf 66419381)) (node (lf 64342693) (lf 16239836557348) (lf 64342693) (lf 64342693)) (lf 205119)) (node (node (lf 20574972553) (lf 17478939361332) (lf 20574972553) (lf 20574972553)) (node (lf 8177645701662856) (lf 8316586795498504) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 34154073294) (lf 15965762908202) (lf 34154073294) (lf 34154073294)) (lf 26212315152)) (node (node (lf 15829951136902) (lf 28356669452) (lf 15829951136902) (lf 15829951136902)) (node (lf 43603) (lf 12250872046604) (lf 43603) (lf 43603)) (node (lf 8953906156129462) (lf 17623895038008) (lf 8953906156129462) (lf 8953906156129462)) (lf 33855387664))) (node (node (node (lf 10228231) (lf 8949357889481752) (lf 10228231) (lf 10228231)) (node (lf 7664854567) (lf 16247771682858) (lf 7664854567) (lf 7664854567)) (node (lf 66435797) (lf 8596688995374100) (lf 66435797) (lf 66435797)) (lf 199939)) (node (node (lf 10876100105) (lf 17338547067934) (lf 10876100105) (lf 10876100105)) (node (lf 66944671) (lf 6905775927597064) (lf 66944671) (lf 66944671)) (node (lf 31773257) (lf 8317827504185380) (lf 31773257) (lf 31773257)) (lf 221525)) (node (node (lf 16005645) (lf 14183617829964) (lf 16005645) (lf 16005645)) (node (lf 31863445133) (lf 5991120222297100) (lf 31863445133) (lf 31863445133)) (node (lf 124531) (lf 8386960103603242) (lf 124531) (lf 124531)) (lf 33337176092)) (node (node (lf 11291149) (lf 14521858541582) (lf 11291149) (lf 11291149)) (node (lf 8600134121530516) (lf 8175712404011020) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 128635) (lf 8317830725410876) (lf 128635) (lf 128635)) (lf 27669322768))) (node (node (node (lf 40178311) (lf 12528165338140) (lf 40178311) (lf 40178311)) (node (lf 10985778093516824) (lf 29979867192) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 118501) (lf 8597925945964564) (lf 118501) (lf 118501)) (lf 206095)) (node (node (lf 11422415381) (lf 8881051534403614) (lf 11422415381) (lf 11422415381)) (node (lf 28641168005) (lf 6625950216243208) (lf 28641168005) (lf 28641168005)) (node (lf 62248619) (lf 8385585177187366) (lf 62248619) (lf 62248619)) (lf 209257)) (node (node (lf 25443869) (lf 15344343197704) (lf 25443869) (lf 25443869)) (node (lf 106063) (lf 6274107029604364) (lf 106063) (lf 106063)) (node (lf 6705727369733253172) (lf 16791473516594) (lf 6705727369733253172) (lf 6705727369733253172)) (lf 26220216374)) (node (node (lf 14914706983) (lf 28358766612) (lf 14914706983) (lf 14914706983)) (node (lf 114327) (lf 9021511729979404) (lf 114327) (lf 114327)) (node (lf 6849983639570143292) (lf 8598481338927166) (lf 6849983639570143292) (lf 6849983639570143292)) (lf 14183076237328)))) (node (node (node (node (lf 99979) (lf 12389920552984) (lf 99979) (lf 99979)) (node (lf 8201201173) (lf 16385209064484) (lf 8201201173) (lf 8201201173)) (node (lf 47691) (lf 8385581955961870) (lf 47691) (lf 47691)) (node (lf 6886012574028586078) (lf 9023997979191400) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 10339228171) (lf 17341499861020) (lf 10339228171) (lf 10339228171)) (node (lf 17205419926682) (lf 17620555333692) (lf 17205419926682) (lf 17205419926682)) (node (lf 28625445) (lf 9018903611069476) (lf 28625445) (lf 28625445)) (lf 197931)) (node (node (lf 40185479) (lf 17350626701358) (lf 40185479) (lf 40185479)) (node (lf 31327621831) (lf 12937530994696) (lf 31327621831) (lf 31327621831)) (node (lf 122479) (lf 8601226896791590) (lf 122479) (lf 122479)) (lf 201607)) (node (node (lf 60123813) (lf 16246152157192) (lf 60123813) (lf 60123813)) (node (lf 25469519) (lf 8596413043723276) (lf 25469519) (lf 25469519)) (node (lf 33354359) (lf 14319173532728) (lf 33354359) (lf 33354359)) (lf 17337741750288))) (node (node (node (lf 39129733) (lf 8947708622027800) (lf 39129733) (lf 39129733)) (node (lf 24340417173) (lf 14523744937002) (lf 24340417173) (lf 24340417173)) (node (lf 128667) (lf 6696320571557908) (lf 128667) (lf 128667)) (lf 17347441249)) (node (node (lf 4866635141830415366) (lf 27674057756) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 17062194735) (lf 17623919951980) (lf 17062194735) (lf 17062194735)) (node (lf 27577895) (lf 6697971986495524) (lf 27577895) (lf 27577895)) (lf 200005)) (node (node (lf 14863981684872) (lf 7191380249055286) (lf 14863981684872) (lf 14863981684872)) (node (lf 53843595) (lf 8177086256685064) (lf 53843595) (lf 53843595)) (node (lf 29153873) (lf 17615036641322) (lf 29153873) (lf 29153873)) (lf 51141648)) (node (node (lf 119463) (lf 15349981412364) (lf 119463) (lf 119463)) (node (lf 108179) (lf 12938067865612) (lf 108179) (lf 108179)) (node (lf 16271069753) (lf 8175856285416508) (lf 16271069753) (lf 16271069753)) (lf 12528165338128))) (node (node (node (lf 39657095) (lf 8880500973279256) (lf 39657095) (lf 39657095)) (node (lf 5588619561984091158) (lf 17620550615082) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 48719) (lf 8315763772384276) (lf 48719) (lf 48719)) (lf 206083)) (node (node (lf 21242381) (lf 12390737405982) (lf 21242381) (lf 21242381)) (node (lf 67206332) (lf 8594625800443912) (lf 67206332) (lf 67206332)) (node (lf 61198025) (lf 8600951750447140) (lf 61198025) (lf 61198025)) (lf 213345)) (node (node (lf 16530959) (lf 17482429022286) (lf 16530959) (lf 16530959)) (node (lf 31867642573) (lf 8313288797461516) (lf 31867642573) (lf 31867642573)) (node (lf 64349875) (lf 8317828309491754) (lf 64349875) (lf 64349875)) (lf 12391424747550)) (node (node (lf 28595725) (lf 15347297571854) (lf 28595725) (lf 28595725)) (node (lf 60999) (lf 6909212438330380) (lf 60999) (lf 60999)) (node (lf 66451179) (lf 8319479992864828) (lf 66451179) (lf 66451179)) (lf 34124356624))) (node (node (node (lf 52769417) (lf 14589757504540) (lf 52769417) (lf 52769417)) (node (lf 50166443) (lf 31193878584) (lf 50166443) (lf 50166443)) (node (lf 120551) (lf 8317825356701716) (lf 120551) (lf 120551)) (lf 215325)) (node (node (lf 24333593235) (lf 8883525435584542) (lf 24333593235) (lf 24333593235)) (node (lf 8036082504795268) (lf 5992768952880136) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 65918635) (lf 12941557526566) (lf 65918635) (lf 65918635)) (lf 213361)) (node (node (lf 7614993) (lf 15347295998984) (lf 7614993) (lf 7614993)) (node (lf 6020685853485732878) (lf 6907425731921932) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34021435061) (lf 8386823738390578) (lf 34021435061) (lf 34021435061)) (lf 34134096992)) (node (node (lf 15449483827) (lf 16246155302932) (lf 15449483827) (lf 15449483827)) (node (lf 8670640303869078) (lf 8390117173024780) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34560407277) (lf 8319480261300286) (lf 34560407277) (lf 34560407277)) (lf 14183613110288))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276c8761b84937309885630d49131718605239cc5229847c338e8d2519cccb634b466f23a8cc6376462337d8d0d12ec9e627a888111ec9e2298436b247804a0da891e0128b6a095c25613444030c8896e2af83460068421066c3225908936577819a10984327288456119963a58896525a283720e18abe0c6896e581967e0d1897e006808e10895b213e84a659a847a0d484ba34a82cf38f8d41066c37206641f727b83a5066c93657796420c896060c581f65a2896e066966a12c82ce594848e0d18386023967e56c897e11e835234a8cb23508d4a12e962272781c610044bb043839e27489da5a08c1e28a447b0f4862258842cf11e962212e95b219c9606590819a59a84b207d968a25b831624d95de0c8801604a8346573838612080b259f963a19b81c60b346fb32e8d4d19cc3220e989ee72b46230fb83ea28e44bb5819642066966a12c81f65a2896e0c589365778322023811e0d18386120967e58e897e07184023528cb234a83520fb83a627e968511ed642066966a58184b207d968a25b831624d95de0c883d20ed95b202383460e1848259f963a25f81c60d482cf4968401066c1f65a2847a5a084ba594819a0ee9621066c1f65a2847a12e965225b96060c5893657796420c886220d18386120967e58e81c612b819a041812a04795ce56c80b2018866e34a8cb232b8d4a00388e6102419b577963a071897e0c5932a4cc83a62448a0227e85265a184023528cb234a835219b83f202995ce01281d61fd82ce1c68199188d68202383ce56c44bb5a0896e0c8848e0d1808e56c83be13f962111ec47a16c965111ec1f65a2896e0c8932a4cc847a58896420e1967e12e8b8238544bb07d968a25b96060c5893657796420c883b656c808e0d1848258e81c612b840212dc4ea3518e3a356447b27b8a2a0e98c1a300852659d41f758181f611e838659f447b2ba963a59084b259a84fa594847a2f78e1511ed64225f8b7e24a8aea58e84b259a84fa24d95de11e89b21878de62bb8e1232a8d265908b7e24a8936577897e11e89b21878de62bb8e1e3308cfa3868cba36184ba12d84b25a3862e188967118bc5c6027897217f462324d95de1878de624a932e4c985c2173807218b862217787c236c8cca3668e6619c8a165a0467337c8dce25f892a0c5932e2598a2e27489e227b88ea5a196225878ab22a08d0a3108a5219c86f95a3c936577868a5a396721708072177568f594964212c966a24d95de5a396821b395b201882b271581f95a3ca8e385c5b65a34de71e0878659c84ef171809e25c860111ed6422df892a12c966a2ba963a24d95de0c88de232c8d6a3858aee1e0878659c85c60278972181834611e965213b96820ee851a58844ef59486ce56c82b215841f7581893657796420e1967e24a8b7e25f81f61e0878659c85c60278972180861e26c8de632e8d6213b41f7581838659f96422df831624d95de13a8d5a3578caa32c8d2633c866e000800a07d44ef13b964107ddc5607d4d3f38e8d3d72cc9ee28b5caf0f396812bad64212b83162ad893657781c61028d4632a8d5a0e1967e2df84ef71584ed24dd6420c8809624d968225983460dc8386109847e125960659f963a5a2831625f84ae24a8ab62ba8bda28a89e227b968658883da0d48406496cd2a38f8d4924dd25a109848a11f8496594963a5a28be624d8aeb2ad831e2ba9641496d25a56c809659083220d188f6248895a25b837259f968a5819cae5889cb210d963a0739c4a08a821a090882e0a05cb35a28b7e054897e00d81165738d0a3498caa384822a28487822bb5caf0c89c4e49695b204783a5496ca06025832204e83be5889cb20d19ca2256897225b83720f396721b796521a685065a2964259f8b7e496960658e84ae72b924972cc48a0f396512bac3720e1960659f84ae2df8aea3848caa3498d4619b800a1025caf2d584ce1f58ba172ac0260e946eb1f584d11b7c6ea21486dd388c83619a4d833398e223605ca70238151728dca6577964211584327285ca7025834625b96425a2845a10d9ca35949c9f141963928ed5ce5a1812a27e83a528cca3223c8a39302cc0a28a4d0b0c680b20f58355065ce5e342419306480260655c9b2af84822cb529f4a787561d19c994a7d29e72687323fb529f1d387424a7501b3f3901a2b99029726cffe1ce8fe9725c0ae25f835559dc136220561f58783da5a1862659d561f588862658747272328725724c11e0545c8f27e8a65722c9fe0e95c871519c832f58bd22475c7f0a5804919bc97e0d6466319b87ce19849f717187a225a860527cc9f627c888171ec8360a05c7736f9c733928d9d33fcda238c8cfd71bc8ca18386761d7871d1c9c60e1c95c6b2f38c6129bcbc230c4a6b29b88fe29a453b20e82810a1ca0222042730a187d609c453714e887e14d5c6725489cd718ca1e288891d717c29a0b55c5b1fc87d203f8665715d5de0989641714c11a0488881713c91623c80960d15c4b0738421) (ReplayFast.packedGroup 6 0x375435f25585fd095c35e0955d8b02789720d15d632ed8c59740c40e1305cc71fc8ba1391c6761c74e3f291857e3124e3b1a8888138cc9ca1984e2f2ec9cc537dcb562e84def1838659374c07e02187a9372c5f27364d9f183865d362c9e228b4c472248e45310cc7a75842530949d01309cc7a367447311c9d89302c32a30948db0ca8d891e3c9e6302434f0c5834d102c31e10243570c583550d4c3160d4439f0c6839d175c5c217545db17085d9177c5c2177476f1db878d1e2c76e1e248bb22e88d9231c8c231042c323182c130fc8c231148bf2308c3d1c0c8be1c046f722f86f51bfc8be1bf43370c48335340cdca3404dcf38f8dd12f7ce3e2f74d7f38f8d7d35ace3e35a4cf338f8cf1345ce3e3454db738c8e2d35ccd7237b4d8f35c8d8d33bcdb633b4cdb36d8cd935bcdf635b4d6337d8d6133dcdf633d48eb38e88e933ace3a33a48eb37388e9375cdd623a4dd337488e9768c97e0d6c3160d65d1322e9d114cac82622a932975ec23a0b54c4b2308c4917ac8ae17a5c9b20e9d794cbc8d24cb4aeb01c8ae933ec32a33e5c8b25b9c99100c4821005c6b2669c8d57cc32a7224acb2339c690d1c3220d1460317186011edc77a2b241d71df81d50dbc3260db47b31dc87b51eac7721ea46871dc87b1172c5ca1a145fb17185f917fc5c617f471f232871d0e9c32a0e9472323287211c6c8ca1c6472b2328729319c8ce3194c5b2338c59318c8ce318419b06695f1108c32e1085c4b0cb9c49767c24214e42df23482dd0b4c8d20b442d723482d5317c8ce3175d4b1699d49756cbb67565d231679d21766c23609d42e323482e1765c02a08942db23482d92c6dd2a2e245eb1dc8b1a17a5d931fe8279763c8ca18387fd762c46611d995d5a2cae65a25d8708e9c795a2c76e229855a5a25d8336a8e555a2cbf207b968975fc7f619a4e472058c8a3918bf1397ce2a2e14d930849d452efcbbe2ee891d35dce323644d0735d8d05396ce5e2308e5a3105d7b2d58ba575dcb0a2e64cbf0a49c7d1ebc82e1eb4b1f2e9898e1ff400f0038db632f47a716a87a51ebcb1e1eb4e1b2338e1975cc7f609d4dab3728da9365ce5e3655d6f2f0856f15b8b0a30a5d6b2f0856e7335d6701e8151758c8c22cf9d6107dc32a07d5d632918aa63129d5f72d8df9738c76e20281ee2b8889e1e3532b1dc9ce1382c7724ca4e073828e05587c7d61fe8b9d1e9c40e58745eb17a87a5756c8ce3258b4e31755df23495dd717c8d271747af1dc88ae1eb5d5722c8c2d754c3961515d4f1dc87ad391cb8a131c4c6391421774d8b89081c2160818049752c8d2094829a0b84e4b19d8881367c89a36744c73928e29130c4c21fe84c5367cbb22cf876e2028ada367463b18e8b85748cb667485d47090882e09e5d232338c9a7485d43215885a14f5d3f1db8ada1e34e1b16a8e1974ec70e0645cbf216884a72f4d9f1e38d9e36a8e4a3728e2a3988e562e18c3e29d8be974ddc7238a567f234967d741c28209e807e7415d3320d827974bcbb27275d2b72d8e25749cb5a2d8891d748cbb63175d1f2c788ae30a5d1b08e9cf9745c8d216b9c5d1ebc2121eb5cc723085867315d1320487522365d0f1de8881742dc52012463b1ef863973cc56a73c5cfb2349cf9741c8d21669d0202d82dd740c8d21669cc24cb82920125cff1fa87fa73ec5927174d5738c8d5573dcb522d2891d73ccbc230a4bcb23385a2317887e0b54bc72f28bc6247415f022821a00d815d73bc8ce2f385ae3195ceb1dc88aa1eb5ce71dc87ad738c5e21e95cdf2538a29736c7721e94dc73728dc5735c9522cc5cd31038535733c40e14f5ccb20e8279731ca463115cc3234859a72fc2520b5562320e962172ecdba72dce5e3965caf2d5825272ac40e1325ca30a688d2717853e09182521085c9f2308b461608c41715c60e19a568f3928e455a2ce4e5a1878d368cda22fc8e32393563b20e96395a1ce32368567f169825271756733918e4a398566b2f38b4e2338c9e1658c5d58ec23a09e562309082792c0caf22c0891d38dcdc63728e35587c2422d984c9581cbb22fc55df08e9c5d573cb164ccc82a2e7532f0a582d54cac8aa17887a94c9c0de349cd2638e8ccd496c9a226787fd387c9fa2984e1b2f38b663174e170229c520544e132538a2d37cc1a20534d0f12c89823434de72668a61376c9860e441632578c29056c15a005816136cc25a13d4d9b20e827d362c99a27e9caa0db4d4f25a8b25352c18a02f87fd351c9862984d433458e3e3574d2f20c89ca2e84d0f0c483ee0d44cfb04a83a5338cdb63624ccb1f08d11331c6ae1b48881330c1ce32ec08a0864cb71e682292eac09a1e8822927dc09a27d4b9b2e687d22ea4cb32788a2932bc2a20a7804932ace3e3384c5322c8c2930dc90e2984c2703083a623f836d101c31612b84052f7ccae0034aef2598a2927fc9fe220460717186ce1814aeb17089421e185dd2acc322025848a0d14a531b286aa2204a3b38e8d45)) (q (ReplayFast.packedGroup 6 0x29a95497ecc2be46c5ccf40e82f64395507219886273353137ec90e52f8cbe24c4534354194ed2f8d3422f89349541d5062f895157f1c19e02a80d9332ccca7ed5fc302b83557efc8ca23481917eec0ae0d65fb702c83f20d55fb30bd91217ebc8ca2338a697eac26a036435726083557e9c8ca23388d246c922a05b8fbd7e8c37a1344a7323288ce27e899a29c5f9f30c8ca57e6c83a2e95f97115845e6654d8301a85d6360814d032c0ca030871d7e4c9ee33e5f8f278899a1c38a656b8c0de652cd8e33758d32cf8c7a22f58bb2af8421621d88663499661119ae1621d88662e845e652588710b8432621594f7e3845e10c994d7e3d96e1119ae57e2d8fe66b845e6d65f8320a88ae2c19cd977ec8b277e5f671938956021860142bc1ca0498049204c89222e422f204875208b50632708ba1389cab610145ff021895619385fd2e2c9ee2598a2d2c6df822e282f60bb905642b903a4108b1a38f4b8b2e290ee0c090612e2cb422e28e2672d9f8638f9f657e1d10e0c0907d7e0dec22e28e2672d9f7e47291fa38f91a97dfdf820b990864359f7e4295f8344891964539f7f15e9ea17dedec22e15f7722b88b22445a4f258896a24d591f27e9e895dcc8b22888c2d5d1d91e5dc9a4e0f097455dcc3aa0eb9771647d91e65183b65bb5f674168302439593764d99860eb97a964dc3b60ea97015d6da8a5d683c264b56f764d9f665d383b25bd5f670ef9f6564dd7b266383ae6a457635d883b60f099355d8d7620ea970900ac01200a821d7dcdf727dd9aaa0ed97c97ddc3ba0f397517dcdb826a083be5e856cf01b807601996cd7dbcc9a7dac56a16f4fd705281423f55f670f299257d8c01e05459176459a027cc971d46dc2ee46d521332492117d7c2ea46f5a5703d80ee01257776959f5e0ec83ae5dd5f5f65383be5bb5a57695991e0f29745630c03608a58b77149e1e054587362d98c2655846661c58c3118845e63058b76bb98b611d99417d6c08a08a48a3228814a0ad5e3f2669e3d42acc3a42b90a97d5c75a1d28f29778c29a14f853677882d9223c30640f4187223874a22e418306181820125f532b393297d3c09602787a97d2c36e2d8899a319525f2848a164975f4714d853e0a883a5211c8461bd5f432578b257cedcda7ce9ce57cfdce673681ce7cec09a0865f37215885a1504e0b2098e09787c08a02487a971fc5427878535093c2460b782da0939c7d7ccc08e7b25f2f045818d7cac5920a6853d7c9c29a0b65f231f587f61995f1f0bd90e97c6c2fa3c442932438b2d091c29209182d57c5cc7643744bf11084bd296ca5a1755f134648c6e4655f0f0919cf9131cb8a1318bf97a1c8b27a15f0b0bf901d7c1ccda37a5f031c387617bfc2fe0c08fd97becc7a4355ef731e90257bcc3024055eef2f0853d7bac29e1085db32b18421603c24e76c52b707b980e0af98f9455cb422cf915548bd2b6292922d7b9c5a23175ee32438a2d7b7ca1a2fd52632b78ada4985d970049d957b6c0967b5c96e0d15ed326b8c4172ed0d647e82f24094653205865142acb4642a48233129cba22e46532028822431463f194863e1ff52c7222876d42dc802203880642d50cb432881a4b15ecf1d786d908bc22e22e5ecb25983457afcc9231e926d7aedebe7ae5d8376096053f4cae23f45ec72e28e3622e50af2cf8b4242b5ec32cf8b424a55ebf7af90760be90cd7afc30a0bc91f17aecf3a3e582f64075eb714f95f214d5eb32028ada22682157abc0fe0909c79396c58e159840e750422f3968db9088c22e00682217aac41e1038b317a9c0160405ea32918c492a9ca462a95e9f04a8049302c12a3025e9b26a8aa97a5c59a159829a752840e14d9de214f5e932ec96897a3c9ee2bb5e8b04783a57a1cace73c5e832708b9979fc7d61f4858e72a5e7b0a69d6979dc08e0d15e7326f89c62475e6f278891d79ac9ca2e94a5b3638d21295ca5a295891d799c1ee63c5d3774d8b85798c9022c95e5f2839805796c67e1b94abb2ae8b25795c1160545e532f38c65719c98e7195e4f1838719792c2420a05e4721e86e1790c60225886e178fc0c20db4cf307c8cf23574c973258bb678ecb4e3165e3710787b575cc7ce75c4db72d19dad35dc9c2247463b35d8db618e5e3319d872978bc9722445e2b1fe8281789c23a0a05e231838761085c2161db5e1f2b19c49786dd822fa5e170458155784dc721db5e0f21d86e5782c0b60405e0716b9dfd780c02a0865dff2f38c5d77ecbbe2205df71999df31fc8ba577bc08a0545deb21188bd779dc5205545ef03e85ee1975de32f58cf9777cbb22cf88bd776c07e0405dd700d8219774c95271989022c85dcf27e83a5772c02604045cb27c87161725dc702185f918ecada26b8639770c95e28a5dbf19e888176ecbb22fa5db7097964571dc88a2b89c7576cc2460125daf2ec88c52cdc6761c64b2b2cd88f62ca5dab2228c8a2b69c7722e9c761db5da7266836d375c7b218b84a1003c00e) (ReplayFast.packedGroup 6 0x4dcc29a2348bc222c88814d2cca22c289353c3cf0e4d2845a11b996d4d2db2e6f484626634f0f6da99ca1149bd13c2c7ea2204da32b98da21db4f07398968e5814f032b693493bed872636842e6244ef721f8c2d3b9c56a16385bd3b4df2271e4ecf64d97593b2c38e09c4eab3aa82ee0ba8e853aaceaa0be8e713aec2ee39c4eb30bf8ea93abc3325bd83c65d8452714988813a6cd060ad4bcb2f08c2d011cc6a24793723b98c8e32080462f2891e3a68eba3ab82ee3b44eaf15c859216f4e9b59a9f6e1688eca0bb8ead011cee624793720114e9720a87a9011cc823238c6a0118bcb3c18f0e3ac8b4e0bb83023b38e9608e8bc9011d36a32085c600880463c28eba7e0822a0bb83023b4963a3a64eef20c9e693b9c91e3bb8ee615993723bd8c6a59a8f0231c8efa2c2893628b88b275b537f0e18b993bbc91e4dc8ef600884260d18c6a59a8f0231c8efa15a85be3c0842601180321638eda298836e3bb8422291937e6549aea1149afd4dfcf023b68a62291937e10a843a65c537f6cc84ae68653733248c7a3c08c863be936b1659f6d4d3c80222e534b2269e1a1db4d771e886012fec9ba35d4bef2fb88422fe53132848aa14b9c81676a52bb04a9dcd2c6c026054485f004802605546070248962181464f217884a195864e1b64a7353083aa5504863219886229c8b1a2f8c5761504b1b29c88ca2348b1a2f881924ef4be32c68a722f885b64d29fbe4f892e64c493d22359fae4f7838e4f893c223287ea23387ca4f58ba62e092324b48a4e4ae53137ef88ca1d883821b1948e4ec52e77ef93e24f088ca21887e61fb884a1f292e60a0826a4d388d64f49fae4f787661d886c61ae8c2e19993120df93b54d3c8ca23388d272e90864308a4e7eb93dd4d2c8ca234934a0ed81924f2534b23288d2064934d2f8dfbe4f34b1b0598a722f88b1a7eb934a0f993b6530837e2a094a54d2d4b654d83d60ea94760dc943d2c6ca7216d8b1a5254be32f88a72219886216d85412f8ca727eb8be223287ee1f2936a550951653083aa51383827e9934a0a08a427f8536b21888ce212931230a8b0a490d2423208c7a48c53134c488ce48d8c8249153132338c723239239469c16e4884be329c87ea1fb88d21f2954a52d953616d83aa560943e0e083867e982822e98c7a7ae4b1b23288ce7f24a732188be22c689ee7eb9f460e9841600f811e4c48a7250a951a0f0937d29ccb1a7eb89ee2f888627d184160e9803e4c4811e7e48a7246993b20f0934d469cb1a7eb89ee0e9811e2f888627d1841600f931229c93560fd91a54d5d39e0f0943d469c8ce2349fb20af91a54c4c3864c451a723288d24694a737eb9f9223288d24f2953629c93560af91a54d5c8ce2349fb129cc3f60fa953629c94652c6cb1a2f885bd2c6cb1a1f28be221988621fa88ce212907a0e1853e1208ba27e752ef11f853d2c6dfe62f895064d589aa1f287ee09e8c6a23388d221283860e39c921289e1e2b38b8e7ae86522c6936a4dc92ee4decf160c190354bbc26209a92ed4dcc8d247284de41c536b233935e7b09f7a74a9f7d4d7c2ee0bd9f194d5c11e0e988fe724801201e833a4d0c36e0e4531327b832a1f987ea0dc8966269891d420c172477507b50e937a4d583c64e64be323287e61fa88ce234884a1f290820e0833a0cf83720e185b629a8ba606489a641e9c922f8507b0ca89ee2e283a628a803e73c8afe7184be323288ce29a87ee1f282824c4884a21888d230b907a2f893427ae826a3229ef9420dfea23285b653e885e1fa884a1f29372163851a126849e420807e0e38ba64d7821203f87664da895e27b86021b68a2d4dac8ca1d9884a21786e24a7943a4e2535f01f88d223281922338a6a21893124d795664da87667fc95554dac85e1f9884a1f2a0021b889f6196535f25789ee0e99ffa28a5083127849a23288ce29a88d2064937221887ee1f282820e489524209ffe50e50834b8934e4e7936a4d7826a12b83f242053134ea95424f8958251e82ae0fc9311800c8ca217884a19286e61d855672a695654dcd37253b556723288ce29a8a8a55954fb0de837e16d9fea14687ee1f28282218849a12794fa2579fff27b83a628a80167fec036747821d53ec84a1f287ea2e987ee0a0886230b94fa026896a1e8821e2c880367fdc90e0e954fb1f287ea2e987ee0a088ca21787e6234884a1b986661d8929e556955653e9ff32e09eb97fac51a7fa5fef55f95420f1944d7fac49a7f9c08a72454af04781f5523d4ae52383b254b54af0ea83c652b5c970c59c954c8c63618993217f8c26a06a8f2d7f7d4c20eb93a94dcd3720f0941950ed43a0f283c254b5fdb3478cda0365fd323f8a2d50ed4220f3943941edfd22349fda47d830241e5fdb0b982ee4345fd71fb87ca09e5313234931240e5fd3234905244282f646454572909225490d24232492394edd3b60fc83da4ef53b74ed83e651547b710587b5460ca4a4605fcf46c91a729091a57f2c3e6))) (q (q (ReplayFast.packedGroup 6 0x8028bce2d985420958cad255c956180468f1a3862a1754ccb3328335839c15204682d1838cf4e44d82fa43a60df47c91f631b91f95d8d0d64348c6e43350e33228c7e43856f75bd8c7e32290315bdd02631b90215bad6f65d883ce0ee96e9836c07a72460d724c8335102c4ae10248471689f6d1bfdcb63658a421bf82be21140b702d9f2d631d8c611784466bc58c7637842e63141f307181f111ae0c658e876910fe0d611a989610f995911ac46a10e98c5835d99a63c84466c160d359986326e960cf1848665832c48671260c720c8769830cd7e28585d53a6ce9a36b60bf321929182ecc8a31f91a1739cc8a2b79ce50b8c5ae0a69dfe2b287fa4ae82e1102c7c228e9fba238840982dc92e18c80e665285d53f1c73e3f160b342b82d538dc81626b9d1238d8b8582bc83a42bc28209e80b601f90ad645d9fe67583ba0ea83b664560ab1df877208a556f55b94fe2de9569829cc663294fcf3f3913a0c19265374c82e0838dd1753c0aa014819e0375cef24b9c966c0c5d66bbcd7e34a52ef0a68bce73b92ba150448b12292ed665c82e753595766599566c084526bb5997829999610b9b35829c42a10e997581fc32281f83451bfcd9672d86fd166c59a16f60a327b89e615058831c6872218681895bfc83a2e756cf5b398825b180725bf5883018806a620587761d844e65d4def1d78ded644d9126dc845e6745deb07282191efc7721de8b311c0cb6631946ff1c086fe1ef9de9827c23a0b7413f1708d2a34d8d7e2f78cda175813e037609b01489261a6a09718c85d5636d8ca636846e61d58b722b8b0673c4a0328083a5372c37a0a0402f00b803a0624b0f2c3882a37252c720092c5075c29e075478b2008789207c81620753d320d93d1201c77262d463b201863908bcc8208b5ca38029ca11bac6ea2e95fff7ff86d9824c482823cabe2cc5df31f39df1822c99a3876087155a05d820cb522e953574d5953581fc022247607b025834526dc9b62e960774ec9eda30c60732578b3181bcbea1168bf581acbb22fd54271df877a1084c4b0f09425211cc4a1ef8845819cc8e40a527b3208c8e49e60633208c8e43850df32090dd4b6cc8e32092d96bac6766ba5d6f3289d6d817ca122fd605b20a9ce9815c18a1c7427703f8275055c08e055427720d8275814c8922fd604f1b986de19d8765812d93e67383be5c560472249605810c77a2cb41d710681d580fc6761c8603b33d8d851e2c88a1e25ec719d9ec61ca4e4b2328e4980dc5f61ea501305d901180cc6763cb602f1b186ae1c6602b71b89cd809cd7e3785e4f19d875e7935d0f2479c827435d3774d876d742c7e208f9d09808c6161ff601f15488a1806c09a1976017016893e0cd6013073809608a4d770268d7553ec1ce53e600f174914978ac7d278a4413291912107fc1fe1045e372be9e35802c32e0ca8535801c9622579cd9800c08a0875fff2588a297fec8fe28a42c308c82c17fcc91628a5feb1559dd9368c89a3685fe702d80497f8c05a0cd44130a78411790de421b65227489816e3ee5fcb1fd8281776ca122fb5d3f2269d3d765dd967765ec71f6888117ccb2a21d88562ae85f225786d5739c8922059ec51c2c70a1ff4d4f1ea8d4e7395fbf3818e51784c1da78452634b2926249a52cb10992622b892c97ecc6723394c431618c417e9ccaa3344da307a8da17e7c94e2735f9772580ae4c95f7f128895e4e65e237888ccd798c8ee7985f7b6cd846a65d42777c882757d1c36e185899a1ca421720282157c6c1167b852974a5857a48e5ee302d818978bc09e78b4aab2858aa97b6c0967b25ec304581897a6c8fa2458a2d72ec8f67b855e35789cb9654cc9a654435f191835d79ec1ce14f5d3f2029d3d788c7c20d35e1b2798c652c9c8f22438b2576dc8f22438b21578c26209a95e176ac262639491325a80922445d9b65398d66229d9310b98bd757c7ca22055672af956574ac95e25887b1289c8f62438a2572eddb663552a7637825e592481f202881e4a94157047815571dc5562fb5b5705d900d6bfc95e2c85aeb1868729654cbb630b59371658ac960ec7d21ba575b16585bd59dc59677f563b1999e22198556725b8b25555c7221ca860e1da554b2338bce59d8541375dce62098dd50a4c8f20a454fb71298ba23d890e28b8c31374cdd209d54b7004801606254977a6839151ed85660683aa60e54772858aa150fc82e0809d99104c412075543b1f187e209d41d708d81d54f7c7c61f882794f5c7d276447336dc98de1e19b5503ac74e1d2873240340e7039800203a4f032028f014f4c23e03c82754f3dd5e2a853c32d98b5a10853bf2059c75389c4363894e3f2d18e3d4edc4667e550cb19490c917bc82617b4e2f31c8e2d4d2c5724d2534f222934d35dc96a35d4c271699e79230c8c230953b31259ed917ac82617a4847290884630f539f2cf88c51cddd121d486f73708e062aa460b1cd860a1bd45cb220812e172539b128849a2af8b21) (ReplayFast.packedGroup 6 0xc77200080ae0cda0d64be894a5289f665264d0f02c83ea0d348e3109842e509947d101e1f2522949234394b212c87de1f8834a134887221b886a21384060d49fba0fa92fa4ee9c267c69d3a4d8949e06f85663f0440787c948a238a1f6101947d87dc7de1f8834a134877a1df856610861f321c886e15385417f9c07a1dd877e0459fe587be1ea50d83ba50261eb0f183aa52a61e74fc82664c35d5f1f19d5d878c05a11782667f6833585cc1c633342cb1c682ca1c45c5725787bd655c8ee23c8a61651c03200f818963bc83603f9c554a8d2a21d3874a3fc52a33fa875a4a853b718aa1711c4c8ca1f68712220447304a818911bc47287893b661e846263b444311099466554443110846d878c4724ed84521169891877c3da7f04c5711798a514ac9f23158a61149c52a1496163014922706e80dd404d7b666483ca6f34edb073821d3a8d22605a901139fceda39f83063a860b718c85d94bbc1161c380c206345af16b92ed73bc05e73b6047017a0b538dcc9238d5fc70149fc533bc5a233b5ee7090a1611a3c93a1a35ddf2529ee574dc9e27374c6f31b9ddd62dcca262d4b5f2f48b5d280c1362804b0f22a8b0d0dae12e0da480b2029d3518ecc8618e5ec72329ec5552c2a25525e3731da0452d7cb5e78d5ee701d85dd2ccc8ee2408b5226e9ee62cc61db09980e185bd97a65a8b7665d616b0f683ee698603780d830a0bf919180dd0220c08f6d61dd8763d6488f2238fca80d8f1d223c88e85a9135223c88e80dc30a0c08f4d789c8aa80d5c2723488821f882d5707c8f285b5b5f7d58f361d390b9643c32a005803e04a824d61dc2fe0c0900161ccb5632957ef1b8876617986e55a2d7ee70a83ca66d4ebb70b9c262df9b5d3acc2621394eab20e9e253a7c8025a24e937118e92707449773684961ea4e931e1990d3a3de061fe9d1539cce723aa8e727468e923ac8e8539cce9e7468e720c28e8d39cceba7468e713aeceba39e58672908b4622f56eb22a8e95011c9060114a4f293857e61954c367398060eb9ad5397c3b25304bf32fc968e3974eab3aa8ec53a3c3063a34efb3be987210d844a61d4e7339b830239c4e9f3aa8ec639e83063a74eaf3ab96e911bd956876846e65161db655845a65160af2c5882e82b4efb61c8efa10c844665d522b05b9229875d6f25d283b25e44ef72168ef5874c8ae73661cf15a8a31402c14a0509009872d79a2e097f5871c4ba73761c31189d0986fc1c218d80e575fdc7a20d9d7d824c96e82461bb05281463d261b70c18f1986cd94e63561af86b98ca09a95d986bc262097963d7addeb60e9890e10861ab22c8e497dac5927da5de722086a677960af0848685106e0ae106a101855c2128555f4f7d39ed50a1c28615260cb2afa0c9869c23e0a061a30e1849d314cbba3149cb9867c5b27db6097017a095866c59e1345ee720a8ba533bc2de0b687fa21f9ee505ec3d602c8d0a05e8cee34d61972789dc10b2c2ca049988362081910d7c6ba0d761931ae8159863c26601580e1862c82e73661874f59f99860c07a795617f1f08dea3379fba26c84de038440b18c805e2859ced071c1c6102617b02b9da107ec78607e61773638cde03860c3038a0c233461731a481ba3fa504741181420528f2985bc90e2cc5f0726c9f0603850074018142051917180ecf4e2b78f6d401d0060528f6907ee03a07e448f1239ed5411cf12051904577dc83277d5e6b20c8b5679a616b0bf9091859d80e1ff61632d984d17b7c8a61579edd857cb4e77f615b0a68881855cb168166137272a135854c8ae220614f22c9ec5851c5368518541852c08209c61470a798b9850c8322e9613f16d9a9984ec236732613720c866984cc70e29a612f0cb8326130609724ba09584ac1b67ea61276a39a120f59851848c8aa17886d5847dbde6a683da68842172b88215846d02e31d901d823cb5620e9c9a2e7895282361175099c4a2b1888147ac0fe71e51bb47a91b947bc32e0ca8549471dc7274f51c347a91c146ed1ba471412f04b818d47ad1ee47f8ae647a51ef2b78ae247b5fe318c8d8146ecada46e5db723b9ff9406ddb67704fd34068fd23cc5d0b2519fe172bc2367424fd32b68fd1169c5a672b5f7b20a88ae2625adf0ba8fb1650d9422e08b7a6f159436f88b7e6f258db31c923511cd8da11c9f7911bc46e65044431109955651dade10d84626515adf657844a6b7611346a82e6421610f3ec912216482ea46a610b2d99dfd841c9c60cf8391809c83a79a5c13015892a18c8786176a02626c59ab70499ae24e99a9704c94a24f9c11840cb56132605f229855e81760b31638f8f15985bd3d8cca275d4f333d88f327468f8d82bd622767807e08a5ef382b82dd3d8def23d85b4b16c85ba6d2609f76f891d72ae0b282750172d59ca93e3cf8e40582ee3d8498b30a8b9a2e7898a2ef60ff328a0fb6c1999a10b9b3903cc23e03c9c7983ddbd6666a0f30ec9a9983bc94e2e660eb2ec8c7222f4257)) (q (ReplayFast.packedGroup 6 0x7d39cd9631cb5658784d1351c9e23515897764a1b1425d8c64259895637c0360068151630c016630540f10d940d11dd91211d8462119989511dd8de11d99797bccc8244858cf6d198ce11d99617b9c95a2ac5e7f25b9e7579bcc9e8575e671679ee52d3cb4e8505d0379f82423729d01796c21209c539f0a6854130dc90230d4f072ec8f064e75db314d9db21505e0321e829e2ea86e5775cb4e3175dc722a882a7365cef08e9ef275e5c5722a9e59695da5609c5c132f385496d2c42e10d99d13b6c2223b6849d6c3c3a6669ca020a8888155bd56e669992a0ef96f9669c3ca0ec975155bd7ca66783ae6aa556b87583be0f299213e3c5923e354bf2fe8b9952ec12a06354b30e086b613b838619a54ab23b9fd1528c3da524549f6558d89526c8b21b854930149f95522c8aa39247ff20a87fd520c8b21b6405702b9c9618d80564c950cb2598ab1194d0ca194880220390cd51fdb4a669842e6c354537708a2a25984414d8d36241c540b11b888d4bede560049f2d417d2fa41753eb0049e014eec2e64d8c2ee0ba8f354adcae64ad52fb0b982ee424505f417830246f52530bf8f91489c3063e54ebf0bb8ebd425d97a10c9959423c2ea3f24fc30c18f790d8c3621344eb30059dd5377c2fa3d44db31788ded0bcc2f23d94d230c18f9933dc3063cf4c130f583e66864be37ff8a3128ec222799496b1de87723038b21251c94655749574ff95761e19551251d5762df950124acbe655a491313a88e73588d31238cc6a2e0956d237c9e22578c0e28a4777542878653d46071f887c60a044931dc87da1f1866619a86ba78b42270a08225000c4924be800250286064ec93ea01583720e1945252094a202b897e1dd949a18ca1da33387c20d684a612b840251f477702b800250293b24fa80561dc84ee762861e1098482876a17251f4607124800250287721f687de1f194ba18183720e1945252094a22e8892a2df877678b84ee25c866a2ac86b61ae948a52a83ce4d84777528897e4be80ae000940a1f687c65268666017863226c8dde37a87c2336835a03884d612b925211f947d181d48212492fa4fa8056000940a1dc82660dc838651494a202b897e24a8b7e704949a13b861e7c144930008382502406f261806d000c00252041f318c9ced01bc77a1dd894e79b400307c800251483261de877612494b2266837a4be805a01b89e22478922253895e0cd94a252e8d1a2df8d6209a84f501bc06e87a948917ec9e229944930009452124949216d94be0df8a82528449301b887221b8be101bc566000945201b837a4be406f12493ea07c800251487e21f180d2099827e01b837e52e87de1f194a22e88b7e425406f07c87c612487e2034827e4fa826601b8002514834a52aa0163478cda17e936218193ba02a81aa036460703483261dd877e1f687c603081160128092526837e528866618c908d17ec34a52a8002514813a17e837e25a94a22a387be30494bd17ed49a25281f24d880660cd8d1e338800251494aa826837e52844931dc82221f887c61df822a114c07e0a041f31098452117846252293ea52e840607c9361101c08a82a41f307c834b3079c5507cc3ca52a400300081f2114842e52284fa51f41f31dc834a3478cda07c894a24f894624c949a52a94ba52886067d993624be806602b81b603780da187826635d93e907cc34a3478cda0008406526807607c936212484ae51f832e13e948a17e9fe64be80ae7ea826a07080e2527861e87a864b1b1876917ec5fa0d280023468d6221c87e20b485b60e394be1f787c65288ba62e08db27ae45fb0d2840652680764ee80b23478cda4be81aa7ea449307c93620d28d1a35887721df8eb213993ea096a00107cc0020d28d1228e8406526807617e8d1a33d83c2522864a52e84fa51f84924fa82620a981f1124c07e124a0a9192d48a13e8e2651f45fb0d2840652680763478cda23892f9101c4064d885fa0f0948917ecd1e33684064d888de000877217e89124be9f661929dc652886021ad88ee23c94aa2a394be29d88e652c491301988e302ba129237c08602692fa4fa80ae06da1e117ec4064d8806652785fa021809a4be93ea02b81ba87845fb52793623488d723478cda21a877221388de528897e238861e79085f9238c9b22a68a922a18b7e52f94aa52c94ba304a195237c7727d989564be861e02b9225101cd2235c8d1e336877202488de52784065289f6625592fa187805a02b826a03848df02487720d786ba528891217e897e52e861e2df89b1101c7721818a9252a434b00087720d2833601d80665269362181a1ea16c94890d2c7720d240031dc80020d2c94a24f894624c949a52a94ba52886064d883c25228c1e28c9d3640686b652c8b8e5278a8a52f40030008d323588d2a34587de1f8834a13488e252484b21dc877e0cd804e01b93ea139825a08740031f787e20d284d2238949212c87721018a3a3448002768835a52888de0cd8076016949a7d992f9) (ReplayFast.packedGroup 6 0x2e828a8878bc215a874e0ba901e3f68b3e88484da1078d551d3c1424078fda15a858288142b702e82b6328828a36b98b635581ee7468f92050856a88c42b702e828a201815a82382b6746856a4748f921d397aa7ab8769201c28a0ad80ba8879d1a46f91f22cf88b22f08806355889e07b8ae220289ae87c48071638ec63b082421dc882e7de81d6792837a03b84d20128cae88942b70a28d060a28dae887828a02e81420ad91f24728b3e08584da355856a2f0841f20b94ee201977d0addd1a0a240bb0a2a21e02e82b6107864f0ba9021107c28e2ec841e0ba8fca40090ba7b7962239581da340a01d107cbb20a382ea4078fca4008b6a7b7858233f8e563f68d563409d4607688a10adc28a2319d1a47d40bb0a280ba424902102ec28a31ba21e23190b642e9622767807e0768b560908e863a0828e2ec88a620e858e106a102134841e02e8cae49687e6232a05e4038e4239586fe340872e1ce82b63fc813a178864e19650bb3f288a63f68233284823142dc2ea2314d077468f91231cc6e0a2a21e34188c636b4d070909d9e2d5858e7e848c774691ca2d18d063909cb62319dad341cbb2229a08531be21e31b901e3f290222da8d0636ac5863ec4d070a28c6e3f2901e88790222b78f063958daa7388d5620b8e863a08f927418d0531bc28a31b909374682ea47d4c6f0a282ea31b8daf74691bd31be21e74691f22b78f063909cb631b91a9341e21e74691f24728b6a231c57e46a48bf20b9d8a7d3a1890a2cf360ba828a42e909241c88c634188be4334d07424a21e2cf8d063558cfe4b0a209341c8ae2be48c741c828a42ea21e4348bb27b78e4272d967e42990861eec57e36d428b3cd82ea42490720a287ba43488bf328856a87d47bb424a21e2ec88c63559e9258187ba42d8e4272d88be59f8a3e4299e4e61990c1231e21e22a882a2ec9f0e59f9f3a4298ace2d18f063909cb688d88c50a2cf36050909288790ce2cf9ca2355889e07b9ce28828dae7308d060a25ca34339d8243488b22bec56a2f085927c39cfa72887d62be9f39760e21e4248b6a760a23715f908588cd7ba88898f142fca1228590bd88bc1ce7d6622b66497b60eb9a95887e1fe887622719f8f09888d8de7d6621f47e9d1a4355d0708e9d057cfd3b2666424b7cf9f3a092a101886ce4272d8e2d82bdf7a82b62170ba901d884c216883c2ea3f6620b424821642962071369b1e880c5b66ce61ff0ba902548ac16a48a61fb096888d496c77249661f762d8a39581cae63c1c8a65814c6f2918c6d2dacade2da4a3b28e8d552dac8a63c1421713682150d8cb6a0d861f37ab91cd87ada8e6df83d2684428b0a282b57d8c03a7d861db2df97c5823c142823480705688aa201599722a9995875c6021b951c300591c1273cbb2817463f18f89cd866d09e17490a1470c67e790421722781ee08551bb46e91c1853cb12418456f328856d82dc92e82d4b672d9a199071c43207147b72f487b525ac95e25a556712095651a3c05e1a35f7b20ba1d50d7c0920d7413f014813d16acb067de425716a825572bc7ee72b417b0448179314cc5224d51bb2dc91b9368c8ca853480f2038da1855c2a219f9d0d075c20207560af32ba1b117fc83a2c58212855a0ae09c93d617f61d70839e257bac5367ba854117fc5fe2e8525b496a1b31dc8b0e22aa09f720a09d76fcb5273d9c8276f60233928bd67209cf680861732729df5399ca0e39944bb12e8a29823c14a4005d8359f90a5727c6a6056522f0bb8f15487cbb272751e7760876d132cb56090a08e13251872b992cd2f1cbc678e50ff2958191431da122a39a15172c8b61724e671d28aa1355ce6635590c674690fd431cf3235582fa4614d5735591e6399504b48b8a42291921d399d0c64128e66461615b5558761431cd5643182fe3cc61531ca898b214887630a457315c88b22c2934a2888989479dd1a47982ea3cc5d031639d01850c56616bc5920a682da73f85ad15bc8b22ed856d84ac59e79b61133208e3d7b4c7527b4441b0909016106606f2ec8e3e727ce625a3a05d515cca23b952c30a29cc1399c30a3cc4d570c18f312faca121cd44bf12f8bea66283ce5c14beb0f183ca5eb44bf5fc99ba0f09bbd08ccbb22d182321609c9e3988e665a38d562fa8bf681b84bd1c4c7124b08a4a4914713291945504bc0c61f688821c4812d2b1c8d210894262b1a159839d7ba6f5a0030ef9a996d2c3be591556b55a9a7287583ae65b5af32168545656db4a6bc995a1189b196d2db4a65e844a6dc5ed77b29ed624d4bbb2ee891d2f2c56a2f24bbb22b8bba2be8c297ffc7728545f877e182ee7ea5fe784491217f4c01e010822933fc1ee7388cfe807423708d82297eac2f64155f970bf90253a6c1ee2278e9a7385f0720b9f057d9df6609782625845f67575826a6285f1b01ea1828395f0722b9d8a7d3a1d169ec8ae1ec5a5b69698a269e844e6925a5b7c198ae10c9a597c1c46610d989d764c4e23ed5913)))) (q (q (q (ReplayFast.packedGroup 6 0x19089d70e09665190c38a666808e0dc9a224ac991e6a6868a1ae9ba607c83d6795986118bc62e0e1999918bc3564249bd60e1999a0e2d91e83c435717a868a6f7838a0d5838259986426f289d6688893e5ee8ec2014862e6189f9284781f27f09ba634a86b632a9bba06e814d18bc052067862d275c3720d542cf0b3839d190c3860d5c38a6f785ea66683566f286426189f92275464366683566f28642688838a6f785ea1a29fb634a8caa35f89325ee8ec20198df124cc9321a286c61b39bba6e9807644546436f783566f2999a0e285ea19089d76a683ae5ee893f1b19159190c3560e29f9261894ae5ee837a14cdbca17a868a599819e184863683486b66ee4357666838a6f785ea1a2837e68885326a6a11e0eb97ba1b186ce6ee9ba60d5838e5994357252807602b862a6c0835514cc5ea0e2999a0df9a226f7868a27b9f92737986214c97ba3b08066068862d14cc5ea22c838a7e498626f7953e55086c61ab9bba80f937214986f26e382be43e438b6f79bd614c838a6a683b266683866f592be6f7438b6f586420e292bd190dbd666683ca83697b90c4c0b224f89d61a2835634a83126e986ba190431335f89820c485c201d9dde3738cca1e08ad62ab84267359be114cdbde6f585320e192bd14cd6666f79bd66668a3668892be6f780ae6f583b26a683ca5ee805a24f85ea2da98620fc8cca109811e54f95426ce846210b845e6f89b0663c89522af9c4a14b85320ca8a020e98e7e22088fe77e88aa7aa4b6b17a868f550953e2da811e6ce8a7e1a34b6b0249e551a3dbba6f59ba61a3862a3639dee337a18e63c4a7f28086c214985bd28ddbd66f7837e4af46971499b8d190ca7e6ee462f7ed9fb20534613014810a7539fa605345eb18483821a5815a5ee8ec266685ea6ee862e6f283ae6a69f9261891766e9896272c462f6668696056911d17ad99a1a5861205697ba2da872e1da87621908a3218b8f5a0eb9a9a7e49cb225785ea3cc934e3708e0651d8a3e854462f1a5999a05697ba0eb9a9a7e490b9184c6965998bba2598d8a6f7815a5ee8e866ee8e7206e862e18791266e99e2e20983860dc866a6f29a2218494a228d89ee6a64e871a58bba2598a3228b89e63a191d378b9d1e7624e871a58bba2598d8a1da8a320e19bde58e87d27588afa0568e85456ca866ee4bbb1a5999a05697ba4568bba6f2515b599915a6ee815a5ee81ba1a58ec243092526e9515b599999a1a5815a5ee876a18783ae4889a9a2579f926f898627538cd2345a1c26ce511f5ee8bbb25392091a4c3ae6a6462f18b9ba61a4862a4564a3725983222ee8a351a5dbd61a59bba496838644746971a591d20e09999474c15a424d7ba0f29bd51a5c15a5ee96666f58696618819e2858f591a5dbd61a591d26f24697599815a5ee9bd62da86961919091447c15a5ee911e6f552bf29d9bc9195c6561da4feb1d68fe94acca926ee525b2a49bc9494c962488d99a482c3ae72c9a99474df02460ca766f7517706990c1449c5ce0e18661447c3ca666511718985d53fac74a3fa50c3189869224b8d81249c9261a69fe13b0c10e0428ec26a646971da9bba06e86963fac7523fa50bb06898613a1ce865ee50b706d97b9424dba61a681b63d64ec712c9da1292c3820e18a493b0df926184e9b1c39c8d3a1c1b65994a4b8349bc91d1cd062908a46447441f1d1900105dc176291841d05dd2be292923905bc16e3d781763d2416f05a816e4474daf44189ae43c4dab3e089ae3e54d074609129340c3ae5ee4cff449903a137911531bc14645d4b6b45b8f6605681465ee4afb3dc8a463d248a340e8a46415474f1d39361078c8f62438a2902ecb6a2be889e0ad80ba09681e263c8eb2228808a31b8219228d7ba2fd9eda66683ae2284c6f7b581ce83e4bf76f589360f29f3d2becafa2dae1fa02e4b1f0869dea79e4afb02e889e0ad825a3288afa0888b1d2bec0ba227825a22b8afa1d34b5f5df995e0eb9a5d2c7c1e263284e27c248c75df995e0f29b2d22fc07a7728151228c1f66a6489f02e88a222748a72848a164ac48a302e82fe1d3a03640988a62eca0863909cb6228a0ea2d1967e7bf48a32918fb1227c25a49b926a2eca05e3909cb6228889e49348a338f9209227d67e41742b702e82b60b982fe59f8f91203e00612e48072ec880d0adc56a0ad474f0b99251107ca4248842b702e82fe80d9efe4098a122298bb22fd8e4272d8e3e3ec428b3ac9ded02ec2b642380ba107828a62d8d5607b8ca220e856a2f0954254fa23263c81428239fd23a188b25dc8bca73ca0762878af283f9cf62c09c4a0908b1d107c2b6423a21e0a280ba0ad841e1d3828e15a858e0ba901e3a68d56201815a22748072f0856a7de8806227cdaa5e84807054811e04685411d3c28a10780ba88781424078b3e82381421d38d5622781ee2b8880a26b9eae3fc474f163856a22c8e863a0813a090882e22f8b5e7929eae0d8838e3fc9c6226b84bd107c2b642382b6) (ReplayFast.packedGroup 6 0x2be852a51d8a4616490261bbc2ee3e7452b3ec8c823ef435f0e18eae0ca91260678a020d78e7e86e8fb23ed8faa32389ba2708fba3bd9df90d7ce864478af505fc38e042965a0e1998e0169b2e54a952e05f9e560568092022868a6e698e6252845e0cd8d1234787c233885d618a9bae29f9ca26a4a1de6f3417f04298560e3965a0e1998e0169b2e056868a1bb9a920f58952261898e6eb835e332894a05f8529263cce606b920a3ed8b7266149536a483d60449bce7ed89de0b3c2ce34a46ef647811e7249bce77b80927ed98e66e68d2a117894a345833506ec1ba5ea819e61341bb06e81ae5ad410b0e1810a3ab8a7a4048986387861f3ab911e4da966a48c410b0e18a9629e810a056861e647963a657953229f461f3169ca2528410b0e1838e29e92b22828a161bb832a647811e58e8e726649b320d79c9e016815a77b9b9e1b098ea099845e8058d1e33885d62ba861e6f68766254872a2639c6675c810a2f18c2e4b646ef0e1838e29e92b22828a162a59866316835e33294a2261817e496852b48284b2661921231e8c9248d9d2248e417f01798de7d8942240a80ae09a81aa0368cce3348cea35f85d618787661bb817e0058022022987a695a1e24948f1905fc15a1b08152041811a05f92c214a9de54acd2b2647965d728c70e4be5be307c9ba56c0da0605640df02b80dd46bd1ae5ad81aa5695aef4b6a03631c8c8e7e5919544adef244a584b2808a6a38792ba6125aeb07095a5276c8562765adf2159e0d6a5c85a7915a0722c8bc93b7cc823b7598702b84b20d38d3235884ea13c842609682660a2987933bccee6609ade46a59830c182ee3dd59271d99aea1da41032d489863bb9f9a0408391447d9364ae85964479125646d91a43152db81890d231c90d54b4d9264b692d231c92cd649cc7a3248c864b558a76299925657d52e29e9535523e1e653a54235239421649dbbe29e9bc1646e1262a39a920f59855632db2e2a39b29629ca822a39bcd61ed8a661e83b263958676979b2e0ec995d48fd23e3248c86408523f819901d48cd23648c8c8e48f52373248c8648d4fb73ed8c923ec584b265871d352da0e6a283da6ec49a72698d49605df9a78283915dcc7564a856f75bd9bae2a39ba95bdca962a69bbd58ed63a6ec8a7a6eb563b2a28a966f3560719d80c953bddf284d4e9b5858e9a59754a366483b26a541a759495a606995c951ddbce68583ee6e04bbb2ee9a0d4fcc0c27cb4ccb3329b994afdbbe6a383be5eb525b4af9259447c3ea44753634309bbd4b0c0024f183d651852bf4af98260f498314afc3ea0f799d94acd5ee59683b2585525b6129a060f59a81494d92664683d66054c5b3169bad488c3de6a543e76f09a8e0f99851482da8265f83b26e051af06881b65724dcf373972145dd7b65c883da5d3512761596b60f29815447d97e6e091170f297a13a1cdce3a183ca6f383f26154df337c9a152dacb6a68550c366283b26a350bb3a891ad40ad8563b0d8160ec98313a6c3da58047ff1dc87fd3a1d9920fc981537cd7220f29919373d7b60fc96b5360dbae66183ca5ea4ce7235a10d304cc1268699da0f99825304cce630483da6164ce76a583f260c4ccb66083b26a14c5b6a283b26614bbb6ec83f26134b6b64683b26764af72618e1d2b5caf64cc4a4b2cc8b99275cf423cf8c763cd49a7234a16524cce1a23649271f7886e31640df01480dd1b2c6ca463919e31d91991b2e0ba7c4469f5bda11a40a45eb17a90d91a5cb0273d8ba61f389a51a4cb826cb462f54e951e1e193f117adf16433410b0ca9c8100fc10a00f83866f2838259985ea1a283565ee8ec2014837268880ae18b86b66ee81ba18d814e7e980dd18bc5ea1a2810a00f838259983866f283565ee8ec26e9a0d224b81b636043570e096661a286ce0e19ba66f28372292892e017a0966889b3a35e8ce236380ae25fa17d00fd99a04285ea00f966618b9bba0d59a9a340837a688999a86098620e39bca25f89326bb8d090d5c10a0d585ea54f95427e494ae07d853261897ba04188b21b281a674d9ba64309bc918bc10a0d585ea54f95421b186be5ee869214cc9e26c38bc22f3995628a403f666810a17a80d218b9a221a59bba00f9a9a34080ae016868a1b39ba6252862a1758d8e33781c2037403f042835617a953e550832a7e494ae07d8a0261897ba00f813214c894e2619dfa74d4697034999a04285ea1b197ba1a4810a17a86c65ee86be0d589e254f95427e481f66c3986204c8bc2871853118bc0d20d5810a27885ea26685fa298867618b80ca19cce1a0db462f042835617a86c67e397ba618837e14c410b2b589d66f5862e6f292b218b9bca2da9a2225f85ea0d59bd60e297ba014868a54f95422ee9862042819e249814e6e98ce61a786b219c9c9634283ea1a59a992eec35617a9bd618b9bca0e297ba4aea0012dac3722b5d99a17a83566f5862e6f2838a2abc3ca5ee464374e8e9a84c8992781438b0e2999a)) (q (ReplayFast.packedGroup 6 0x2c287c61f586766c3871e1b1835e0e091ae05f810200899562788a2a298890a39c8c3652f8b062648eee3519f9a3008c1a2c28ba61f59fae1f19b0e0d793b20e0a1ae3cd8c823d0435f2788a6252a8a6a26586761c786c630d8d467eb83922d79d9614a835e24983627ba435f275835d14adfae223852a0d792520eb8c552c6dd8a5208d890b3cc02757417f4b4810200889e23518a6a298924202d899652a817e84c82ce0e08b622c68bbb5ea81b65944b630459ca50b3c02204092d23518a6a49080b62788a6226594aa05fa1327e482ce8608ece2c6c1be2a697ad2bedebe49d8c8249942cf0088102351839105fc67622c9c6e1c786c605f9fae0d7814246b89d614c9dce4f195260b39d1a05a8dad275d2520eb81a260c435f5c893765ad85320d7446b1b1846a2588d891a5d6160eb95ed044d7225eb95a607c97a5008d936008404727b8111008c02204089ee01192d20b2caae28a417f0e091ad011c0220408e7201189ee0ca82ca04080222f081f604c8a0227b9e8a7e480b64908dce050869622c8da22759a1a54c817e61649d72918d051a5c0220409f92011816221d8bb90b2caae0b242cf0099ea50b2c6962e641a731c926d011c38e0118102253802227b832a28a8e722f78bf9044cbc26c340474b48102253802227b832a7e48e1239c88b201181121a8924207d8bc204c8da21d989be743946654d83f24f2411306980b5011c10252b80230118382044810201182ca01182ce00881122be8b9a06493b23a6917686b81b609c89d52bec04602381927958c111a3cbf6320868d008c112040804625983220b39d762e69df20d18af2008809e2be9df628789ea1da871a4a78a0b6ea89df2a09bb1249ca0a843469375d9f310b3c38601142cb25988ce2498c9678e885621f84b906edefa433411301181120e099360b280b65ed81b65974113011808e795810239c8c124908b6248c40b71a481b9011d93604080b688a82ca277811245d8a822918b1a01182ce2fdd032323868d011caae2f78a1e0118af92c6cefe3a283063ad41132ab8e7e0648bde28781122bed4be2fe8695277c0b688a82ca2a08a8a3b3876a2728a7d0b2d24245d8a8229182ca0b3c1b63a6838e68483da6a342cb1a49025064c19232098d9064d23a3239245044cede3b540b704081120b3815a02d86c604082ce26e815a1b486ae2778aae28a89e616f82ca1648191277ce722f78b190b3c3124908d4a2358afa06e41130408c124908aae04486c62da41133049242056a03e044852a21d87421d589ca48541133049a0e6a29bb261389de7ed81120b348772a68a8a6f041638568b6a21488760584bdf2bc8c512daca2e27aa1592d8dd622d68b622c6df62718815902dc39277ca02e02d4afb070a1823a64aaf257a0ed29fd98a5eb83ae6a34a3765f9a820eb97a1282cc8244a8302422498f32490dd1a4cc82324902d1a3d026190cc7240843131b1815906edef64074103040837206e999a06e9bd60c486426478aad190c1ba28d81010c4c3120dc81010c4e0f606ec1020c48642266893238741a706e81a50c4c1020c483723ab43130c48102190837e1a4868e61546930c48102190837e6ef83720e2899a0db98662e084a60de965a056868a63780aa5bda1926e6a09618c8d863638d6233784ea13ca18e109825a32e98790c4c1020dc83122a390c11a3d2ee5bd46430c498a50e2c0122c643130df81030409a226f583126f2838a6a6868e5ee8a762a49bde6ee864261883ca66683825999b3a0679bd600f8a1228586920fa9b8e163851a6c182a612b98f22fd8fe11a4cfba6818fa91a3d91e460438b29d9bde0e283be5ee438b0e281590c4c1026889bd60e1838e66696660ec9a9a2ab80ae6f5991e0569b026f7868e61883f20c4461f1648f75042c11e72941030428102431431736687fa7e64103042831626398a64ae9dce0098016040838263286922a38b825ec9856596819e18783ea6e0851a16385966be8e1e09a84ae2648f227e68fdd1a4d8525eb965602c819e18783ea6df851a1659af6387826a12b897a7f18d260d6461f3ed966a14a410362984be1878a8e38797b204092d22f288b21a49005263c11e7249ca601e83910c5c10a0c5898e5bd98a674e870e1d98a6a2d38846168923287a9f722a383d26a4498f0c58eae0e0810a4af991a2a397b2615965a0678f4a33b8529254de2a7e6435f0f5974d0c5c10a0c592fa5bd870e6294317042835e6ef9a92615897e3428d2a35f815a1a283160e089525964317056868a6379a926ef897e6158d0a34a8d7e34583d602c81120c5998e5bda1926e685c207c8076777965a8358bde1e0807a10981de08a9879254e0966e6a1925bd435f2a3810a0d78382254815a614a1265bd8a121b081aa14a99523ee49532a396550d7ca8e4d8417f0fa83f26e19536149410b042817e685838637c991e29e9a1905fc3862da410b0e1817e3ab810a5ec838e596952a54b835e4ae901264d81b6) (ReplayFast.packedGroup 5 0x1bc8fb23eb87521c98fa50d7c32600898626889666040846a6f2835e6f783f216681630588a310d7c0225999a220c9846a6f29862550953e040835e1a286be1ad85326e9841e6a6446b008986202b810225383866ce999a01683e66f78b6a0fc9fc21b186b634a8d365ee9ba63458cda067894a0cd9d9203643e72538d8a261a02a17e4327008986268896660f99bba06b83266f294ee77c86363fc92a21cf8e463fb4327008986200f810228189aa272832659a8d450f9c1022ab80226ce986268896660f99bca0e48b9a4ec98f2099846a6f78b6a0fc859b1a286b66f8446b0089bca5998102362846a1a286b65ee9ba6067a0450f9c02200f810228189aa272864a5ee819e00c83276f783f23ec8fa6225873500ccd464da9d35008c59a0c9802200c80c204083e64b49db619c43e728c9f920df8b9a77ca1960f9459b0c980320409f92008837e030871674880ca275859a7b04717008832600c81027e4837e0309e3e0db89a252a83e7275a02e4fc43270dc80210b3c9e22668a621679e3d032c9e23794033008837a0b380ca00c99364b442cf00881022ab80ca39c80320c982ce7fe89090b3c0ca39c80220dc837e00c81020648a320b383e621d86c627740cb008837e00c8102278899a17e8a621c5923248f8a3224c867671b885e19280ca7d1859e2418a9a6a2984e0f79b79241d85259581ae6ea485f00c8bba1c5c10227882ca00cc032008832604087160df890639c8b622829d22758899e2d6836e718885d282d4ae2c29241241c9e22668a662989d220c4815a5819da51c5d1ae1c548772a0a2291c5c0324da80b500cc0220408aae2c68b9a2bc803239c871621d8a091c5c326278899a17e8a56298403300c8b4e77d8e721ad8906058403377c83261da876628786a21ca899a2988716756859e00c4bbb46b923d2d8c6c60584b1b0df80210b3c32627b837e07d8a0204c82cd2c2c3e6277c87627742cf2ab8b9a73d8a2a30682ce2e949d788a8a8229f46971a595a5249c05e82d490b2ab8bc500cc03276949070c989e2266995630d891d1c5cb022e646932ee81be6ba452b6b8a095107c3d607c435f36289660e4417f3fa841e4a840235d6802204089e20d78a62264890a2418a6a1c5a13230d9956351817e52f8eee28a94aa3068b062c2852a5208b1a79080860e4452b1a4839201e98150d7c17e04080222789fae3518a6a298995630d8e72242899626494be3bb9f9a2e98a2a52a8c023068b06))) (q (ReplayFast.packedGroup 4 0x40c10278f80ca0b3a10902ac022040805a7e49a9a00c8372666837e6f280aa6f783d634040ab016802200c9b3a0df9bca59981022789f8e78f80ca6ee9d2218da19628a8b9a65089621988ff5016c0225998102618805a06b819e6ee83125ee405b008966600c8372666805a0df9bca0c99bde4568022599986202a8102058868a1ad9ba683485290c9c02261880320df9bca0dc999a5998102278899a0328a6624c9a9a0c99bba107863611a96060f7836e1679b8d0c9c0220408312340403f23984e500cc022688966600f81020c99f9200c9bca0d59bde84783d65ee81420d791590f5c022040893e056435f008966600f8102524814a83486b63ea435700896660c980326f2810200f835e6ee841e1a29b3a0e481c209a835686fa0465ee8cd66e982a63589d8a63c84264ec994213d435f84c9d3a1c3884676d85f900cc0220409f926a69a2202b83866ce999a00c9bde8479fc20eb8d365ee8cda045815a77b86ce1b198f26e99bba18aa18d0c9c022688966604098620c9835e6ee81ae0fc83e66f28636107846a0fa83d66e39a9a165984911acfb23e9873e71b8fad107c0226ee96660408d8a05689625ee9ba619893b50fcc0226ee98626f783f2) (ReplayFast.packedGroup 0 0xcc03200896660df9bca01680aa0409bde0f590b5))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(3,276136600307031751799606276),(8,34409087548),(10,28494080647),(11,42810511),(12,34409091132),(15,20279910230040),(17,8917962508575915),(21,1894364943970738185),(27,16455825729186),(45,34156380688),(46,8949217221441565),(50,34154076839),(55,9293627272469001),(57,18151611834377),(58,54043213),(60,52769415),(66,44911245),(68,561868901121098636954983436),(75,8811378326189199),(79,1394021749116984053993990),(85,27425327757),(86,104589),(87,14042972367501),(91,27656992783),(93,34145361504),(94,3591766132924431),(95,27432886800),(96,3735817413582200452),(97,24206461153357),(100,34157429294),(101,211743),(102,14311925762056),(105,8949217363279924),(110,8953893375754264),(113,13690644608068105),(117,28636426899),(120,66184941),(124,3699591022661129),(125,62215818),(126,2999706027902262848004),(127,47526547),(129,3843905110712587398),(133,2310108438557649437),(136,28501422229),(137,1996073755959576039556),(139,2292129226040578622),(140,2310320026766043679),(141,7471476963617412),(145,49888915),(146,1178123727793693478709400),(147,6838846670838916),(148,6838365634497668),(149,8985371742131332),(156,40183944),(157,15969947824788),(161,2310084218940546442394),(162,24199113357),(164,17075375286452),(173,4582319454444091421),(176,10066998415078414),(178,17626074307306),(180,21381065870),(181,25543128214),(182,25543128206),(183,25543126158),(184,34426672799),(188,12893042713),(196,62235277),(197,9024341583145096),(205,20079522630148),(209,30648912516),(210,16868136811188),(211,20210785996294),(212,20217230548007),(214,20217230544390),(216,31054196374),(218,1144975072032787807147140),(219,30917873286),(226,72327),(231,20492643227146),(233,61429386),(249,17074570515086),(256,32931145381),(257,28367202957),(258,3842321375841801),(260,17074798620),(262,17139653766809),(264,16654588274322),(271,4618312934497517621),(272,16792832002101),(276,14863981685381),(283,16792828323893),(284,22992723590),(285,9023988857634869),(286,34154076902),(290,8809174059529365),(291,32932973188),(292,8177301155289736),(293,7755433906367141),(301,21113000455220),(302,4547982818469323930),(303,8319480007563368),(304,25549431974),(305,310076423789508079160162360),(306,2365731645361940687001),(315,28506688165),(329,7826077127376555),(332,8425381299332267),(333,25550742698),(334,33460399240),(347,17557489031861),(348,2365749660037344225954),(361,33468279455),(362,2365749660863051692194),(363,66943135),(370,1192346509959135426065551),(373,11406618723912196),(374,11406619797654020),(375,11406619798702596),(378,4584540746040012824),(379,14665218624645),(380,4548476777151961780),(382,32140283086),(383,33476143769),(384,15696547383940),(385,55390856),(386,11759152459977801),(388,1371629487807797769),(391,25647660048),(392,204577),(395,4402950633113561660),(398,7588468145489220104),(399,1173420042735694469767830),(400,17334655565840),(403,17333976317469),(404,33341648985),(405,31327623305),(408,15970888681608),(411,7335878509758284834),(417,16796599290004),(419,34157429264),(420,7331287482267665),(421,3392699551858063368),(423,17488635036176),(434,17488635036188),(439,16245767637132),(442,4620463863257198246),(443,8947705124764176),(445,24275183521872),(446,204595),(447,14539958832373279),(448,17557083487415),(450,2273262788112292355734),(452,17488624023663),(454,16383207118022),(455,14321487285390),(456,16383207117966),(457,16383207117454),(458,16383071587470),(460,4620284494132324920),(461,4511035314976841),(465,34145361436),(467,21246296093),(475,11970670340647444),(477,8599512928251925),(482,23380216818244),(483,33750894781),(489,34273585817),(490,15147331848340),(491,34013014681),(492,16797136160916),(493,33081648821),(494,13449243309403695),(495,17350251357876),(496,199463),(511,8777843493670038),(513,2310320025827830297),(514,1182775522678407211540),(515,2328566991812086310042),(516,12393711870980176),(519,28506649177),(520,605636407631978352910398),(529,66976415),(536,58554549),(547,47263796),(551,4584536069885687837),(552,17475177297944),(553,33876400736),(558,12393708111573072),(559,26883463817),(560,8744182524436),(561,8316453123029048),(566,32125834919),(567,34558303981),(568,8600958062096953),(569,160551),(570,7011619336587609122),(578,2365785690350496089250),(580,20288366734388),(585,22279225379337),(586,4403690527253647421),(589,17626207213756),(593,8601235780072044),(596,17625667154568),(597,4403831274281687125),(602,17694255864531),(610,17626207196860),(611,8953893375754776),(617,595841864647958121848575108),(621,9024343482675401),(627,26130614385181),(630,17280318675596),(636,8425243860378778),(637,32936921749),(639,4241209726855632538),(640,104107),(649,33886689996),(652,66181836),(653,3429362083113761852),(654,1210884567537011701869085),(658,9024550044028596),(659,2198590285407066021390),(660,4511953607518947994),(662,10315903189158404),(666,66707150),(667,17418838718652),(668,9022548975616037),(671,4185966820512026684),(681,12956662094667823),(682,25305974612045),(683,34425133797),(684,30651271829),(686,8883743705385140),(689,3970287446398942866),(690,34426707134),(693,17625670870741),(698,22280833894933),(699,33885115557),(701,34154074795),(702,17488080339508),(704,4566420599288202402),(707,33480354509),(711,4510297601528113796),(713,17350658479796),(714,17350658468020),(716,9024550047436468),(717,16383207119558),(727,6626366312183864),(729,34273578134),(738,31863166629),(742,34425137384),(746,16862759955090),(751,8918925657080994),(753,2365785690349556040866),(754,34426181852),(759,17626208528060),(760,4547983230514599052),(762,4512203546081353),(763,13378874294458428),(764,310076433066994231655051324),(770,24472538767),(777,34005150367),(781,66709231),(783,13449243308645438),(784,4476744291606047),(785,1155123526658519496760),(786,7436981239314957),(788,17626207217340),(790,4258729339753898044),(791,17626477227198),(792,17626477223102),(793,17557085609150),(795,8950866202599949),(810,201485),(811,13353362459780),(812,33885641444),(813,7789308166874244),(814,12389946041485),(815,6836922121784452),(816,12393570708109),(817,4511953607518925965),(822,207625),(828,5640338248188568580),(829,8876923795290648),(830,61429391),(831,8738251638856732),(832,4618310318302451237),(834,20217227660815),(835,20211996053007),(837,201509),(840,8877336112151581),(843,33484826825),(847,199467),(848,160549),(849,34154076905),(851,2328765853883132373140),(853,108628),(856,204601),(858,201533),(859,204607),(860,208745),(861,32935873173),(863,201541),(864,4258729338942300220),(866,32140282060),(867,208709),(868,28636441241),(869,211791),(870,17131724417160),(871,7614145858209928),(872,4566455298993501326),(874,8739489407319056),(875,8739489407319068),(876,8177646374329033),(877,13449243309407287),(881,220001),(882,29034885782),(884,15146913442949),(885,4403268462851484308),(886,16455002835080),(887,12519978057244),(891,8177645568496324),(893,17143959761079),(897,217969),(898,28642218644),(900,31871062732),(901,8811378329070221),(902,67239607),(903,34154073259),(904,8177095005516424),(905,21043878323751),(907,26267918556703),(908,17139119786120),(909,4265433515735113),(910,2310120247737570400922),(911,26268053302831),(914,8811239547181722),(918,58027701),(919,9022546548677157),(921,12956661827813965),(924,195),(931,67239583),(932,2365587142040608627797),(933,17140733544596),(935,2310249452542388765),(936,17344989511183),(938,33461973640),(939,16243074091148),(940,24199113355),(942,4620286976086569552),(943,6344409482553373),(944,3392699552119420942),(945,10351429409852934),(946,61158036),(947,7331291516180560),(948,15969947824776),(950,4402985264509692548),(953,67238583),(955,34425138377),(957,17626205091995),(958,16791486146613),(960,2310249455769659924),(961,6849983777411725341),(962,8813096316015770),(963,8601229862164533),(972,55617552),(984,34022478005),(995,67201695),(1008,6344057686080541),(1009,7260363196491792),(1011,33333243956),(1012,8883532698020368),(1013,14043215051277),(1026,17482160552461),(1029,17136699140758),(1030,17350658480852),(1041,27420274701),(1042,17483255307860),(1047,12390752086045),(1048,17144231348952),(1054,16247776430220),(1056,2328006287038678049295),(1059,12382404361757),(1060,4620002468326045733),(1061,9019453372170293),(1066,8738251657244184),(1067,3897946999632505999),(1070,8880639217523727),(1071,17344728455704),(1074,31859231381),(1080,4584534145881129496),(1087,2356327778596313185423),(1093,3429360014127036453),(1097,4258023999280281614),(1109,17479206497820),(1121,4548362410733382197),(1129,7254583902216719),(1133,3284964586412337181),(1134,4548368741397228062),(1136,3970641080187164811),(1137,28672830777876),(1140,4620604871867201701),(1145,605636533943530016765972),(1146,52769430),(1147,33604322970),(1154,4258096021056289852),(1159,26336772815389),(1160,2198555240602088267279),(1161,8736598086925341),(1162,8951003642339855),(1163,5569589177233424),(1164,33887945262),(1167,33887945232),(1168,34156380718),(1175,17344735795764),(1176,8881054486424160),(1182,8954172011758132),(1189,8949354391961119),(1193,9017388024492057),(1197,1154012533642957436501533),(1198,62740111),(1201,23380216818196),(1202,8881046566518837),(1204,34157490305),(1206,17488609870360),(1209,4406374609231892),(1214,54075021),(1220,25305980132432),(1224,7859602274427465),(1225,10384339718376452),(1226,32805067465),(1227,25543126155),(1228,17625670871253),(1232,8178604274946182),(1234,34022480053),(1235,24206461151824),(1237,8389230276450414),(1239,39895583),(1240,4259573764684042300),(1242,130813),(1244,17414267180191),(1246,10878103862296),(1247,34425137317),(1254,2328765360748400822420),(1255,17205419922591),(1260,64309909),(1262,39861789),(1263,2310106995455191572),(1264,17556665624210),(1267,26336768350288),(1268,27017947271),(1269,64828052),(1271,55390868),(1274,24199113351),(1282,8597930253562004),(1283,3807312189445138980),(1289,28367743155),(1294,28360124552),(1295,28628559496),(1300,8882779738694709),(1301,66450103),(1310,4258024414550480910),(1311,2364612639252061125685),(1312,8915967357323404),(1314,8810758510844570),(1315,7436841672275993),(1316,1894048284620626441),(1317,6635150545537521744),(1318,8917891906114700),(1319,34154076876),(1322,62246604),(1323,62215821),(1324,4277026867214125733),(1325,41492101),(1326,27693751942),(1327,4620463727171962018),(1328,4620001234599870572),(1339,9024341597590152),(1342,1197068533533461661705877),(1345,15349994057397),(1362,8987161403160715),(1365,16383072113806),(1369,17350658451109),(1370,16240656586808),(1371,8316591373621310),(1395,17625670855349),(1399,49888921),(1400,16237696440345),(1404,65885834),(1415,34425137303),(1416,33468265108),(1434,130809),(1436,196477),(1437,67239670),(1439,93855),(1441,215893),(1442,4620003845939986512),(1443,213885),(1459,13491068016645),(1466,17139791923348),(1471,17625670871193),(1489,6626916879636530),(1496,4584540746040000536),(1500,27432886801),(1501,8315766739900466),(1531,4259152793877158021),(1539,6836922120737924),(1550,29175148198),(1554,34154061995),(1564,17695063010999),(1565,27400352272),(1568,8388201361776266),(1569,7330603511881781),(1573,2179928144054429436436),(1581,66450133),(1582,16860746704530),(1584,28501420683),(1585,9024343203475110),(1587,4402209556885172277),(1588,26267917808238),(1591,75405),(1595,15970890257049),(1603,25546276491),(1604,7755433906366629),(1605,6627054319071270),(1607,62740109),(1609,16383339469959),(1613,67239662),(1616,4620286973400348729),(1617,51199119),(1618,166665),(1619,8315765919869461),(1621,66707173),(1622,9023990740877365),(1632,21231852573),(1637,16796194531993),(1641,8811378329081483),(1642,8317831813843536),(1683,17626203261628),(1685,6836921314649226),(1686,8597241712372266),(1694,17418832677012),(1701,16245767616140),(1719,17280317884556),(1723,34157441153),(1724,17209580676266),(1727,8883537143519956),(1731,8812203233879211),(1746,8312865189272072),(1749,7254584036433935),(1751,27420303896),(1796,17549014684826),(1799,17350253193396),(1801,8811238468959898),(1810,16654588274325),(1811,31588436629),(1812,8811378329066123),(1813,8318176627595403),(1814,17004902058137),(1815,49888918),(1816,4566173758384342178),(1818,32132126375),(1819,27836912270),(1820,213845),(1821,13378874294458421),(1822,27017948296),(1823,3429362909902877845),(1824,17279518606498),(1825,2125489690048142591130),(1826,17075369240229),(1827,32138435755),(1828,44898948),(1829,20217631100425),(1830,17625667169945),(1832,32132898445),(1833,43326090),(1834,3897948924718953110),(1835,2309813013807095421572),(1836,31869474987),(1837,211839),(1838,63822540),(1839,29712019103),(1840,48053914),(1841,17143959761095),(1842,33460399252),(1843,10878103870492),(1844,13081981577898),(1846,16797136956100),(1847,33885115625),(1848,23380884744733),(1849,2256065244646371381),(1850,16796599294612),(1851,8774265772523161),(1852,34426185948),(1853,8777913827689634),(1854,81558),(1855,126623),(1856,48065177),(1858,20081804331529),(1859,1107159247668909791855770),(1860,24206461155401),(1861,66928278),(1862,81561),(1864,66976439),(1865,8989020060222626),(1866,16317309627028),(1867,13449243309403679),(1868,27017948308),(1869,33885641449),(1871,23381431069204),(1872,29712021682),(1873,28636426900),(1874,48053902),(1876,17205148857387),(1877,9024618898758332),(1879,17209454072986),(1880,17626478013678),(1881,37033097),(1882,17411577047706),(1883,34022471861),(1886,25543128217),(1887,15970888659592),(1889,27019522696),(1890,51734693),(1891,8670227180917398),(1894,8315765930383413),(1895,33468265096),(1898,4258022895184278041),(1900,3429362909902877842),(1901,66181863),(1902,6849983777411749980),(1903,603213589625130023880574106),(1904,33887214314),(1905,17143954774724),(1907,62740106),(1908,8883537141147848),(1909,17626477228734),(1910,26130613856316),(1912,25550742687),(1915,39131786),(1919,34426711230),(1920,2263985301751209994892),(1924,14682137956495445),(1925,27417975428),(1926,8988951879997118),(1927,15147331820165),(1928,18217921170950),(1929,14872049166469),(1930,64828040),(1931,28507736741),(1932,16383072373902),(1933,13378805574976060),(1936,2032968233056112547972),(1938,29039080072),(1939,31998188233),(1940,34290130110),(1941,37558916),(1942,28635902600),(1943,4619999168179771916),(1944,17350658477748),(1945,34273578137),(1946,34425115319),(1947,66974398),(1948,8530729728574626),(1949,30648912525),(1951,32930613901),(1952,34425137381),(1953,34426165877),(1954,61429389),(1955,33885083301),(1956,2310320026237037085),(1957,48065183),(1958,62232739),(1959,3500820990655270020),(1960,13449243307572271),(1963,52784793),(1964,2310249386641485844),(1965,1755833809870407672970),(1966,33327493240),(1968,21243959942),(1969,4511988654049408142),(1970,31856872068),(1971,3970464951765928076),(1972,4476743350254639),(1973,9024610562558596),(1974,31856872085),(1976,21243958409),(1977,31322360469),(1978,4512127327397308586),(1979,17411578356890),(1983,24441797145),(1985,17414663260825),(1987,81555),(1990,21380012681),(1991,6344057686079513),(1992,15969947823752),(1993,49888910),(1994,33603806367),(1995,27686410886),(1996,31856872077),(1997,29712021674),(1998,4403268670215762066),(2000,8883537143519924),(2002,8989220301000326),(2004,28642218613),(2005,14039199818264),(2006,14592727393421),(2007,6344057551862289),(2008,83597),(2009,11702210941977),(2010,67238559),(2011,66976446),(2012,8316593791113278),(2013,17416687291012),(2014,28642194053),(2015,2328765677407749621908),(2016,34022468292),(2017,17475993402465),(2018,4258727687518986293),(2020,62215823),(2022,17625670865049),(2023,17074301029576),(2024,16930540694665),(2026,8947292807904796),(2027,122591),(2030,20217230544393),(2031,195441),(2034,29043274376),(2035,8951007958293534),(2037,58536596),(2038,10310672439315460),(2039,9022546551832613),(2041,21246296110),(2042,26130613856309),(2043,9023447031171200),(2044,33885112483),(2045,63788682),(2047,8918855859934362),(2049,16317309628629),(2050,49903779),(2051,3681346702626024476),(2052,14592735267477),(2054,3898442266671648901),(2056,158105287861352200996618284643478),(2057,17625670849177),(2060,7226766753542160),(2061,66123801),(2062,8878847543228432),(2063,16383207119502),(2064,8742591207155380),(2065,3699591016882185),(2066,4620001234599870500),(2067,8318657665009804),(2068,6849983639568040508),(2069,3754291962945541254),(2070,17143954774676),(2074,6849983777409644604),(2075,4512343792573981),(2076,8883330581113012),(2077,4566454059486235285),(2078,30648912533),(2079,8530729332992165),(2080,17625667194584),(2082,34154043047),(2083,27405597197),(2084,17350247147173),(2085,22279223282185),(2086,11407241090701833),(2087,586208347920316431466054810),(2088,16318107056282),(2089,4638584091923045566),(2090,28367202948),(2091,603189996239213113677263494),(2092,67202741),(2095,8878986057007158),(2096,1007151529887776640004),(2097,33477206732),(2098,32931145365),(2099,8178677567555720),(2101,20080193718788),(2102,44898953),(2103,4584540746845306910),(2104,24200636444),(2105,4620002472355758140),(2109,4620002472362049596),(2113,15763785469064),(2116,26267911220783),(2117,2051558879628159169685),(2120,8318177032639689),(2122,66974391),(2123,49901219),(2124,34154062479),(2126,33460398227),(2127,6733157181192234),(2128,66939551),(2129,4512232880513575082),(2130,22186109061),(2131,17144227410101),(2133,1107159247668910194508939),(2134,16383340549262),(2135,34426712766),(2136,9294250176156166),(2138,6696727920795175),(2139,4620286970179121188),(2140,17625659050120),(2141,11439871954783236),(2142,20217633197577),(2144,37558921),(2145,17625667154580),(2146,16797136160921),(2148,54889101),(2149,33887215341),(2150,1885177189232777915416),(2151,66976445),(2152,16798874430130),(2153,29031207047),(2154,8918854247750298),(2155,12939161532441),(2156,1178105461404713112650906),(2157,10458391656984),(2159,18156055965705),(2162,4403685648710821900),(2163,62232765),(2164,17418833472196),(2165,1116585389422512785397892),(2166,2143249982409978442252),(2171,16246161098813),(2175,17471683706397),(2176,13150686574648),(2179,12519843839517),(2181,17058561539613),(2182,26199199079967),(2184,28501420685),(2186,4294053211568921660),(2187,14592735259277)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24662,get4 s24662 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24662 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37cd0d608b9055379c30643b4ddf3dc8216409402f00b994643f4cf71848cf5375dd1a18a4d9b272a02603f9c5a2e687fa1e88d99373c62a193919136ed13e085926908dc0fe47a823609c49bb26ea081348c0ee8694c7b3488f7615f8c79367cfe63e7857a3ef4d8787f91f9352c4a2073849d1d3dd123d5467f19f874d2d4cd8641349b72d4883226d4ceb33a8d4a32091a1160cd9e15f858246a4d9f4a591f9361cc8e4144d4b3238ce9193c64e47d4d4318a91910adc54e0ad4d272f38cae1504d231608c79347c7ce7f24d131939191341d1f6085910933dd26a321cc864994cef0c2905133ad19231c91951d3c74e4a34ce70bd874a43d47231c787221858e1d332df1e40f498f16482f106ec98e06e4cbf59f82f1324c1be06c96c1293d6a259e8786579416f3d18f523d28f723d7816e2934c7f7499dfd31ecfa21618f7d2e1e0364144b6300880b9268c2f640e43d72d883d62684b634638f6a2d1c2fa4414b4343a82fa3d3441f1cf875a3d742f3107935e4ee82f241349a7269a20e45349a70bb8ddd1d3c67e82f441f107874e4404907241919e320918d241cc9231e9195225c8964668c8e46348973248c86464484747c8c7a47e46d71579dd9187c6d652b86d914ac58e10384c22c5852a0dd849d092c82a09245cf159858e75a8e5a2da8b6221c80463bd45773208c92480455b324907509dc58e13242170c18d5609d8576156936a0bb822e2258f7a3e585ce3e781ee2b882160c08b3e3df8f16202824247a8da9156c57609d8d563f482ee08b8f7a3e585ce3e69ce215696863939dd915dc2ee355827608b8f7a07b966a3e788022258cca7a48f9a15a8ca25158f7e2d185be20085761879ea22918e622089c721d2876e7a18f851e9c56a315478b3238c8248146ef49e966a18445cf3e58c8a31f8f9a4da8f9d09dc90609d80b64da923d09dc2ee355890626986ee211822e2258f963e78f7e1658bce4da8f9a2b685ce71c8275173cb4238d8f822008e2a36f8b8622e89aa1cb80fe75f427708b8f962258f7e2d08f9a2b68e363e09d3e1e281da17393d27d280fe84182760e187e51bbc84608b87a61bb49a72418d560bb880208b88963e58b3e2699d023df8cbe39d8e7a30e8f76291857e208872e1cf874a1d48f8a3e18f8223288b27939c6e47a80f263b8c36655818a04987e226fa09d32fc22e32f8f99338c08201f84a1241d66a08b89060bb8ccb3208f9d241cd560bb966a200822e3e789063e68ca275ba0b222c8f7e3e1818636e9cb638f8f75241d66a08b8f9e269890632fcf7608ba06e3df49071638905325cc9247f4a3b20d8d9d283cd6213949a708b83023c5484708b830248b461b131861a32f482713b8d76127480f0cb832212747171e1904919fcc8e324929908bdd1a0c0822d184cc8e324927108bc22e1648c8e32486122119e6e4364613320871508bc30608b44c71dc948908bd67e0a68592184822e2f391ee79b884623488963cf8f1e39b8f3a3c8855a2058b422b782161368e363559ce61318f261dc9d167c99cfe1cb9b5e281882617887f684888aa19f86de78789a508bc80e0c1967e28390aa0a6822e2f0861223488963c78f3a3c888160858d567ff8f1a15f8a462089b5e1cfa031283c61208b856a62d8ca2325855228e422f33d83063258f422ec8e9e355967e1568f223d08f1a2d18bb2225857e38f81ae08b8e622838f265a38f2a7d48f05325c6122234c57154802117ad0e217a4c277ad9db106bc1ae8444c1b00581f5304d79e2df98092fed9426ce46531578021184e142194419f0678611292c9ba2924b0b1f78b092fdc56637542b715982b52eecc7227347af1eb9f052b5cb4a2b54b6b1599cd12d8c56654144a315984a1127c566127449b15984990d2c5660d244071598405218c5662184b5b232a0212d3c7de76f4b3300ea15515ccca215c4b1b2169e012c4c56686842872f582852c2c7c62e94af31599f7d1f9c5664e6412f1f9812d299d4b278b49d72cc9e61194c6527da89d5194c30220389d6309a1b61598ca242a8c6a2348896164829a2f085422809ffe19483062918f2215f88221cb873e1d49f566128f2e7938f25295c56607681e61288b163554a0b3238e65275c9d63e349df27294ed275de9631a89d60c08cf5275c3020c18f223d08f1a487a111008cc6a008462b0f78629268e21647c499f08e9ca924fd14e88391c924cda6209a9619241c242405489b22682ee0be8f71226d10e0c18f9d21dd98243982fa3d2485f08e9f1a77b8271203c80e0c0830a3dc480f41587170c18f411c3d76a0f2993d19cca122a7464b2c49e8118ad10a0be8f6d0cdc33635084f5166c37e631452b2c5882a37d446b4d7841f4de830a0c08f450fcc3020bd88ba1d490f10d7cace2b6835d0f7c2ee34843d70bb92250d7d99635542172d082150d5c14679743275a0826663f42cf44f919a136915106bd67281a41631dc880d040c89a47940ab5689b4a584405b10984f5) (ReplayFast.packedGroup 6 0xe889de026824307482411a0ce8e0bc43a34b4868e33a8e32050817e5e297ea56c826a42f423739c801a005815a16e856a873856600780f6695891a78a8aaa083817e59d868e33a814208583a1080ce7216e85b215a85660078a0a08081ce086822a20b82361a09c4a23d890e2b58ae51a0ce1a79292d20e39c9908dca0a1598202073821a056a1ce141956a16e856a81284620b0a0ca0759eae229876a05f9c29080ca0a16e856a159820265689f625d87621da8ac239c88ca275801e03f823603c943e3b48d9a1e78cae01289c62c98682743497728285ba080995a27d815a873968a2b7817e03a80fe28e420305685ba15aa1ce2aa8ade246817e08096761a38cea05083060e8c8a65fa420339c856a16e8a0a2aa8ade246817e05685b2873856600787d21fa9e2a348838e32b82025dd956a704842e1a38cea0509701080ce72159801e32ba0aa280851622088b61e682021e7804a25d8b9a0e88ae731f92d1246c91a1fe91e92b7ca0a1598ac30869f0e0bc4aab16e856a1da891a1fe9cfe47a82f1282c5ba15a81d2425824224693d673f82f119fd66a19f491b59d8eee4b442431da817e62141d316e85b215a81d2246967e0bc82724f582427e8491b39c8566007842262e88f62438ac211d8c7e4b4868e33a96fe0bf92d9074e1ce05685ba15a9f0e07482f24f591ea73296761da817e4b49689210d8ae0eb96dd117d86e62283be5b144472108446117994e0ec9a49210d8960ec98a210b989d10ed23e775868d10ad42e50c88810daca16475432f15990ca8529ec903ac0ea0cb873e1d090010cbc0ea3ff875a4ab404369f9b6e0ef979d00ec07e806401f10a85ba10a856a2108e7210a891a2458322010801e00e88fa0cb85b20da8a0a3bc8a2a10e8a126c59b6e10b99cd2a9db1612a9b6d282c8fa10a85b22458a2a0ca83222829f6255a4a0b7d8832a0c8832e5dd84aa55b443b3ba8c8e3bc442b802884216d8a0a7d8832a0c8832e5d1832a0c8842a10e99220ed96f1282c3220cb80226669b0610ba201268c5b604b48433a98ee208b8ebd069d27a0699269206ce720ca9e9d1d3c3c264c40bb15480b9171c5924e7417b0af8179138c4e22b78c4516ac2427999872134418b1718ca269385a904be0f604b99ce0ee993d04bc3aa0f19ad5049d8426148b7e61740c704b812603181891cdc4d213e84cd1bfc22e02e45777f7944d075c1d61bf9d22515890608b82ee15d47030ee9811167c59e5a983ce606459f0f183c25af45870b682f1075c59e075936a59f8629075ccbe1bf81d6746889a7ab94560f5887616182fa36b90f21d68a462a98dfa3839cb637198d22109d11161c5867b48f55161cf723d185863d246ff075859e3db8cee1678dd5075c22e07582f10f7c17e3b341d708583de22b8bc215a858e84b81d620b82421dc9e4a3748d220de8e7232b84d201285421fa99a50f7c59e08b83dd167cc8e040424b7d995e20eea1ad040d67e0bc9d020bc824a3558216040859e79b8bce3869e661c086720de837216e827207698c277b92c67738eae5a1a0e22818e4e71d46732b68ae644e41030928d562008bda085a0e22268ae61558102076962209c8b2a329838211d424b59f824914add8a644446b22aa005092c46a7ab82490d5cbda2b383f24ca8a32056835645c8ade44c424b20b82420928dca79943f380e8f69092cd920fc824a22483d6838889a20585562b78bb22cf8bf278d8dae39582fa371874d0fcdeae09288920c182ee3e08daa2fa42c36749c420f29809092d67e84a82c20bb83f214aa12a0b0a12a20a8892284824a2b386d63958e523718e060c09d12416907e4198a462a88672282873e26a906a36c906d0fce12a0b082ee84a82c220aa12a2d583060fc8ace2e889aa3dd8f9e2ee8a4639e43f30c188921b58e563719d1209091ea3e0424b163a12a20a8b562e8824a26a88aa7e18bba3948e060c0906a1d28aa90b0c52a22482c243a910e4398a121558a4681a8e523818aa21d68f450b0c2c2090852a20a8b561dc889228483f22b387361559fea2068e563719d1245a9d8e1bf473745091128868e750fcca1214a882a2d588922e889aa0fc8556206873634b9169206c89281a8e4272d8e2e21d43f3450911238b8a4639a8e0619c42c314a882a2248b422b389a243a910e40d90e67fa881a2918e563948dc638182c20fc8672339873e26a85e237b90f9268ca1239885562689fa92d0c52a20a8b562248ba226a8b4243a910e4398a121558a4681a8e7b7ef86712d0c52a2848e621559f86268c89281a8e4272d8e2e26846ff2d09fea390841e22682fa1bf8f5d39dd1422849db9269c5966d1a0e213689a539bc87615e89a5399c586448481322aa1890b0c81a204428f0a382c1398c2f640f417f5dc817d396cc823d94e473da82164074e3f05a91a5367c0b63678905156c55a41c41bb0bf81b9367c2ea211c5762114c7b31e8d9d38dcf5a08b900138acf5208b8fd937dd04208b90a5)) (q (ReplayFast.packedGroup 6 0x16c8566007887a21f81ca0b182a20b086da0bc881220b820e012a19639c856600793ea03c823e42b99250b0ce7207288aa00787a21e5809a7ce8d2201241ef078803a15986ce0a2808a79594ae07b428b22a96ea7d087b107bc03a1b386ae1b188aa16e9db607b89e28659cda1f387d21c7967629741ef159803a1b388aa07881ee7d087b2204828907bce7200e86c680f86ce22a877216c85ba05e85660078aae20a9dc63a5878e787824e07b8866560954e55693e215282be1bca0ca477810247641ef22a8e1505ec1e215981ee81c8c6a05e8aae1768cea20a82c10b1df2670982c671742c339c85b2159801e1a382fe0b0899e4b642c31a382ea0c18d8609dcc7247d41ef31a817a2ab85da0648c6a05e8b9a2ab85da0b081ee09d83863be427731a817a2ab8a2a27b89e617682760b0435775787de2e7427739c90ca587856600783561f4860e140829e11441ef39c8c6a05e820276d81e200e8566007850a07ba1b2712827608841ef39c803a05ea05a1668c6a0808aae28a89ea27989e217682c2078856600784fa1428cea35581ee0dd85ee1b48b4e7578b9d0ddcb9a7b2837600698c610845ef17b83e261f98ce11898f917bd6da0eb988d166ce7231a817a0808b9a2ab8a2a27b89e617682c276d81e200e85660078cea17ba1b235581ee18384fa1669c4a10898a262b801a1189eca61b460f16c854917bce7258785660078502142829e69690ca0d587d2114c4520268cae34882190d5d3325bf8221080c7ca1fa8b9d05ec5ee08086ee4b488ce15981e27d0817a31a803a59d99363868bce16588961f487fa1f789e228a89621149c4a14286863318d5608581ee0d5884117bc17a1bb92d223385660789f4231a803a59d993614187de3be853222a8681080c6ee4b4817a17b870631a8202136860d1c1c6ee4b485660789f4205e8c6a59d99363868bce16588961f487fa2788a2a25884527128686355821607b83566244453159854a3be885a0a79cda08a845208846ef4b48c6a2598a2a278993517bd2d215981e27d0817a31a997617b85b21bb9972216887e2788c5e28a87d21fea0067178d5646e88960bb83551bbd2d215981e27d08c6a17b85b265c9d3685b860e3a3856659d8e1a7049eba71293d5183c2e20f545ef16e85ee65e992227b9cde2a0996917bca3e76d85ba16c997a65883e239c856600781922429231176ce7276d8a2a24589e22f1430b16d85b20c2455b64e83c25d9430b0c2836b0da83aa340436b66683b65c5415f057999a5c583ce673415f42483c6057430b16d85b25da993e0f0a13d057c3c2601408366b83c25fa406b284836900ec55a15a88a600e830a285987500ec03a16c855a15a851222990be75e806900ec55a15a88a600e90be746806b284862900ec56a15688a6075823602085ba159803a0e18b9a0e0806a873825a0c084d622592a60578041172c26209a9591020ce7200e93b21238016159801e0069a56020855a01a856a22990be075823613585ca16e92a5172ce7200e93b21238016159801e0069a56156856a42f88a625b8c6a17685ee33a455b39c803a8738566007860e31a855a25b93b212380160068082695856a17285db39c801e165a15e2c98c7d172d5e24b6455b176806a873855a13e844d156c56a176860e31a806a159803a762a1ce11383820e1850e14282725788b9a4b68b522338e1a77f99363a394261f4855a1a18d5608585ca4ad90d1176ce721838c6a00e85660078ab271388f652f856a4b485963868bce77f993671287d2176854a0e09dce78a8eb11a0d8c277345db025885a0a7852a08a444f17686826b9844e6da4683176846610c9b11183c06a00ea1ce16e860d19fcfd63d4460f6db856a183990a11984327109b16100850a5599cc258882f1183c56a159854e4ec8ab27b99c4223d9c3a2e684362df9b167128e1a075889e46345ef08b82e61e245db64198be10d98d50d5d2ca461406b0d5806905ec56633d406b056856615a925e00ea1ce01a40e725f817901ac56a1599d8a16e83820e19b6e7069c3a601969e01a892e06d826a18c80e63348cd635f8d6217684f61e08b722df8b2a71043a344b822e46d403b05685ba00e856615a925e87383a20d594c10e8c5ba16c803a159856a497a1ce0d59c0660183a214181d62a9912e05292490e8c566495814a44d435715a85660b086ee49a966a32142c315981a5090dd462ca42372858a124a2420315a8e1a19f41d31e788b500ec5ba15aa1ce159815a080824208d83a200e87620b081d242542c316e809a85c8e7202688ca16e85b215a8566007854e17b86820bc82227c9829a59f9cfa1bf87721c19f2226f89c672088821e7995a0b085060d582ce55a45ef746820e0f58d562ca8ae20b0403b0e8968a27780ea18385ee2ca8476088883600e43a31da817e5a24243080807e03e824108dc5ba159856a08082361a092d229280120e8876a79a89ca4d043a315aa1ce16e815a08082361a092d2) (ReplayFast.packedGroup 6 0x1c74a4b1a0854528ed4da10c93fd205d2de4b888811bdd5625578881138c98613841872058b7a2df86f6061491b24681590a1c5120a1442f28e846210b94e128ed44610d9411275c076275444b543844a5064a0b62ea0ca84e49f71a09c11275d6ee10d9711271c63218996411c2c8ca1c249a71af8e39227c75a1d48f8102ec89e26985b216e897615a82f24f59dfe7e692d2284862a02e919126fc1c281149a7227815a25d85660a685b216e9cfa73f856a0b68e8e1f59e562e9808e7898b2a4b48475227c9a60e38272159854e16e8a1215a8b8680d8e8e08b92da22749a70e387a1268da6e6d883be5e34977159888e15989763f291367469f5d25dc5662688976746888d268c2ba0bb8566838499f76286e525dc56646f8fc243a42870a19b0d20fc96632c460b3838dc637e8d964d3918a45e91622909d1220f86091ffc7fe45f873a45947ff1d4873e45747071c187fd252c02254f491f0eb9631163c58e2da491b77b840663088aa714491721c886621f811a3859d6609c490b0e281521a0811e150452b1c18ba1125c49614a49034028c6e37748fb103849d233d66658c83b657048c339181422d1918d229d7da60087865b548437f98216733482b0bc85c72f085c5206dbfe6a983ba6df47b3022807a1e8c2720bc41bb06e80b517ac5ea5d844e327e84e109dc27647e45a74b3926a47d85a64a4461b39c8619060ce72060479739ca0ad1e4ce72827478f39c8b311e0ce722d3476339ca1b11c3ce722d6457339c85711c1ce7273d46f339c9a551bbce7273b468739c980d095ce72095468339c8cad093ce72093460f39c9e7117bce722ef425339c8251176ce722c0420739c8205166ce72720457739c9c85140ce7271844e339c891d012ce7201244cb16e8453530a04a0ec870d0dac36a6a6976a0f0993d0fccb3e2ec855613843a333883823b68af10ddd65a09a9b2d0d5c2b61578b610cbc47e14d430b23e9ff105bcc6a05b42d70b599ba0ea9ac50b5c3c60ee99310a2c55e4aa40830208d8108ece72349408302083c60f39701088cc1e019420f15a806501ac1fa11b84261109c4a01a8c52078406b11b806a02280161098442712890e31a820e0e98309083c46e109806a004808a1f5809a1109c4a01f81fa078a1d23058222355823a2f494fa3268ca231a89020768c1a150887a1b6872e0db83d60e493be26a80ba080d1964408c4244841fb11b806a10984420228eae71280167fd40bb10980b901ac42611b8442073806a08641ef0f183ce5bc406b11b84261109c4a07381fa01a87d608aa1d22048a2501ace7207e820e109801e11b84427128bd207b81ce08f804a08088aa1f5a1d22148f0e08e87fa1fd88a601a8c6a5bf816f59d92d101ace72109801e11b8442073804a7128bd201a811e268854101ac46e10984427128f0e0738eae146881a01a82ee0be828a30d872a05b428b3ab806a0be82ee1469e6e0f58e6e0fc89a5083ce72109801e11b8442073823e630804907ece72109801e11b8442073823e0129c4a2f481ee07e8cb6080ce721fb87e22209cae04d8ead07ec46e10984427128bd207b87ee1f88a5211b84261109cba71241ef39c801e1478cae08f8b1d058c16254541af06b9416542844a53141af06b940e51041af10b8462537417b545944e10b94e5058d44e1189589040c83a2e8407701d979a112976d01dc42e1189779019c17a76d81e215985ba16c816281c80667628966432838281f832e1e389e231885661538d561cc8a4e3a482f209a86fe22840670788566058a07216c85ba05e854e019995a11d81da71281d63868d56088889e46584ca46488c246340670788566058a07216e817a00e868a01986d21b186ce04099d27089c2e01d9c3e25381ad01dc94a01d8626296a0d506bc1e2159816281c817a16e9b72561958a16c9c0e28a84ba278850a7119b1a2a184aa70f837e13083a2493410300e86ae1b4856605881e281c85b216e817a08381022ab961e1e381ae44d82c60a78cca7d69cc906bc2022ab835612e40671598162078a07205e806627b9cde16e8b9a14485b27e482da15981ae703980a61a82be0688f7906bc5b216e81030838566355867236e40671598162078a07216c85ba05e854e281806607b820e3558dba44d888a04086720e88aae176914206b911107bd9d20eb9809019c17a16e81e2159816281c85b25da993e6b6806607b820e07e825a088420f159854e085889e498a15e49941fb15985b240f95de83841ef05e81e2159816281c85ba6b6976a69f803a1a298b20a9826207b93d65bf81fa6ae86b66b081be3f441fb07e8ae907bc56640f416316e817a078803a159877222a81ee0589d2a0a28a2a1e39d8a27b8576294820e353850a42583761fe8ba63b282d50ddc50a73285ba42582d7159888d083c56676285ba20b879211d888d058c1ee00e88aa16c85ba05e90ca08381621f5882e0b0c2d60bc4163801816228a89ee15d420f39c81ee00e88aa))) (q (q (ReplayFast.packedGroup 6 0x2bb89d2078826a1a287ae5c983e2001972a1ad8a865cb400718ca0960178d7a3638d3e337839e00180e11ebc26a1a283da72581f234c8d363588cda86f874a1ad97be12c84e613c8426115845a2dc9eda7d096dd1d2d7d65f09d8a12c842613947430f481f1186ccee107874245f40c718680c519fc60275f821d130db8a2b79b1d122c1d608d40e716d81020e080e628c85ba0ddc53617182f22978271039c3720e0838604085b616e848a09293b202580e60dd83ba0f38932130815a5d244c309a962e589959e57f845a2df9e1612c84ea5718d5a1f08d0d0ddc37669783be056977d0ddc26a58583be05695a5039c57a0dd80e6130826a5a6457b6d0826a59b44c3039826a130962a0f49609039da0269c96466d883b65e49e160399845130c26a11696925828b7e12c897e244448b0e0810216d85ba122827219f84c215e81021d2467f15e810219f874b10085ba16d853519fc382122827204085b616e815a4119f3629b8bf642f9e2e2298d5515ec48a0e0827232f40e706a80e5130df3629b815a4118b9e42f97922d3845a600448b0dc838216d809612284c260e847e0739e4a086448b04085b616e853611f8b1d08dc87639b889a31e857e379415721e8541040c5b6040967e0dc983a0e09e4a0bc41030e0848a0558b8a0dc85b616e885a040818615e977e56997225e8826a12c8a1608d90a115eca1616d85ba19f814206d911a45290f615e964d19fcf5a3e182ee400418759697b26859b826cb81b612c867d040c74a4ae85ba16d885a0e0838612281562e2837206183ce04097265aa959a0af81aa2858f85040c5b60dc848a2e281560e1838216e885a1d292ba06183ce0e0838616d82f2285827278a82364ec81020f587ae12ca1da5f447af5e095a25ac83ea0af81aa3dd418706881865e49b4261182ae2fa8ce5061c18656e97ca5af84b20fa81aa3e841870bc82ae2fa827278a93b204081860f541a35cd82ae068474b16e85b621683820e1848a0558b8a0dc87ae0bc827278a93b204083d62908c4e1d28cad313d7f22df98011d2c2ae061814606d911a5a583ee59b41873d98f523d684b21d281867004a436d896465e49a026d09b6626b81b60fb94911ebc5ba16d837212281560e1885a0f38a161eb8a4231382f1216c322091990e0a6885a1874c4f0f3823612c97c629d97cd290d78e29d97951ebd73229d973908dc2364a1914a1eb8215122c382042848a22a899e7968a41267ca022bc899d290c32216d833a0bc861f717990e1a1448b16e85b60c8848a18782f20919c5e643829a59f8686216c33a309461f0e0838609c860678a93b2794810232988b22f08c3281d85872188045122c5b60e09dce27e9fae643848a22c8bc26c386060bc448b16d810a7738132643801616183827a3861e29a99561d783461809ade12287a1187c38216d85ba313853e0bc827211f98c1161c5ba16d810a0e08386187885a22c88aa7a386de25c809e1809d7e29092ba1614a432158a4219a87f23198ca634ba0927504a431f48832829461f280861e1b89d8a27b9e8e07d88622ff81326c39ffe75787da29947271cb80ea1c9817d1cfc7421cf8a424094b3f2cf85521558d4133bc41e3d942fb0ba82fa4594c7f3fe855e3d54b3f2cfa0e23f282ee31f41a3689982a0688ce70af8f45332ca1218a8d123414cb780d8b8608b90d132bda3a2df9a3d2a9c7e21f6877e2a94c8f1f387d60334c876c99b5a0f199652d0cb42482470351e8ec20f18701316cc5a32183ba0f1992d321dabe0ea99ad31fcf461578f9931cd5ea0ee95f51c0c70251e4a7f06c82be3e449eb05681521b4811a7148bfe12e48c7231975e0f39ac5231c3ba0ed97f107bc1ee231474f29f874e0ed89e931bd9225d283c26974c536b49bce0ea99c5311d7fe6f383c26714c4367298020f09bd1306d52a4e583c250d4c1348a91e205c91b12fed6ae5a983aa5ad49eb0ea9705262ca3227a898a2578a2d2fcca0214942d70b593612fac1a206d95d12ddcb765fd978e2de97f92ddcc122dda1c907bc1ee5e483c265b4bc75d283aa5bc4bbf2fe99426ca8b766cd4b9f28c815a41190be5ec4b6b25d8b5a2da965a6cb998e6859bd2014826a06d80ae7f69d092dac3c20ab95f606d8f4d2d6c97656e970a5e49736600826a7428d1a35884e613d84b22de97ca16d815d2d4ddb67e74b4f426855e40f474f1d3975d2d1c59e4494b432d083ba0ea999d2d0d92a0f19aa92cfe0e20c19f5d2ccdc922cac07a02282712c7e07a23d9c492c0cb7e0f54af307d80167b24aeb44d835649a4ae776283820e183720444adf2df9b7d14ac80e14a418b0629f81160c4a616044cb1328ead138c32a138480f203801d2b5d47e25d47831fa87812b0c8566bc491324483512aacaaa42e4ab357283ba5714aab3a890812a9c0ce0124a5f11f9ed9296dc527294a4f6809b6207c9b5124ad6460ee96110ece1ee000952a0ec941d1bdc86e21a86f624a952508fc7f608f8472) (ReplayFast.packedGroup 6 0x19a1604085b6039868a00286ba2a49a0d036c26a1a280ae04180da762842600f9f726e086ba2a49b79036db9a6dd83be12c83d200f8ec6044842634c9e7e3589ba22df84f1016c5ba16d8102039868a001800a0dc805a69799da6a0826a02b803e3b1842634a9d8a35fa0966a1405b001810216e85b6039868a00283720169a7267583ce5d280da2a49a69036da621ae9a66102a16a0fa9a76728982d016c00604085ba16d80e61a2800a09a80da02b805a7dc9aaa2a49aa21ae9a9e041c632825805e85d40db001810209a85ba16d80e61a2800a0dc99ea0f3971a03699de1ae8a9267840db81181c206a99e26088a7672899ed016c97e02b84b27ee803e34a8426115845a35f9d8a82598aa4ec9ab5002c3720e08386206800a0169a8e6799a6e231808e03680560fa9e5660d40db109845a79f9ac9016c05a6ef9b2a68483be09a84b202b83d25eb834e015808e34a8d321098d7e3589d8a0d19e7e13c9b962489bc60178ae2177405b0ee88c66d89a3a0f48056109845a79f9c35002d69259583ba58940070e0838604085ba25980060029656589933a4cd83b604195b5002c00a001838604085b616e80ae01681b6014814e0ed9b2a6df826a12c83d278880d9053c05206d80ae6a39aa669b82ae09a84b20368cce33587c21888d62343830e13998360ae842652d9ec9016c0062598386040805a000975e5298105016c00a001838616d85ba0169eda7cc96d25e397ae5f18456018c3d2015405b00189660e185b6218833a01697c655189e9016c33a2188426002800625983860f480565e394fe27a405702b826a12c84e6239834d002c00625983720e1810216e9a12679946a51b83b60419731001c9660dc838204085ba001800a4bc960257f92f60ed8106566400b0158006259838204085b616e805a000961a4bf800a041959d002c4b258582ae053842600293b211f962e5838b7e12d8e25002c4b27d995d600f84e6018800a33c414f5859eda09c9f66575845640f405b25f8056001838216d85ba01683b659384b20f4835234c8d6201c84267b6827286b95da0a9903901cc4e613aa1ae2df93b2598405b0158006039838216d805a25f9d8a1b3842656a84b20f4835234c8d6213984ea1728b7e053405b015800625980e60e0833216d805a01c819a189932256b931e041407325f86c656a84b20f4835234c8d6235b858a0ae82be56394b67b2842626b84e9016c97e0158006039868a0e085b601686c656a84b20f4835234a8d3a35f8d7256b892e17589b201c8b7e564814f4ec95bd016c05600189660dc83820e1810216d85ba198805a56a93164c68105016c4b20f4920e60e967e7cd9e4a1258841015c006259838204085ba4c2963e58493060ed81065684007039868a04085b616e8006016805606d814e69782ae0679a6618ca09665280dd067c0ae1ad9d8a69a842618da1625248cd285a8d6a69d883e2f68561053c68a0ed9b1e0f481f25249b2218d86b66c94057016800603983820e1810216d85ba0158006259810200094865d2810702389e9015c68a04197820f481f25e186b6762978a07080560cb96c9041c68a1b186ce7cc8662218814e04181c26d387426cf414f18d89c66d3410702389663e983d253c89e9016c006259837204085ba64599fe675945e516833a0ed89ea5c74007039868a0dc810216e826a0dd800606d8052811805a0419a0a67686b6762810e683842686f8cd23358caa358814e13d82a62df989a4ec9a1d041c68a09a81b681180520ab83b667786b676286aa678842686f86363348cd60678caa1888d62608814e0c384f604182ba2df988223799f1016c0e61a2826a0dd800606da046014838604085b616e897e02b80da3338cd61f08d623b1835a72584ae0e79d8a0168b722df83e20ed83da13088de6e143e36ac9a5230395650e7db760ed9a9d0ddc26a039868a16d86c61b39f32109837602b803e0f884f62dc8b7e0e743e33578d6635f8cda825a1be6f9403f12c803e3b1439f03986ce1b1868a16d839e2379bee26f9bf90e7c0e61b185b60e79bfa2a19c090e7df32218808e25986150dddf32218842603986ce02386c609a89661a283720dd83e213d8b722df839e185c96a27a43e33578d6635f8cda825a1be68a439f6918a8668d437703986c61ab808e278883e3268a6a2988616795871d001c26a039868a0dc810216d85ba00189e220f88de3268a6225e83765c8973e1168b7e13d8d5e3598d7e336a09686f972a1ad972d0ddc26a0dd97a25f497521168b7e13d8d5a35987c23368d0a86f96ba84c97c10ddc0ae12c8ec634a8d3235f8d6282584e613c84262df9d8a5f8400709a80e61a2837204085b600197525d9971a0fb9c9607c8d3234d97563588cda1ada1be1d2400709a80e61a2837216d85ba0e780065c897a202b83da3b184b22b98d321098a0d001c0e60dc838204085b616e8376001439f5ce97ce02b8ec612c83d234c81f235897de13984267624007)) (q (ReplayFast.packedGroup 6 0x408863a3fc40eb4649d3e46340e7355800a2818c6a4d38dc23818aa101bc00a07d813216d990e00d801616e803e7e489ee280832a0018c6a3288c9a2ff8c0e757806e8749ffe1319cea1ad87ee2189fae4d5821a05d87460a081d60e380e64e48a864e240e70508c7a50a83c2546406f2888a0635591c21cb87662328e4a368878e1f8806e28f83622a88e0e371934e01588c20398c7a160814245340e731284c1015d3a24e38b024db403f002800616d85ba28c8c1600f807e01c805500fc00a28c8c9a30585b616e803e1718055028cbc65df403f01c803d01fc76a0f740570028a322ff8c16326800616d85ba015876a05f8ece28081f60bc81327bb9d5e10a807e01187ee1fa88627f58dca13494f901fd3860f09521015dcba7a6803e15082f20a8829e03c9eae1bc804a0829ee900fd4aa28089ee7e49cb23878e12258a15a19880fe0bc400b00f800a16e80063ab8a020ca81ee16d80e6643967e18785ae7179f260a695de57c80121f894ba015876a4dc84c60288a12311810203a807e0618df637c88a215f821642141870989daa62283c25b540eb16e800600f85b60398eae5779c5e1f88a0200280561da93727c9832a187801252e829a64395f213180a22848c4635585ae329967e0918c261098c0a1cb8c6a0e48b8e5258b5a37f8e0e5a38dc64d380ea104919503ac1422ee8ddd028e0362e1821643440573ab9f260ca861e00494ba59f82460a6990e309842630295de77885ae07b875e03e839219189ca028820683280ea2858e3606180565c383c65ed405706683c65b996fa0159595066d5a65c897a2015c3ee01541870f283ce06d95ed03ac1ee31181862d689020ab8a4633f40e700f800a16e80063ab8a020ca907a0bc80e603a88b22f08c321b9819a1d997ee03c80fe1818682220419b2f0832a1d78d7609c93de03b80f61a0a1a903ac5ba0018eae280800a00f82f2039832a16d8dce2848c4630680ea1d981020669e52329811220e88aa7de8b0e34886821c384721fd9e31066c7d21fc8d22053c4721ca41130bc85b6329841a08d858224f410366797ca0f09b8103ac5ba0018eae16d875e03f9e2a03a88561ac8c663b489ca32940eb28086e679485e205d82161d140e71daa15a03c847101cca0264395f20b1405b2aa8ea23e6403f00185ba3ab9dce04c85b664380160028a0241e82f20168072039995600f88b22f09ffe875403f00185ba3ab80e62bd84be822839227e8a62264995600285b6773990e0bc805a01c876609680164ae8a3e1cb81ee31a8ca62dc883a14a8ace3738a124c48c1a37f870a5a3826e1b58bee7faa0e216781a213d85fe02c8d5e180803e34596ce835999d039c00a00185ba3ab85b6773990e0bc805a01c876604c803600592ba28f872e07b8c6a7db8c9e2f383d61318d563328aa237f8e0e5a38dc64d380da12f838e0df9dd23b28c423c38b5a08a835e2fa9021036cb7e26b91661b592a901cc75e03f9c8e71a8dd9016ceae773990e0bc89fa0ca876a03f9c7a7ab82721819e2a23683922bd860e7db954a07481fa1ed925e2da400b16e80063ab800a773813216d984a2f3853e3279f6e643803600592ba0208a0207b82f20f5805a08f871e47a87ce1f68d1e05f827a552838e22a822a12184be3328b7e310405b7239c6a03a88ee26183921b786e222a80fe180400b00185ba0208eae28085b6018800a1c986e26a5949a22a82da332400b16e80063ab8a0216d8062020800a12f838e0168c45018ca020ca812a620861e71780121fd871a52e405b1c9a03e1b889da6a5861a22a82da08582f205d9e2a319400b2a48a86311400716e81020e08006016800a24a963d002c5ba16d8102039868a001800a0e08372016806225f8072585962a58683ce12c959e03681120d48d3235884e613a824a2df93b258b411316e81020e085b603980060168372018807258a961a58583ce567808e0fa9e562ac40db109845a79f962d01cc68a00283820dc806225f80da596964e0ef84b20f495a60d4808e34c8d6201c842679d9e7e23d96621198436576963629d81ce108965e0959955036c06225f83ba0ed966e56e84b20f4808e0d48d3235b858a0af9e56574406358296020ee95fd016c5ba16d8102039868a001800a0dc83820e1805a03683ba0ed81120189a265cd826a023814e68ba04606a9e5660a414f09a9d8a1ae842668ca1be3358d6213d84e62df84aa68f848267e40630ed83ba1a280ae053819a0f4806207c842611697da79f9c15066c57a0419be9053c0ae7628426018857a053a1be7dc86ba6fc414f25f8cce33587c2358835a13d84a612b8b7e6c2840270041130ed83ba1a29a026d097920f49c962938d3676286ba3369b5a86f832e09240db01685ba16d8102039868a001800a0dc80da6cb9b1e67f83be0f4977e1029b221ae8a926c940db00185ba040805a16d80e61a2800a0dc83820e1826a0369a160ef97220238112682a04606a9e56609411316e8372) (ReplayFast.packedGroup 6 0x265847900ac5ba16d803e002401300285b616e801200a803d01acf020f5403f0e29f6216b87b208e402b72485ae1ec401300292fa16d802a16e85b600280127d88b2a009cbc22424013004800a00185b616e8a6a329803e2ca883a3489f2e7d89c921bb806a284802500fd2fa00adf260bc40272d0870231482be0fd9fcd004c00a00185b616e8c6a28194ae28c830a76d86c61b38ca64be9f2629a802600a8176004803e01b8f926d58fb101bce3e46a8172476406b1c4805a015d85a00fd81e0ea983d00ac61a07580d2373402700981d60858b0e771859a2c5a145009c176004855e19340136169bb229f9b85002c00a00185b616e802a00981d600f9db601a80560bc801203e836e0e489ca16b8ca501addb6078830a03c80fe01a403f00981d600a803e00285b616e8c6a3288c9a303880e4ca8d5608588022228086746806e30d9e4e18687460f5889a08d9156208408722c80c5009c02a00f800a00185b616e802632688b2303880e02180c70bc8072171408722c80fe71e9eae1819d861fb804624f858201b8c3679381766ab97ce0eb99a101bc83603f8a1e140860e75f86b6833402700a800a00185b60c281e276d802603c80fe7ab806b78a836e0e49d36272860e7868ca5009c00a76d81e20c2802a00f800616d85ba0bc8026015801203e85e601a836e0e4829a828860d01add4a72f9cc2063887a7b3405700285ba16d800600f802a00982f20c2868673e40270bc88d276d830a00980160a5932e09487d61f887f60db805627989a6294865e0e38659015c7fa1f59cde28a9dc20e4846a01a8ba20e8888d00ac06e00a800616e80560028a0616d8c6a0218dce0bc80c632980ca034893e1608a3615791024659d2e10493cd034c87622682362ec8a464f38c3d032c5b616a837a76740c7021800616e805601b800a00a85b63278b520f5874e26b80c607591663fc82ea47340c70f582f237381e20c28bce1509eea0a8829e1bc81da0848d5603492e60be91cd021c5ba16b85b616e8006015802a3b3800a01b830a76d803e1af86a2329808677089e60b1408773f9c5e0b187d6418859901bc5ba01580c631a85ba16d800600f805600a800a3b38ca23268bfe303882a2038766355808601b83d6032849e281854216384161a0850234880ee0d983925258c8e26a898637e8e0e0598196371934e24f858228d82020ab8d860a397ce29191a9032c00a303880e2ff85b616e85420a8829e08a86f1021cc9a16e8006015802a3b3876600f800a03d8d1e02194b678c8d460328391021c5ba171406f0918182093402b00185ba015803e00285b61cb806e2ff8c0e039802a0bc88b21cb81561b69e42021809a09c402b22c91c2203824600a9d7a1bc887a1b6809a790402b00a84a2502402b00a8eda026948221e867606382d9039c5ba031c5c616e85b600f800a303880e2ff82f27de882e3488682150406f002830a1cb800616e805600f80da01b88aa039a22a2a1874e0e38b522e49cde1a48c9e2e39cda279873e17d80c640387523fb40c722aa03e0318b35039ddb627885fa19d8be101bc00616e8056036800a01b88de4068b8e1d38a8688a406f01585ba16d80060368a36002830a1cb806e1d3838e2d4869232780d237781121d486ee3d98fb23cd8b6215f88fa7bf40db039875a1d5828a459406f00185ba015872e16d8a3601b869206f875a1d5837a5d397220f4921901bc05616e85b60018a3601b800a0c28c6a03486361ce89ae1d486964038e464088f6632783560448d4a338818101bc00616e80562a189aa0029db600f85b603a80e628d80da327806e391896226b812632c92223e940eb06c81be2fe40e731f8752408855e3d940db00185ba16d8a367c9811101bc06e35540d33fc82163d5406f2a1872e7cd86da21e86760b685fa03440570398a02002803e01586be7e48c6a16e85b600181f600d990e21588863059d4222a89ee770806e32780da1c787f61f3a03e28f8d5628182f20f58dce09e881e2b681da324876e36996863818e4e2a786d626b8f55039ca02002803e01586be7e48c6a16e85b600181f600d990e21588863059d4222a89ee770806e32780da1c787f61f3a03e28f8d5628182f20f58dce2a8827a2078ada7848dfd036cd5676d85fa3198b3a4f084a207680da085880210788ba36f862a47183d5036c3d63739d3e2b69eb25a1880a39380d9034c61a0f58dce2b6855e6f6406f00280563059db600f88aa1af85b607d990e7e48a022818c6a387872201b8176034861a16d85ba0448dce1579b85034c5b60449bf501bc21618687461828aa1015c00a7e489ee280803e01b9cde7708be21d988ca015886e2f385323299e321f39cc5015c00a27b8a0201b8be21d9872e28a9dc27379db607881f604c85b6643803600985ba00f9f92281800631a853e7578e4a1319ec61f887de28f8e1e41880560398aa237f8e0271c80d22d98dca0bc40d3355836e108839212880d207680ea0508e46)))) (q (q (q (ReplayFast.packedGroup 6 0x108837213440ff1e193a1033c04a1dc800613b877a1df87de1f880ce255896e82484822cb842203f83721cd40ff21b884e3288c2d033c7721df80b3025847e08a404b0339502536804a25d8a3a10d93b255d404b03394da540877200184ee554886a213804a1b987de1f8952a03f80020dc84ce51c84ae02c8112803914502cc37251c811654084ae0c7877200184ee55485c24ec81262508ab63898d521be8d3219b80b22748cfa4f641171de898225f9572557895a13840b351c80b20d640ff21c886e75440cf0dc87721df87e21f1814a0258382033856608940cf0e0814a1f787e2133886a213877200184ee01286e621c886e033811605093b212b8c3203f83ce547953a4c3869a10d927e4a2924a18c8b121bd40ff1dc800613b938203f928a1749281052c38221a884e1dc800613b804a1b9943a1f787e2133877200184ee05289760e1815653d936e4c193ee53f869a18c81ea42c415705584d605b81664d9416f10c84ae4f941671dc800613b94d24c094d61a6863242c41571dc800613b815605981ea10ca19a53441671dc800613b93f64fe92ea1a6863249f41571dc800613b93824d481ea866414b50e87de1f884ce21c886e21a884e033811605084ae052948e0f393520998815052c77200184ee41090a2866814a4e041434db83ce53a411753383ce4d940cf51883ce4d6404b0c8887221b808e012838203380ba15183720479e562a940cf012838250e83861dc800613b87de1f8955254093fe536955e4cf86320998372133811651c404b023832221c886e1df87da1f884061518372047804a0e09e56033411712b909d03cc11654a83be4dd40e71599d89001c0f276285660398bda1dc89721de87da1f787c629983820e180061248eee00c816e2c881262f99579049d3a20f39575039c0e61598125039c3861f687c6039838219a40e7039877203c89721de87de1f181422c880062e941431dc80f278b86b621b8006755412776280f1039c12603980f21039d89039c386049942611f80f21dc87da1f787e21f18ba274c814203994fe299800a5408a8e544414303c877221b87da21387c62998c31039c7720398d5605082164b341431dc821605081e643441435008b7e4fe412703c886e1dc87da1f787e221387c60499d8a34b8a662c4837230c95025368946133814251c412704994ea03c9d8a0f38b120e084924db412721b884e2818c3203c87de1f89d8a34b8b120e0837212484ce04983ce0018949049d3a24d9938e0499359050c4ae4a6412712b8b7e4a641170ee83b64e541134e5952a0ac93fd03fd3762f993a103ec0fe18b895603e83ce4e840ff1dc8d5503ec62e25583ce4d487864e040f30e187da1f18382199409f181877a1df8342023809e025833a03c80fa500934654293a209782a640f8432537904e075842103ec77235580fa1dd878609884664e082a640f40fb1f787c64d493ee4ba81b609a800a0e194062e588e23ce40f31dc877a1f787c61ef8b2e32880ef0e18ba503ac312019894a1f1884e21c886e21a87e203a80ee373855e0a08b2a8609c9200083aa01f842a4eb88d606c8f6503bc7e27c6860503adcfa0bc402f00b83e5028c0a20ed8c6d039d19a45484de41440d3823916e0518f6501dc9d601d96f101fd44a5138881018cbbe2dd83c285b80626748b8266f40632df8b7a670403f28c803a002898a034807e27b8a2e258895e4da8b8a7e481f65279cf20058036555a15a1c988ae08a803e01885be11b859283840d3002807e27b8a2e2578b8a00e85be146849d021cf8e0bc407301ca22901fc07e02194aa7a6803a28c815a002836a259838217b838647482f278a82723b49f9a4ec817e1da8eba0f540c778a82f101fc08628c8c6a01f896636280c675887d21fe8382032c2820bc40c701f8c6a02183820e182f278a9f9a367407f00e80220218a3205680ca362807201f80c62a2874e3b3865631a82f278a876a8098d9d01fcc6a75882f21fe803a47a807d032c15a00e8a32253874e4da80c7056803a0088a825278071021c03a1718a3101cc55a0ed83aa5c3406308582aa05d990100fd8e26ed9bb21c59b9100ac95e7d08aba3318a25009c5221478cc5004c48a0ad91023999195002c00a16d815a004991e7248b2a0bc80727c986c20184013002815a00f86d20e280267b0802a004867663788ca16d85ba171853673e967e73f829a3298ac61f587e285384b900fc02a00280260e29ec2045885e77ba18200185b616e8b420928df259f8df615f8f1a40e8306421402716e85b6001800a004815a00a803e7c99f3671b867602180c68649e3200a995630d85ba00183b216d8b42002815a7d8801223282f22ca89161e4802627c89862668ca604487060e4826e3a540c7002815a16e85b6001801219d9c6e00a803e02186c22d09f621f387f61fc82de0bc8b2a2458d1e09e80267e89c7e0848111021cb421c082be316871e06c87f60b7889e3e4403f19d83121c7a03e) (ReplayFast.packedGroup 6 0x7069c3a05c84da03b40df039803600283be6ae83866b3a09a3638cde18c837203799f5034c07a00d800a58c83be5a7403b039804a1599eda3079a7a8678ddd00ac07a00d800a25d856600a803a06d96320ef969e7b695e6019964a30784665a8403b00a801200283865fe80e65f9807a570979e09a83725d0803a02b808b1a2810500ac01201e8036002813e114802a01980120028976307980a118979d00ac07a00d800a06d891d004c15a034807a159801279f9d8a729818e09c401305698de034809a01e800a25d8566045808a77b9f5a048811a20b88aa79282821fba116656802a0044117034807a09c40d315998de32e82f2034800a25d856611d90961429cc262e40d3159801e02385b2066407b0348036002897601e979e0e097161328462088980901ec382045807a00289761599d66004816211d995a1438919004c00a159801e16c819a0bc811a04898de25d813a82a98c21e7813605e8ad62208bce0044137002850e059813504ec09a0028976159909662e856a090411700f86d21b38222002897611d817665640d3002813a0e08036083845100ac566307834a00a40772d586e900dc20e0028976159850613f8512145803607781e215a81ae3be995a050891a079807631882e27738dce0f581166308c8a1e69c56034403700e856a00d856679f899e12388aa0059c1e0e9403700e856a1448566007803623f890e2c99c1e1d8809a23482f100dc03a15a84fe14189761598cfa7a283a67c980363738a1276641ef4da806507acc9647d41e71b2869e0c182ea0bfa0de75e85e9078c56a14189760e081e209c844e0bc8a1232d41e31599d8a713803a06383a5077c4fe144809a002961e0b041d36ec83c666c41cf3f18fc9072c11e30941c3257814d043c10e0da41bf0da814e05741b326e85d9053c9ee28a414b2a08a8e311413f5c581b657e403700d98c22ea9c55026c09a00281033b2a185026c00a20e814a2e98b4a1fa87fa04f9c9a832809a0198112159801e16c803a348853a47a879603d8d766309c1e1a081020e99ade152414b04f809a019800a044883a159801e272838e2708d76166966a16c8eaa00e8d22767853a3478a0a1fb891a2c686de813854a1d98852387814d04fc00a2e6961e052409b1598b063088c1e04f809a21e81ca2ea86e600e409b3088b06301813e307800a044856600785da00e867a1b98d76026a02682a8f09032c7ca23487ee03241ab1ad867d068d6ea7718b1632e419f1648535066de56093419711fa011063ceb220498c103bc92e03b41870018a59060ca168114177159a22e8628cc105cc05e18c80ae4c9a17904dc2a2714888204d845105bc772810416725d817a55f944e1418e5d055c56607384fa4f08c5d052c38e14e414310b844a532413f159a221049ccea79b889503bc63225f80ee26c411713f85060a1411320e89b9043c0722a0874d040c7fa1f49d6677b827d03fcc720f183aa58a40fb252944a0f1957903cdb6e0f3979d02ac10202a83ce0f196f902ad11665f40a30288b5d014c04a3dc40430129025003c9a20038a8e0028041003d56a69c97920c683b60439b2e25d838203980aa6d4863201485c224b80f26da93b20dc98d668080ae0038d2a04f8d7e0778925003c0ae25f831a85e9c96129839a1009ae60fe83fe00340f30ed9b2e0399b5224b86320ed9b2e25d85c20c68372680897e03b89b22b88ad22498d7a1f088ea0e69c9503bc6323788dea35f8cda825814603740cf0339c422df9c39033cb822de9c3502cc63e0e440873c480863c582ee3cd409f00285bd021cf3608b8f11012c086075809e021804a3c4822e48b404b012808602780b215a8976159854e0bd83023d18f6e2ec83f22018f6a3cc9f0e033821a02680ee8149e362868ace7718f5903bc04a03b40cf012808602780b225d8302153856a3db88063cc83f23da80ce03bce4272d87ba3d240cf15a8f6e2ec8086153804a8149e362868ace8168f5902ccf5238a8f7e0b98f21027c08602780b208b856a37340b302181d6027808608b80b20bb8f7d02cc04a027808608b8c3a2738e4272d8c7a36d409f0218976012856a74681d63db8f463d4889208c40870128c3a0ad8f65012c04a02780b231a808502ccc8202c8f65027c09e30e80b5027c83a3208e5a0128e8202780b31e98fc9027d34a15c803d012cc8219040071dc8d5601289660e08006159809e0d1400721c87e201280ce0019f920b4838202c943a0bc40cf0e080b250e88721f8808e79582d20bc400702c804a259877200184ee21c886e1de87de1f1800215180ce82484822cb8c0e03b40cf18b83b64e080fe4d440b302583821dc877e181821d012c7721df804a02c804a1dc800613b811203c848203e81121dc800613b804a03c848218b80ce0ee810a00040f304480ce1dc800613b80f279f9e7618b88f20ee9e8a00040f31df877a012842204487de1f880f2000837214684d1044c04a1de877e1f787e215984fa)) (q (ReplayFast.packedGroup 6 0x831817e020402b328803e287802e22c832a73c81b21f187ca01140170ca9f620344013016806e31d8c11001c0660e08012164810a729815a0a8800602e801622a81961e8401700480060e080ca0614007019800a004815a72982a200185920e080322cf8066165800a004815a72982a2001859204283860e082f209680963738a1209c81da1488bae0c8833e0389e5a044806a3554007001808e22c813a2f28bc22188cc5004c0860228016218833a0cf80661648382002803200a803a0e18006165832202582f207f9e5a09c80120518036026803e12e868a06a868201e80a5004cd1e09c80167968862002803200a803a00183962fc801222d86b23888825025d2d225492d9022c382019800a00c802a165808a4b480864df92da4ec8101022c12e5709e8e0f3969d021c25a263806501dc12a620402b005833a0cf936a00283860e08f6200c80762f280de7dd93b200a827206e890501dc00a0e0803a2f0811600f88b273c93b21e8403b019801611f85920e087a1006c1d600e4017005800a0e080320e19d8a0c8801a00a807604888ae0218af22f2407776283820e1800a00c801a00a807659a8cea15481a501dc01a002838200c803a0e19d8a00a88961548611006c00a0e0803276280967b693b204e937e027803a15486120624017002838200c8386762817a2f0813a0dc809600a801a045801602183160bc4017002813a2f0811602580160e18af20e980de0a4a1860bc401b04e801a005808a2bc852e14680de04c8076722408b02180f63b9842100ac37200280120e583b600a812e029809a5d0979e5b8803e02b8266022417b355800a0e08032762803a075821605ea092804937e22580121cc83b60b38672602417b002838200c803a085809e2bc817a2cf409f002838200c9d8a027818b00a8011027c00a33a809e225400f00381d1043c00e043418300381c9052c00e052417b003819d05dc00e06f4073003807103ec00e03e4063003806105cc00e0ec416f0038b45059c00e0da40ab00380a9058c00e321415f00382d5055c00e31641470038ac1050c00e292413f0039d5504ec00e7b54137003945104cc00e309412f00388cd049c00e05740830038081048c00e062411b003812d045c00e7ca4107003865100cc00e00c40f70038bdd03cc00e12f40ef0038441039c00e1c040e30038575037c00e24d40d30038ead033c00e55040c7003953d02ec00e15140a30039bb9027c596857403b00e926a157913500dc00e00da0e5021d36a02e402f003936a021800a00b80a221888b202e812e0008bc2331809e1478e1612640a322c9d6d00bc00e002808622c8eae0da8a220318bb67db85a215b8c2a2bf80a20bc83d62e0874e00b838e78a9d61031c00e002836a02188b275b80bb003890617188460ba80b5019c00e02740570038055000c0660004087003936a02e85c683880862be98b608580d1021c00e02180ba00280c630085c683888b20da86ae03380d342391bd033c00e01f836a17182167ff891641740c700288b273c40bb00380c602188b22f0800a0da86ae01f80ba154803254f9c5275940bb00388b22f08086171800a031836a1ab807e1b1805273c8a2202e816e71480ce77b86ce1ab86c638287aa1ff87ce0e2a055033c00e2cb9dee2af843d02ec00e02185c600288b273c8a1e00780ba17640c7003936a021801e31a8c562418bde17185020038c562418c6a02ec1120bc40872f0800e0029d5501fc00e2198a7201f405f003836a07d813228088b22f0807e0f093aa4e98045004c3860dc808603c80ba03183ce5a79c1a70e9a42004805e18c80ae4ec8106038990a0518cce07181726c584a610040c75f998065fe95c25d0893a18c805e02ba0c102ec0ba0f3826a57040bb5a7801209993b2642408700f89661a280ba05388b202140bb00388ce5da9aba69f99f6026a09602b80ee35e81061f084de85e40a75f983b66ae409b6b383b65fe408700189660538586267407b0298105008c00e0084067003944a0ea953d014c00e66d9bba0ea9ac1012c00e04b991e05740430039fed00ec552155919100dc02a6b583ce5da402b0ed83ba601400f003802a0e0800a59d8e8e031400f003856a4b4856a003809a33a803a1a3402b15a85b20038036159801e002802a02692d259d8bce1f493d678a8d2205580f627d402b00385b215a81260838036159804200a8eb277b956e55a97760bc803a12a967e38a4043003800a143843a00ec00e00282f20bf8e8e4b6402b083803625d9d9a11180ba117956a10c9775004d69e7069c3a6019a4203380ed003c02a004800e00d800a07b845100ac02a0128566153804201486fe226400f00a801201e800a00395c25e7803a09a90ca60180e60e197e606097f900ec272021826a4a9400f00e800e01980d1003c03a00a80de00a801216c838603980360028372019800e7069c3a7019a4212c817100ec386039802a0048036002897600e80d20dc80de690800e) (ReplayFast.packedGroup 5 0x48592019401300180022f0813e05681264da800e005801205b4017000800e2f2885222b8006213884a037936a33e92ba04a807611c80c202f9ee223c88fe24382921738b6e02c401302d884605a9241000c00200f800600380661658592004802e22c8d9e01780c60338bf1004c066165800e00080064b4816605d89ee14681c2253813612780623f34003004803e00194ae00b86ae1b48066164801614785220008b3e008401701985920e29ec21658012007800e00f800652b86c600587b2050401700b8bd617c80ee76d92d22ba8a62014875a80f81cd004c00600f94ae00b80120198f8e218800e1b480ea3858bd2148849e6bf82120bc4013019886200f849a03a8025000c00201f8881003c00e00f800600a800a2ab8cb20539db60c2859a00580361b386d22e68b0a00482ca637838a0689c1e218a0b2714836e759839100dc00a043401700a800e0028aae0538cb259a80060e38032005816601c819233a8036291855e08b92d5005c00a0e38032004800e00f802a2ab814e59a80061b189ca0369aee0144013003803e00a800a2ab814e32c966a0019d1a005838e272803200e86c60e280da7b0805280f81920048036015403b746966a001816601c819200dd66a33a8a4615792060bb92d5005ddb60c2800a2ab859a0538cb200f80062c29f9a1fa810e1b48e16040400f00a966a2dc8006002803600e800e005832a01082ba23485921bb829a011819233a92da154855e08b81a64b585a62958a4615f80aa047991e77b98f5011ca0204980fa7a286c227f4043002803600a8016280800e0018046049804203e86c21498065011c03a59a8cea1578dcd005d66a00a800a001811a1a3803600380d21a986c200e801633a855215781a6218864a011887e166878204489b657388be4b6821603f80d64aa404700181720349c5222081520a694b6011400f00e800a00a8006003804e0168a9a03689ca057405b59a803a6128a9a0368a962a289ca70c404f04681260479d6627780d900ec00a001802200c811a8368125003c00a0038022028400f2dc80060208156647811e058800a7599c9277b804e02499aa0039f8a66b83260cd400f0f1800e29e99b500dc00a001803a23f89ba26da0c600d817e7a2815500ec15a00e4013004868d011c00604680e61a3819205a878a09d403b002966a001812600e80d100ad66a0018ca22f0802a04f815a04980d200d89ba00ece1e05280f2272817e1da808100dc832))) (q (ReplayFast.packedGroup 2 0x4b485960194017034802e056401300580120038002001801a1658aca4ae991e012816e48f889648c810605a81e9006c01200582f2003800200192d22cc8125005c012003800200188d216482e20a692d203e8126047815a6379dee759803257c8a027a2888223c88aa1f9801a0604013) (ReplayFast.packedGroup 1 0xa001800200380120468016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3141:=zu 60 1 [61,44,28] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  intro h16 h22 h56 h78 h84 h87 h88 h92 h93 h96 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u72 := (R u96 (R u88 (R u84 (zu 23 1 [19,31,7] (by decide)) 84) 88) 96)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24662 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u72 72) u112 112),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z1275 u29 29),(zp false [9,57] [40] 1 0 (by decide)),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3189,(zp false [30,53,57] [] 0 0 (by decide)),Z3189,Z3189⟩⟩,⟨⟨(R Z189 u72 72),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1495 93),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk113.1.1.2.2.1,(zp false [9,39,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 13 4 (by decide))⟩,⟨⟨Z489,(zp true [14,59,62] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1781,(zp false [3,18,29] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 55 2 (by decide))⟩,⟨⟨(R u16 Z790 16),(zp false [3,24] [40] 1 0 (by decide)),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z2021,(zp false [5,17,39] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2983,(zp false [24,29,57] [] 0 0 (by decide)),Z2983,Z2983⟩,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1314,(zp false [17,57] [40] 1 0 (by decide)),Z1314,Z1314⟩,⟨bk45.2.1.1.1.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3234,(zp false [53,57,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R u22 Z261 22),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u93 Z1516 93),(zp false [29,63] [46] 0 1 (by decide)),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 20 1 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1870,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z1870,Z1870⟩,⟨(R u56 Z2795 56),(zp false [18,53,63] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩,(zb 61 0 (by decide))⟩,⟨⟨(R u84 Z925 84),(zp false [3,53] [46] 0 1 (by decide)),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u56 Z2059 56),(zp false [5,18,63] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩,(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1342,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1342,Z1342⟩,⟨(R u109 Z2328 109),(zp false [9,17,33] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u56 (zu 63 0 [62,55,47] (by decide)) 56)⟩,⟨⟨Z341,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z341,Z341⟩,⟨Z1591,(zp false [54,63] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [26,35,61] [] 0 0 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2845 56),(zp false [20,29,30] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩,(R (R (zp true [7,47] [16] 1 0 (by decide)) u72 72) u112 112)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(zp false [5,33] [40] 1 0 (by decide)),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2155,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2155,Z2155⟩,⟨Z3070,(zp false [29,30,53] [] 0 0 (by decide)),Z3070,Z3070⟩,(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1407 u92 92),(zp false [20,63] [46] 0 1 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,24,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u16 Z371 16),(zp true [14,25,59] [] 0 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,5,63] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u84 Z2669 84),(zp false [17,51,63] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩,(zb 47 3 (by decide))⟩,⟨⟨Z750,(zp true [38,61,62] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1984,(zp false [5,6,57] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,39,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112)⟩,⟨⟨(R u22 Z1112 22),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u43 Z2225 43),(zp false [5,30,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 (R u93 Z3141 93) 109),(zp false [29,51,54] [] 0 0 (by decide)),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R (zp true [7,25,26] [] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [7,38,61] [] 0 0 (by decide)) u72 72),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u93 Z1286 93),(zp false [17,24] [46] 0 1 (by decide)),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3197,(zp false [33,39,53] [] 0 0 (by decide)),Z3197,Z3197⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u93 Z1500 93),(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,57,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨Z501,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u87 87) u112 112),Z501,Z501⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 (R u22 Z2749 22) 56),(zp false [18,29,51] [] 0 0 (by decide)),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩,(zb 57 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp false [3,29] [46] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z2035,(zp false [5,17,57] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2987,(zp false [24,53,57] [] 0 0 (by decide)),Z2987,Z2987⟩,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u72 72) u78 78)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1318,(zp false [18,20] [40] 1 0 (by decide)),Z1318,Z1318⟩,⟨bk109.1.2.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u22 Z1536 22),(zp false [33,53] [40] 1 0 (by decide)),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 24 5 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [25,35,59] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1880,(zp false [3,29,39] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2813,(zp false [20,24,30] [] 0 0 (by decide)),Z2813,Z2813⟩,(zb 61 3 (by decide))⟩,⟨⟨(R Z958 u20 20),(zp false [5,9] [40] 1 0 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u56 Z2066 56),(zp false [5,20,30] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u72 72) u78 78)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1352,(zp false [20,30] [40] 1 0 (by decide)),Z1352,Z1352⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R u56 (zu 63 0 [59,55,47] (by decide)) 56)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u96 (R u93 Z1601 93) 96),(zp false [3,5,9] [] 0 0 (by decide)),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1956,(zp false [3,51,53] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u56 Z2852 56),(zp false [20,29,53] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112)⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(zp false [5,51] [46] 0 1 (by decide)),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2195,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2195,Z2195⟩,⟨Z3095,(zp false [29,33,39] [] 0 0 (by decide)),Z3095,Z3095⟩,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u72 72) u112 112)⟩⟩,⟨⟨⟨Z141,(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),Z141,Z141⟩,⟨(R Z1411 u92 92),(zp false [24,33] [40] 1 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 3 1 (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1742,(zp false [3,6,53] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨Z2681,(zp false [17,57,63] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 48 1 (by decide))⟩,⟨⟨(R Z772 u80 80),(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1989,(zp false [5,9,51] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨Z2950,(zp false [20,53,54] [] 0 0 (by decide)),Z2950,Z2950⟩,(zp true [14,62] [32] 0 1 (by decide))⟩,⟨⟨Z1159,(zp false [6,39] [46] 0 1 (by decide)),Z1159,Z1159⟩,⟨bk107.2.1.1.1.1,(zp false [5,30,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [29,53,57] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (zp true [7,25,61] [] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u72 72) u112 112),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1304,(zp false [17,29] [46] 0 1 (by decide)),Z1304,Z1304⟩,⟨bk43.2.2.1.1.1,(zp false [6,18,20] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3203,(zp false [33,57,63] [] 0 0 (by decide)),Z3203,Z3203⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87) u112 112),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u93 Z1505 93),(zp false [29,39] [40] 1 0 (by decide)),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨Z2522,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩,(zb 17 5 (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [22,38,47] [] 0 0 (by decide)) u87 87) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1840,(zp false [3,20,39] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2777,(zp false [18,29,63] [] 0 0 (by decide)),Z2777,Z2777⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp false [3,33] [46] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z2046,(zp false [5,18,29] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2993,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z2993,Z2993⟩,(R (zp true [7,11,26] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [11,14,26] [] 0 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1322,(zp false [18,29] [40] 1 0 (by decide)),Z1322,Z1322⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,29,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R (R Z1542 u29 29) u32 32),(zp false [51,53] [46] 0 1 (by decide)),(R (R Z1542 u29 29) u32 32),(R (R Z1542 u29 29) u32 32)⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 27 3 (by decide))⟩,⟨⟨(R u16 Z577 16),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1886,(zp false [3,29,57] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R (R Z2835 u87 87) u120 120),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,(zb 62 1 (by decide))⟩,⟨⟨(R u84 Z971 84),(zp false [5,20] [40] 1 0 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R (R Z2099 u72 72) u112 112) u120 120),(zp false [5,20,53] [] 0 0 (by decide)),(R (R (R Z2099 u72 72) u112 112) u120 120),(R (R (R Z2099 u72 72) u112 112) u120 120)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u72 72) u78 78)⟩⟩,⟨⟨⟨Z87,(zp true [11,26,37] [] 0 0 (by decide)),Z87,Z87⟩,⟨(R Z1359 u92 92),(zp false [20,51] [40] 1 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk45.2.1.2.1.1,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(R u96 (zu 63 1 [61,59,31] (by decide)) 96)⟩,⟨⟨(R u16 Z355 16),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u96 Z1608 96),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,30,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 41 2 (by decide))⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1972,(zp false [3,57,63] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R u56 (R Z2864 u24 24) 56),(zp false [20,30,39] [] 0 0 (by decide)),(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87)⟩,⟨⟨(R u93 Z1088 93),(zp false [5,57] [40] 1 0 (by decide)),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2201,(zp false [5,29,30] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R Z3102 u92 92),(zp false [29,33,57] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u72 72) u87 87)⟩⟩,⟨⟨⟨(R Z165 u20 20),(zp true [11,61,62] [] 0 0 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1429,(zp false [24,57] [46] 0 1 (by decide)),Z1429,Z1429⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,29,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 5 1 (by decide))⟩,⟨⟨Z471,(zp true [14,38,62] [] 0 0 (by decide)),Z471,Z471⟩,⟨Z1768,(zp false [3,9,53] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.2.1.2.1,(zp false [18,20,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 51 1 (by decide))⟩,⟨⟨Z776,(zp false [3,5] [46] 0 1 (by decide)),Z776,Z776⟩,⟨Z1993,(zp false [5,9,63] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨Z2962,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩,(R (zp true [25,47] [16] 1 0 (by decide)) u112 112)⟩,⟨⟨Z1163,(zp false [6,63] [46] 0 1 (by decide)),Z1163,Z1163⟩,⟨bk107.1.2.2.1.1,(zp false [5,33,57] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3173,(zp false [29,57,63] [] 0 0 (by decide)),Z3173,Z3173⟩,(R (zp true [7,26,61] [] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [7,61,62] [] 0 0 (by decide)) u72 72),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1310,(zp false [17,39] [46] 0 1 (by decide)),Z1310,Z1310⟩,⟨bk107.2.1.1.2.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3209,(zp false [51,53,54] [] 0 0 (by decide)),Z3209,Z3209⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u93 Z1510 93),(zp false [29,54] [40] 1 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk49.1.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1853,(zp false [3,20,63] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R (R Z2784 u86 86) u120 120),(zp false [18,39,53] [] 0 0 (by decide)),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,(m.conC 8 (by decide))⟩,⟨⟨Z883,(zp false [3,39] [46] 0 1 (by decide)),Z883,Z883⟩,⟨(R u56 Z2052 56),(zp false [5,18,51] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2997,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z2997,Z2997⟩,(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1326,(zp false [18,53] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R u56 (zu 63 0 [62,61,55] (by decide)) 56)⟩,⟨⟨Z310,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z310,Z310⟩,⟨(R u96 Z1558 96),(zp false [53,54] [40] 1 0 (by decide)),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [25,59,61] [] 0 0 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨bk45.1.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2839 u87 87),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (R (zp true [7,13] [32] 0 1 (by decide)) u72 72) u78 78)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,24,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3052,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u72 72) u78 78)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,35,37] [] 0 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1365,(zp false [20,54] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨bk109.2.1.2.1.2,(zp false [9,20,63] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(m.conC 1 (by decide))⟩,⟨⟨(R u16 Z362 16),(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u96 (R u88 Z1653 88) 96),(zp false [3,5,39] [] 0 0 (by decide)),(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R Z2652 u20 20),(zp false [17,39,54] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩,(zb 42 2 (by decide))⟩,⟨⟨Z688,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z688,Z688⟩,⟨Z1980,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z1980,Z1980⟩,⟨bk49.2.2.2.1.2.2,(zp false [20,30,57] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨(R u22 Z1102 22),(zp false [6,17] [46] 0 1 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2205,(zp false [5,29,53] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk45.2.2.2.2.1.1,(zp false [29,39,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩,(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u72 72) u87 87) u112 112)⟩⟩,⟨⟨⟨Z176,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z176,Z176⟩,⟨(R (R Z1438 u20 20) u32 32),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R (R Z1438 u20 20) u32 32),(R (R Z1438 u20 20) u32 32)⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,29,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 9 1 (by decide))⟩,⟨⟨Z480,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z480,Z480⟩,⟨Z1774,(zp false [3,17,39] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.2.2.2.1.1,(zp false [18,20,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 54 0 (by decide))⟩,⟨⟨(R u16 Z782 16),(zp false [3,18] [40] 1 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z2006,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2006,Z2006⟩,⟨Z2973,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z2973,Z2973⟩,(zp true [26,61] [16] 1 0 (by decide))⟩,⟨⟨Z1167,(zp false [9,29] [40] 1 0 (by decide)),Z1167,Z1167⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,51,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3181,(zp false [30,39,53] [] 0 0 (by decide)),Z3181,Z3181⟩,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z1276 u29 29),(zp false [9,63] [40] 1 0 (by decide)),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,53,63] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3191,(zp false [30,53,63] [] 0 0 (by decide)),Z3191,Z3191⟩⟩,⟨⟨Z194,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z194,Z194⟩,⟨(R u93 Z1497 93),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨Z495,(zp true [14,61,62] [] 0 0 (by decide)),Z495,Z495⟩,⟨Z1782,(zp false [3,18,39] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2734,(zp false [18,29,30] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 55 3 (by decide))⟩,⟨⟨(R u16 Z792 16),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z2026,(zp false [5,17,51] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2984,(zp false [24,29,63] [] 0 0 (by decide)),Z2984,Z2984⟩,(zp true [59,61] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1315,(zp false [17,57] [46] 0 1 (by decide)),Z1315,Z1315⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3235,(zp false [54,57,63] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R u22 Z263 22),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u93 Z1517 93),(zp false [30,51] [40] 1 0 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [22,61,62] [] 0 0 (by decide)) u87 87),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1875,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z1875,Z1875⟩,⟨(R u56 Z2796 56),(zp false [18,54,57] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(zb 61 1 (by decide))⟩,⟨⟨(R Z934 u86 86),(zp false [3,57] [40] 1 0 (by decide)),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u56 Z2061 56),(zp false [5,20,24] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u72 72) u78 78)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u87 87) u112 112),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1343,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z1343,Z1343⟩,⟨Z2329,(zp false [9,17,39] [] 0 0 (by decide)),Z2329,Z2329⟩,(R u56 (zu 63 0 [61,59,55] (by decide)) 56)⟩,⟨⟨Z344,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z344,Z344⟩,⟨Z1592,(zp false [57,63] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 33 3 (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1939,(zp false [3,39,54] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u56 Z2846 56),(zp false [20,29,33] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R (R (zp true [7,47] [32] 0 1 (by decide)) u72 72) u112 112)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(zp false [5,39] [40] 1 0 (by decide)),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2175,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),Z2175,Z2175⟩,⟨Z3073,(zp false [29,30,54] [] 0 0 (by decide)),Z3073,Z3073⟩,(R (zp true [7,14,37] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1408 u92 92),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,24,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(m.conC 5 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,25,61] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,6,20] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u84 Z2670 84),(zp false [17,53,54] [] 0 0 (by decide)),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(zb 47 4 (by decide))⟩,⟨⟨Z761,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z761,Z761⟩,⟨Z1985,(zp false [5,9,17] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112)⟩,⟨⟨(R u22 Z1113 22),(zp false [6,29] [40] 1 0 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,30,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [29,51,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩,(R (zp true [7,25,38] [] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u72 72) u112 112),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u93 Z1287 93),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨bk43.2.1.2.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3198,(zp false [33,53,57] [] 0 0 (by decide)),Z3198,Z3198⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u93 Z1501 93),(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨Z505,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z505,Z505⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u56 (R u22 Z2750 22) 56),(zp false [18,29,53] [] 0 0 (by decide)),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩,(zb 57 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp false [3,30] [40] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z2038,(zp false [5,17,63] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2988,(zp false [24,53,63] [] 0 0 (by decide)),Z2988,Z2988⟩,(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1319,(zp false [18,20] [46] 0 1 (by decide)),Z1319,Z1319⟩,⟨bk109.2.1.1.1.1,(zp false [6,29,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u22 Z1537 22),(zp false [39,51] [46] 0 1 (by decide)),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1882,(zp false [3,29,51] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2827,(zp false [20,24,53] [] 0 0 (by decide)),Z2827,Z2827⟩,(zb 61 4 (by decide))⟩,⟨⟨(R Z959 u20 20),(zp false [5,17] [46] 0 1 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u56 Z2068 56),(zp false [5,20,33] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u72 72) u78 78)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [11,25,59] [] 0 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1353,(zp false [20,30] [46] 0 1 (by decide)),Z1353,Z1353⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,17,63] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zu 63 1 [62,61,59] (by decide))⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u96 (R u93 Z1602 93) 96),(zp false [3,5,17] [] 0 0 (by decide)),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨bk113.2.1.1.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1959,(zp false [3,53,54] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u56 Z2854 56),(zp false [20,29,54] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩,(zp true [11,61] [32] 0 1 (by decide))⟩,⟨⟨Z1042,(zp false [5,53] [40] 1 0 (by decide)),Z1042,Z1042⟩,⟨Z2196,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z2196,Z2196⟩,⟨Z3099,(zp false [29,33,51] [] 0 0 (by decide)),Z3099,Z3099⟩,(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨Z159,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z159,Z159⟩,⟨Z1416,(zp false [24,51] [40] 1 0 (by decide)),Z1416,Z1416⟩,⟨(R u16 Z2455 16),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zb 3 3 (by decide))⟩,⟨⟨Z455,(zp true [14,37,61] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1754,(zp false [3,9,20] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 48 4 (by decide))⟩,⟨⟨(R Z773 u80 80),(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1990,(zp false [5,9,53] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2956,(zp false [20,53,63] [] 0 0 (by decide)),Z2956,Z2956⟩,(R (R (zp true [22,47] [16] 1 0 (by decide)) u87 87) u112 112)⟩,⟨⟨Z1160,(zp false [6,51] [46] 0 1 (by decide)),Z1160,Z1160⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,33,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [29,53,63] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R (zp true [7,26,37] [] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u72 72) u112 112),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1307,(zp false [17,30] [40] 1 0 (by decide)),Z1307,Z1307⟩,⟨bk107.2.1.2.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3206,(zp false [39,51,63] [] 0 0 (by decide)),Z3206,Z3206⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u93 Z1506 93),(zp false [29,51] [40] 1 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 18 0 (by decide))⟩,⟨⟨Z509,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z509,Z509⟩,⟨Z1849,(zp false [3,20,51] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R Z2781 u120 120),(zp false [18,30,53] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(zb 59 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp false [3,39] [40] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z2047,(zp false [5,18,30] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2994,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z2994,Z2994⟩,(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [11,14,35] [] 0 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1323,(zp false [18,29] [46] 0 1 (by decide)),Z1323,Z1323⟩,⟨bk109.2.1.1.1.2,(zp false [6,30,54] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z300,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z300,Z300⟩,⟨(R u96 (R u93 Z1546 93) 96),(zp false [51,54] [46] 0 1 (by decide)),(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 27 4 (by decide))⟩,⟨⟨Z579,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z579,Z579⟩,⟨Z1887,(zp false [3,29,63] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,(zb 62 2 (by decide))⟩,⟨⟨(R u84 Z972 84),(zp false [5,24] [40] 1 0 (by decide)),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R (R Z2100 u72 72) u112 112) u120 120),(zp false [5,20,54] [] 0 0 (by decide)),(R (R (R Z2100 u72 72) u112 112) u120 120),(R (R (R Z2100 u72 72) u112 112) u120 120)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u72 72) u78 78) u112 112)⟩⟩,⟨⟨⟨Z88,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z88,Z88⟩,⟨Z1360,(zp false [20,51] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨bk45.2.2.1.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u120 120)⟩,⟨⟨Z357,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),Z357,Z357⟩,⟨(R u93 Z1610 93),(zp false [3,5,29] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2626,(zp false [17,30,63] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 41 3 (by decide))⟩,⟨⟨(R u16 Z682 16),(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1973,(zp false [5,6,17] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨(R u56 (R Z2865 u24 24) 56),(zp false [20,30,51] [] 0 0 (by decide)),(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(zp false [5,63] [40] 1 0 (by decide)),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2202,(zp false [5,29,33] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R Z3103 u92 92),(zp false [29,33,63] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u72 72) u87 87)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1434 u20 20) u32 32),(zp false [24,63] [46] 0 1 (by decide)),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨bk49.1.2.1.1.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨Z472,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z472,Z472⟩,⟨Z1770,(zp false [3,9,63] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.2.2.1.1.2.2,(zp false [18,20,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 51 3 (by decide))⟩,⟨⟨(R u16 Z778 16),(zp false [3,6] [46] 0 1 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1994,(zp false [5,17,18] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2965,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z2965,Z2965⟩,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112)⟩,⟨⟨Z1164,(zp false [9,18] [40] 1 0 (by decide)),Z1164,Z1164⟩,⟨bk107.2.1.1.1.2.2,(zp false [5,33,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3176,(zp false [30,33,39] [] 0 0 (by decide)),Z3176,Z3176⟩,(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1311,(zp false [17,53] [40] 1 0 (by decide)),Z1311,Z1311⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,20,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3210,(zp false [51,53,57] [] 0 0 (by decide)),Z3210,Z3210⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u93 Z1513 93),(zp false [29,54] [46] 0 1 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk49.1.2.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 18 4 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1856,(zp false [3,24,29] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R Z2785 u86 86),(zp false [18,39,57] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩,(zb 59 4 (by decide))⟩,⟨⟨(R Z907 u20 20),(zp false [3,51] [40] 1 0 (by decide)),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2054,(zp false [5,18,53] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2998,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z2998,Z2998⟩,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u72 72) u112 112)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [11,14,59] [] 0 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1327,(zp false [18,54] [46] 0 1 (by decide)),Z1327,Z1327⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨Z320,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z320,Z320⟩,⟨Z1572,(zp false [53,57] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨Z2574,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2574,Z2574⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z613 u80 80),(zp true [25,59,62] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨bk109.1.1.2.1.1,(zp false [3,33,54] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2841 56),(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (zp true [7,14] [16] 1 0 (by decide)) u72 72)⟩,⟨⟨(R u84 Z1019 84),(zp false [5,29] [40] 1 0 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,24,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3063,(zp false [29,30,33] [] 0 0 (by decide)),Z3063,Z3063⟩,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u72 72) u87 87)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1368,(zp false [20,54] [46] 0 1 (by decide)),Z1368,Z1368⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u16 Z364 16),(zp true [14,25,26] [] 0 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u96 (R u88 Z1660 88) 96),(zp false [3,5,51] [] 0 0 (by decide)),(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,⟨Z2662,(zp false [17,39,63] [] 0 0 (by decide)),Z2662,Z2662⟩,(m.conC 4 (by decide))⟩,⟨⟨Z696,(zp true [38,41,62] [] 0 0 (by decide)),Z696,Z696⟩,⟨Z1981,(zp false [5,6,29] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨bk49.2.2.2.1.1,(zp false [20,33,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨(R u22 Z1103 22),(zp false [6,18] [46] 0 1 (by decide)),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2206,(zp false [5,29,54] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk109.2.2.2.1.2.2,(zp false [29,39,57] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1439 u20 20) u32 32),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R (R Z1439 u20 20) u32 32),(R (R Z1439 u20 20) u32 32)⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,30,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨Z483,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z483,Z483⟩,⟨Z1775,(zp false [3,17,53] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,20,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u16 Z784 16),(zp false [3,18] [46] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z2017,(zp false [5,17,29] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2975,(zp false [24,29,51] [] 0 0 (by decide)),Z2975,Z2975⟩,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112)⟩,⟨⟨Z1168,(zp false [9,33] [40] 1 0 (by decide)),Z1168,Z1168⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3182,(zp false [30,39,54] [] 0 0 (by decide)),Z3182,Z3182⟩,(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [7,37,62] [] 0 0 (by decide)) u72 72),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1278,(zp false [17,20] [40] 1 0 (by decide)),Z1278,Z1278⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,57,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3193,(zp false [30,54,57] [] 0 0 (by decide)),Z3193,Z3193⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u93 Z1498 93),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk113.1.1.2.1.1,(zp false [9,53,63] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 14 0 (by decide))⟩,⟨⟨Z499,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u112 112),Z499,Z499⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u56 (R u22 Z2747 22) 56),(zp false [18,29,33] [] 0 0 (by decide)),(R u56 (R u22 Z2747 22) 56),(R u56 (R u22 Z2747 22) 56)⟩,(m.conC 9 (by decide))⟩,⟨⟨(R u16 Z795 16),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z2028,(zp false [5,17,53] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2985,(zp false [24,30,53] [] 0 0 (by decide)),Z2985,Z2985⟩,(zp true [59,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1316,(zp false [17,63] [40] 1 0 (by decide)),Z1316,Z1316⟩,⟨bk109.1.2.2.2.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u22 Z267 22),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u93 Z1518 93),(zp false [30,54] [46] 0 1 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,24,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 24 1 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [25,26,37] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1876,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),Z1876,Z1876⟩,⟨(R u56 Z2797 56),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩,(m.conC 7 (by decide))⟩,⟨⟨Z936,(zp false [3,63] [46] 0 1 (by decide)),Z936,Z936⟩,⟨(R u56 Z2063 56),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩,(R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u72 72) u78 78) u87 87)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1350,(zp false [20,29] [40] 1 0 (by decide)),Z1350,Z1350⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R Z1593 u29 29) u32 32),(zp false [57,63] [46] 0 1 (by decide)),(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,⟨bk113.2.1.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨Z618,(zp true [26,37,61] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1943,(zp false [3,39,57] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u56 Z2848 56),(zp false [20,29,39] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩,(R (zp true [7,62] [16] 1 0 (by decide)) u72 72)⟩,⟨⟨(R u84 Z1031 84),(zp false [5,39] [46] 0 1 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2176,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2176,Z2176⟩,⟨Z3075,(zp false [29,30,57] [] 0 0 (by decide)),Z3075,Z3075⟩,(R (zp true [7,14,38] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,41,59] [] 0 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1409 u92 92),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.conC 8 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,6,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u84 Z2674 84),(zp false [17,53,57] [] 0 0 (by decide)),(R u84 Z2674 84),(R u84 Z2674 84)⟩,(m.conC 10 (by decide))⟩,⟨⟨Z764,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z764,Z764⟩,⟨Z1986,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z1986,Z1986⟩,⟨Z2942,(zp false [20,51,57] [] 0 0 (by decide)),Z2942,Z2942⟩,(zp true [14,59] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1114 22),(zp false [6,29] [46] 0 1 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [29,51,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u93 Z1292 93),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,17,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3201,(zp false [33,53,63] [] 0 0 (by decide)),Z3201,Z3201⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u93 Z1503 93),(zp false [29,30] [46] 0 1 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [22,35,47] [] 0 0 (by decide)) u87 87) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u22 Z2754 22),(zp false [18,29,54] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩,(zb 57 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp false [3,30] [46] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z2043,(zp false [5,18,20] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2989,(zp false [24,57,63] [] 0 0 (by decide)),Z2989,Z2989⟩,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u72 72) u87 87)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1320,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1320,Z1320⟩,⟨bk109.1.2.2.1.2,(zp false [6,29,54] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1538,(zp false [39,63] [46] 0 1 (by decide)),Z1538,Z1538⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 27 0 (by decide))⟩,⟨⟨Z565,(zp true [25,37,59] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1884,(zp false [3,29,53] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2830,(zp false [20,24,57] [] 0 0 (by decide)),Z2830,Z2830⟩,(zb 62 0 (by decide))⟩,⟨⟨(R Z960 u20 20),(zp false [5,18] [40] 1 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u56 Z2069 56),(zp false [5,20,39] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨bk107.2.2.2.1.1,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u72 72) u78 78)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [11,25,61] [] 0 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1354 u92 92),(zp false [20,33] [40] 1 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R u96 (zu 63 1 [62,61,31] (by decide)) 96)⟩,⟨⟨(R Z352 u87 87),(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u96 Z1604 96),(zp false [3,5,18] [] 0 0 (by decide)),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,29,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 38 2 (by decide))⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(zp true [26,59,61] [] 0 0 (by decide)),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1962,(zp false [3,53,57] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u56 Z2857 56),(zp false [20,29,63] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩,(zp true [11,62] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1046 22),(zp false [5,53] [46] 0 1 (by decide)),(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨Z2199,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z2199,Z2199⟩,⟨(R Z3100 u92 92),(zp false [29,33,53] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩,(R (zp true [7,14,61] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨(R Z162 u20 20),(zp true [11,59,61] [] 0 0 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1417,(zp false [24,53] [40] 1 0 (by decide)),Z1417,Z1417⟩,⟨Z2456,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2456,Z2456⟩,(zb 3 4 (by decide))⟩,⟨⟨Z459,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z459,Z459⟩,⟨Z1755,(zp false [3,9,29] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 48 5 (by decide))⟩,⟨⟨(R Z774 u80 80),(zp true [59,61,62] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1991,(zp false [5,9,54] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2958,(zp false [20,57,63] [] 0 0 (by decide)),Z2958,Z2958⟩,(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112)⟩,⟨⟨Z1161,(zp false [6,53] [40] 1 0 (by decide)),Z1161,Z1161⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3158,(zp false [29,54,57] [] 0 0 (by decide)),Z3158,Z3158⟩,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [7,59,61] [] 0 0 (by decide)) u72 72),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1308,(zp false [17,30] [46] 0 1 (by decide)),Z1308,Z1308⟩,⟨bk107.2.1.2.2.1.1,(zp false [6,18,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3207,(zp false [39,53,63] [] 0 0 (by decide)),Z3207,Z3207⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u93 Z1507 93),(zp false [29,53] [40] 1 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk49.1.2.2.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 18 1 (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1850,(zp false [3,20,53] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R (R Z2782 u86 86) u120 120),(zp false [18,33,39] [] 0 0 (by decide)),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,(zb 59 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp false [3,39] [40] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z2048,(zp false [5,18,33] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2995,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z2995,Z2995⟩,(R (zp true [7,11,37] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [11,14,37] [] 0 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1324,(zp false [18,51] [40] 1 0 (by decide)),Z1324,Z1324⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,57,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z308,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z308,Z308⟩,⟨(R u96 (R u93 Z1549 93) 96),(zp false [51,57] [40] 1 0 (by decide)),(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 29 1 (by decide))⟩,⟨⟨(R u16 Z582 16),(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1888,(zp false [3,30,39] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R (R Z2837 u87 87) u120 120),(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,(zb 62 3 (by decide))⟩,⟨⟨Z982,(zp false [5,24] [46] 0 1 (by decide)),Z982,Z982⟩,⟨(R (R (R Z2101 u72 72) u112 112) u120 120),(zp false [5,20,63] [] 0 0 (by decide)),(R (R (R Z2101 u72 72) u112 112) u120 120),(R (R (R Z2101 u72 72) u112 112) u120 120)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u72 72) u78 78)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [11,26,59] [] 0 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1361,(zp false [20,53] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨bk109.2.1.2.2.1,(zp false [9,20,33] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1611 93),(zp false [3,5,30] [] 0 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2628,(zp false [17,33,39] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 41 4 (by decide))⟩,⟨⟨(R u16 Z683 16),(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1975,(zp false [5,6,18] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R u56 (R Z2866 u24 24) 56),(zp false [20,30,53] [] 0 0 (by decide)),(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112)⟩,⟨⟨(R u22 Z1100 22),(zp false [5,63] [46] 0 1 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2203,(zp false [5,29,39] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R Z3104 u92 92),(zp false [29,39,51] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u72 72) u87 87)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1435 u20 20) u32 32),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R (R Z1435 u20 20) u32 32),(R (R Z1435 u20 20) u32 32)⟩,⟨(R u49 Z2505 49),(zp false [9,29,54] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 6 0 (by decide))⟩,⟨⟨Z475,(zp true [14,41,59] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1771,(zp false [3,17,20] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 51 4 (by decide))⟩,⟨⟨(R u16 Z779 16),(zp false [3,9] [40] 1 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1995,(zp false [5,17,20] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨Z2968,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z2968,Z2968⟩,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112)⟩,⟨⟨Z1165,(zp false [9,20] [40] 1 0 (by decide)),Z1165,Z1165⟩,⟨bk107.2.1.1.2.1.1,(zp false [5,39,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3179,(zp false [30,33,53] [] 0 0 (by decide)),Z3179,Z3179⟩,(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1312,(zp false [17,53] [46] 0 1 (by decide)),Z1312,Z1312⟩,⟨bk107.2.2.1.1.1,(zp false [6,20,53] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3211,(zp false [51,53,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z247,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z247,Z247⟩,⟨(R u93 Z1514 93),(zp false [29,57] [40] 1 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 18 5 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1862,(zp false [3,24,39] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R (R Z2786 u86 86) u120 120),(zp false [18,51,53] [] 0 0 (by decide)),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,(m.conC 0 (by decide))⟩,⟨⟨(R u84 Z923 84),(zp false [3,51] [46] 0 1 (by decide)),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u56 Z2055 56),(zp false [5,18,54] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2999,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩,(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [11,14,61] [] 0 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1338,(zp false [18,63] [46] 0 1 (by decide)),Z1338,Z1338⟩,⟨bk109.1.2.1.1.2,(zp false [9,17,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R u56 (zu 63 0 [62,59,55] (by decide)) 56)⟩,⟨⟨Z321,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z321,Z321⟩,⟨Z1589,(zp false [53,63] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨Z2575,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2575,Z2575⟩,(zb 33 0 (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [25,61,62] [] 0 0 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨bk109.1.1.2.2.1,(zp false [3,33,63] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u56 Z2842 56),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z2842 56),(R u56 Z2842 56)⟩,(R (zp true [7,14] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(zp false [5,29] [46] 0 1 (by decide)),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,24,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3065,(zp false [29,30,39] [] 0 0 (by decide)),Z3065,Z3065⟩,(R (zp true [7,14,25] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1369,(zp false [20,57] [40] 1 0 (by decide)),Z1369,Z1369⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,24,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(m.conC 3 (by decide))⟩,⟨⟨Z366,(zp true [14,25,41] [] 0 0 (by decide)),Z366,Z366⟩,⟨(R u96 (R u88 Z1666 88) 96),(zp false [3,5,53] [] 0 0 (by decide)),(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,⟨(R u84 Z2663 84),(zp false [17,51,53] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩,(zb 47 0 (by decide))⟩,⟨⟨Z724,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z724,Z724⟩,⟨Z1982,(zp false [5,6,30] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨bk113.2.2.2.2.1.1,(zp false [20,33,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨(R u22 Z1104 22),(zp false [6,20] [40] 1 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨bk43.2.1.1.1.1,(zp false [5,29,63] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [29,39,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1493 93),(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨Z485,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z485,Z485⟩,⟨Z1779,(zp false [3,17,63] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,24,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 55 0 (by decide))⟩,⟨⟨(R u16 Z786 16),(zp false [3,20] [40] 1 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z2018,(zp false [5,17,30] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2978,(zp false [24,29,53] [] 0 0 (by decide)),Z2978,Z2978⟩,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112)⟩,⟨⟨Z1257,(zp false [9,51] [40] 1 0 (by decide)),Z1257,Z1257⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,51,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3184,(zp false [30,39,57] [] 0 0 (by decide)),Z3184,Z3184⟩,(R (zp true [7,35,61] [] 0 0 (by decide)) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u72 72) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1281 93),(zp false [17,24] [40] 1 0 (by decide)),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨bk43.2.1.2.1.1,(zp false [6,9,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3195,(zp false [30,57,63] [] 0 0 (by decide)),Z3195,Z3195⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u93 Z1499 93),(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk113.1.2.1.1.1,(zp false [9,54,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 15 3 (by decide))⟩,⟨⟨Z500,(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),Z500,Z500⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,20,24] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2748 56),(zp false [18,29,39] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩,(zb 55 4 (by decide))⟩,⟨⟨(R (R u16 Z798 16) u32 32),(zp false [3,29] [40] 1 0 (by decide)),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨Z2032,(zp false [5,17,54] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2986,(zp false [24,30,63] [] 0 0 (by decide)),Z2986,Z2986⟩,(zp true [61,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z35,Z35⟩,⟨Z1317,(zp false [17,63] [46] 0 1 (by decide)),Z1317,Z1317⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z269,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z269,Z269⟩,⟨Z1519,(zp false [30,63] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨bk113.1.2.2.1.1,(zp false [17,24,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 24 3 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1879,(zp false [3,29,30] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2807,(zp false [20,24,29] [] 0 0 (by decide)),Z2807,Z2807⟩,(zb 61 2 (by decide))⟩,⟨⟨(R Z957 u20 20),(zp false [5,6] [46] 0 1 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u56 Z2065 56),(zp false [5,20,29] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u72 72) u78 78)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [11,25,35] [] 0 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1351,(zp false [20,29] [46] 0 1 (by decide)),Z1351,Z1351⟩,⟨bk45.2.2.1.1.1,(zp false [9,17,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R u56 (zu 63 0 [61,55,47] (by decide)) 56)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u96 (R u93 Z1599 93) 96),(zp false [3,5,6] [] 0 0 (by decide)),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1955,(zp false [3,39,63] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u56 Z2851 56),(zp false [20,29,51] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(zp false [5,51] [40] 1 0 (by decide)),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2178,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2178,Z2178⟩,⟨Z3089,(zp false [29,30,63] [] 0 0 (by decide)),Z3089,Z3089⟩,(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨Z139,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z139,Z139⟩,⟨(R Z1410 u92 92),(zp false [24,29] [40] 1 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 3 0 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1731,(zp false [3,6,39] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2675 u120 120),(zp false [17,53,63] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(zb 48 0 (by decide))⟩,⟨⟨Z767,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z767,Z767⟩,⟨Z1988,(zp false [5,9,33] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨Z2946,(zp false [20,51,63] [] 0 0 (by decide)),Z2946,Z2946⟩,(zp true [14,61] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1115 22),(zp false [6,30] [46] 0 1 (by decide)),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,30,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [29,53,54] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R (zp true [7,25,59] [] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u72 72) u112 112),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u93 Z1293 93),(zp false [17,29] [40] 1 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,17,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3202,(zp false [33,54,63] [] 0 0 (by decide)),Z3202,Z3202⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u93 Z1504 93),(zp false [29,33] [40] 1 0 (by decide)),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u113 Z2521 113),(zp false [17,20,24] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 17 4 (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1837,(zp false [3,20,33] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2768,(zp false [18,29,57] [] 0 0 (by decide)),Z2768,Z2768⟩,(zb 57 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp false [3,33] [40] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z2044,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z2044,Z2044⟩,⟨Z2991,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z2991,Z2991⟩,(R (zp true [7,11,25] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [11,14,25] [] 0 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1321,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1321,Z1321⟩,⟨bk109.2.1.1.2.1,(zp false [6,29,57] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 Z1539 22),(zp false [51,53] [40] 1 0 (by decide)),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 27 1 (by decide))⟩,⟨⟨(R u16 Z576 16),(zp true [25,37,61] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1885,(zp false [3,29,54] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R Z2834 u120 120),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(m.conC 6 (by decide))⟩,⟨⟨(R u84 Z970 84),(zp false [5,18] [46] 0 1 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2076,(zp false [5,20,51] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u72 72) u78 78)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [11,26,35] [] 0 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1355 u92 92),(zp false [20,39] [40] 1 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,20,24] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(R u96 (zu 63 1 [62,59,31] (by decide)) 96)⟩,⟨⟨Z354,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z354,Z354⟩,⟨(R u96 Z1605 96),(zp false [3,5,20] [] 0 0 (by decide)),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 41 1 (by decide))⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [35,37,38] [] 0 0 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1970,(zp false [3,53,63] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨(R u56 (R Z2862 u24 24) 56),(zp false [20,30,33] [] 0 0 (by decide)),(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨(R Z1068 u29 29),(zp false [5,54] [46] 0 1 (by decide)),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2200,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z2200,Z2200⟩,⟨(R Z3101 u92 92),(zp false [29,33,54] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩,(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨(R Z164 u20 20),(zp true [11,59,62] [] 0 0 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1423,(zp false [24,57] [40] 1 0 (by decide)),Z1423,Z1423⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 3 5 (by decide))⟩,⟨⟨Z469,(zp true [14,38,61] [] 0 0 (by decide)),Z469,Z469⟩,⟨Z1756,(zp false [3,9,39] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.2.2.1.2.1,(zp false [18,20,33] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 51 0 (by decide))⟩,⟨⟨(R Z775 u80 80),(zp false [3,5] [40] 1 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1992,(zp false [5,9,57] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨Z2959,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z2959,Z2959⟩,(R (zp true [22,62] [16] 1 0 (by decide)) u87 87)⟩,⟨⟨Z1162,(zp false [6,54] [46] 0 1 (by decide)),Z1162,Z1162⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,33,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3171,(zp false [29,54,63] [] 0 0 (by decide)),Z3171,Z3171⟩,(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1309,(zp false [17,39] [40] 1 0 (by decide)),Z1309,Z1309⟩,⟨bk107.2.1.2.1.1,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3208,(zp false [39,57,63] [] 0 0 (by decide)),Z3208,Z3208⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u93 Z1509 93),(zp false [29,53] [46] 0 1 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R Z511 u78 78),(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1851,(zp false [3,20,57] [] 0 0 (by decide)),Z1851,Z1851⟩,⟨(R (R Z2783 u86 86) u120 120),(zp false [18,33,53] [] 0 0 (by decide)),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,(zb 59 2 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp false [3,39] [46] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z2049,(zp false [5,18,39] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2996,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z2996,Z2996⟩,(R (zp true [7,11,38] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [11,14,38] [] 0 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1325,(zp false [18,51] [46] 0 1 (by decide)),Z1325,Z1325⟩,⟨bk109.1.2.2.1.1,(zp false [9,17,20] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨Z309,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z309,Z309⟩,⟨(R u93 Z1552 93),(zp false [51,63] [40] 1 0 (by decide)),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 30 3 (by decide))⟩,⟨⟨Z593,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z593,Z593⟩,⟨Z1889,(zp false [3,30,53] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R (R Z2838 u87 87) u120 120),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(R (zp true [7,11] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨(R Z988 u87 87),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3047,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3047,Z3047⟩,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u72 72) u78 78)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,26,62] [] 0 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1362,(zp false [20,53] [46] 0 1 (by decide)),Z1362,Z1362⟩,⟨bk109.2.1.2.2.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 0 1 (by decide))⟩,⟨⟨Z360,(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),Z360,Z360⟩,⟨(R u93 Z1614 93),(zp false [3,5,33] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u56 Z2645 56),(zp false [17,39,53] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(zb 41 5 (by decide))⟩,⟨⟨(R u16 Z685 16),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1979,(zp false [5,6,20] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨Z2893,(zp false [20,30,54] [] 0 0 (by decide)),Z2893,Z2893⟩,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨(R u22 Z1101 22),(zp false [6,17] [40] 1 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2204,(zp false [5,29,51] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z3105,(zp false [29,39,53] [] 0 0 (by decide)),Z3105,Z3105⟩,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1437 u20 20),(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨bk113.1.1.1.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z478,(zp true [14,41,61] [] 0 0 (by decide)),Z478,Z478⟩,⟨Z1772,(zp false [3,17,29] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.2.1.1.1,(zp false [18,20,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 51 5 (by decide))⟩,⟨⟨(R u16 Z781 16),(zp false [3,9] [46] 0 1 (by decide)),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1996,(zp false [5,17,24] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2972,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2972,Z2972⟩,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112)⟩,⟨⟨Z1166,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1166,Z1166⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,39,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3180,(zp false [30,33,57] [] 0 0 (by decide)),Z3180,Z3180⟩,(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1313,(zp false [17,54] [46] 0 1 (by decide)),Z1313,Z1313⟩,⟨bk45.1.2.2.2.1,(zp false [6,20,54] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3232,(zp false [51,57,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z251,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z251,Z251⟩,⟨(R u93 Z1515 93),(zp false [29,63] [40] 1 0 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1869,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1869,Z1869⟩,⟨Z2787,(zp false [18,53,57] [] 0 0 (by decide)),Z2787,Z2787⟩,(m.conC 1 (by decide))⟩,⟨⟨(R u84 Z924 84),(zp false [3,53] [40] 1 0 (by decide)),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u56 Z2057 56),(zp false [5,18,57] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩,(R (zp true [7,11,61] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [11,14,62] [] 0 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1341,(zp false [20,24] [40] 1 0 (by decide)),Z1341,Z1341⟩,⟨bk109.2.1.2.1.1,(zp false [9,17,30] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z323,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z323,Z323⟩,⟨Z1590,(zp false [53,63] [46] 0 1 (by decide)),Z1590,Z1590⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,29,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨(R Z615 u92 92),(zp true [26,35,37] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨bk109.1.1.2.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u56 Z2843 56),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R (R (zp true [7,22] [32] 0 1 (by decide)) u72 72) u87 87)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(zp false [5,30] [46] 0 1 (by decide)),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3067,(zp false [29,30,51] [] 0 0 (by decide)),Z3067,Z3067⟩,(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [11,37,61] [] 0 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1383,(zp false [20,63] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,24,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u16 Z368 16),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),(zp false [3,5,57] [] 0 0 (by decide)),(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨(R u84 Z2664 84),(zp false [17,51,57] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩,(zb 47 1 (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1983,(zp false [5,6,53] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(zp true [14,25] [16] 1 0 (by decide))⟩,⟨⟨(R u22 Z1105 22),(zp false [6,20] [46] 0 1 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,30,33] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk109.2.2.2.1.1,(zp false [29,51,53] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1494 93),(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,39,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 13 2 (by decide))⟩,⟨⟨Z488,(zp true [14,59,61] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1780,(zp false [3,18,20] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 55 1 (by decide))⟩,⟨⟨(R u16 Z788 16),(zp false [3,20] [46] 0 1 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z2020,(zp false [5,17,33] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2979,(zp false [24,29,54] [] 0 0 (by decide)),Z2979,Z2979⟩,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112)⟩,⟨⟨Z1258,(zp false [9,53] [40] 1 0 (by decide)),Z1258,Z1258⟩,⟨(R u107 Z2241 107),(zp false [5,53,54] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3186,(zp false [30,51,53] [] 0 0 (by decide)),Z3186,Z3186⟩,(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
