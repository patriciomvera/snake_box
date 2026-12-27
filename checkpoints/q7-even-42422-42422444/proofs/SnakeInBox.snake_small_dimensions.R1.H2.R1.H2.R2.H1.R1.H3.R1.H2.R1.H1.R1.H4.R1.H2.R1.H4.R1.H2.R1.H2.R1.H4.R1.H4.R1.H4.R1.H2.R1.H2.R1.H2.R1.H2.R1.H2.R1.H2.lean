import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s24331 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 9371873831031705026614) (lf 1155209) (lf 1155209)) (node (lf 131403384938639) (lf 8781343808202534502408) (lf 131403384938639) (lf 131403384938639)) (lf 5436465169) (lf 1153061708313116862)) (node (node (lf 82209907429036952849055752) (lf 9298276023513268551766) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 6272586617472006963214) (lf 1531963) (lf 1531963)) (lf 1794139) (lf 3424597)) (node (node (lf 86322065875085) (lf 141296774578190) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 1044926379994693654) (lf 46734412161093) (lf 46734412161093)) (lf 1810593) (lf 9371765730346996776988)) (node (node (lf 128105521160359) (lf 141298653626410) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388921925) (lf 93469628776486) (lf 44535388921925) (lf 44535388921925)) (lf 132507192107241) (lf 7822230229749414133804))) (node (node (node (lf 21991843299337) (lf 9150566947541339553850) (lf 21991843299337) (lf 21991843299337)) (node (lf 7583703057) (lf 9127772168) (lf 7583703057) (lf 7583703057)) (lf 16174948497) (lf 3440913)) (node (node (lf 46731190542357) (lf 1157502079175065608) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 129751902421006) (lf 4094009373) (lf 4094009373)) (lf 6241820749) (lf 3506545)) (node (node (lf 270367) (lf 141298384551958) (lf 270367) (lf 270367)) (node (lf 118211393167559) (lf 7231862351899992031258) (lf 118211393167559) (lf 118211393167559)) (lf 136905372803241) (lf 6641602578033813061672)) (node (node (lf 102266259734699) (lf 2105462) (lf 102266259734699) (lf 102266259734699)) (node (lf 130306960629963) (lf 129753781469226) (lf 130306960629963) (lf 130306960629963)) (lf 65978550091828) (lf 9371873825534146887724))) (node (node (node (lf 41784394776589) (lf 9371909869724328706120) (lf 41784394776589) (lf 41784394776589)) (node (lf 103366442524836) (lf 1062926485121318924) (lf 103366442524836) (lf 103366442524836)) (lf 14295802005) (lf 3522845)) (node (node (lf 3691241495) (lf 666609719321985036) (lf 3691241495) (lf 3691241495)) (node (lf 8523341883) (lf 8707601874500905631764) (lf 8523341883) (lf 8523341883)) (lf 6376087639) (lf 6862963493724590800912)) (node (node (lf 98967590600869) (lf 909811795781828634) (lf 98967590600869) (lf 98967590600869)) (node (lf 99135164195684672269221896) (lf 10335715354) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 139104396091597) (lf 9371783751342576058408)) (node (node (lf 103915460059301) (lf 1157555959674814538) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197556295) (lf 111063962566726) (lf 61028197556295) (lf 61028197556295)) (lf 113643749955257345633878072) (lf 9371873826633658515502))) (node (node (node (lf 113810124972175) (lf 9372081008709192351820) (lf 113810124972175) (lf 113810124972175)) (node (lf 12752183462) (lf 7305676342096147333132) (lf 12752183462) (lf 12752183462)) (lf 5973401625) (lf 3440961)) (node (node (lf 3959660571) (lf 1157555955514064908) (lf 3959660571) (lf 3959660571)) (node (lf 96718788214909369626001440) (lf 9933062164) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 17114587295) (lf 7379481339386699038744)) (node (node (lf 57727112241189) (lf 17248337958) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 7305658340891777351716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203907735727) (lf 9298239969427482083368)) (node (node (lf 61027123585067) (lf 76974940848136) (lf 61027123585067) (lf 61027123585067)) (node (lf 131406606491851) (lf 15838642284) (lf 131406606491851) (lf 131406606491851)) (lf 68727329366077) (lf 9298113875234985246772)))) (node (node (node (node (lf 1220749) (lf 9150666024534118629430) (lf 1220749) (lf 1220749)) (node (lf 8781505959783715651726) (lf 8560036922513145774088) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 7583965257) (lf 1056889)) (node (node (lf 7674566190327676371080) (lf 9298239996915272777818) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103916399583387) (lf 7453178238191565750286) (lf 103916399583387) (lf 103916399583387)) (lf 12765570287955624935450) (lf 3375457)) (node (node (lf 8117414157133615890572) (lf 765700457271476244) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5637767237) (lf 13288128534) (lf 5637767237) (lf 5637767237)) (lf 1712289) (lf 6420241643651337650206)) (node (node (lf 128105521160329) (lf 13154394180) (lf 128105521160329) (lf 128105521160329)) (node (lf 42336231399437) (lf 107763280150566) (lf 42336231399437) (lf 42336231399437)) (lf 132507057856721) (lf 9150395803058917769260))) (node (node (node (lf 13490069641) (lf 9372062984415078187066) (lf 13490069641) (lf 13490069641)) (node (lf 16174686383) (lf 78074720927756) (lf 16174686383) (lf 16174686383)) (lf 14631485652) (lf 3358995)) (node (node (lf 12147957909) (lf 141296371154952) (lf 12147957909) (lf 12147957909)) (node (lf 12685107373) (lf 8560181040999756775438) (lf 12685107373) (lf 12685107373)) (lf 6241755165) (lf 3424633)) (node (node (lf 1319071) (lf 2105366) (lf 1319071) (lf 1319071)) (node (lf 14362935495) (lf 93468823470106) (lf 14362935495) (lf 14362935495)) (lf 131957033337000) (lf 8855220874082240544808)) (node (node (lf 1417261) (lf 1157554859760517188) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 7453367404769078444074) (lf 130306960629901) (lf 130306960629901)) (lf 66528440148023) (lf 9372026947921477763116))) (node (node (node (lf 95118293082253) (lf 9371927884122838220872) (lf 95118293082253) (lf 95118293082253)) (node (lf 846777897163456660) (lf 7231817308207136849932) (lf 846777897163456660) (lf 846777897163456660)) (lf 65426915254295) (lf 3473695)) (node (node (lf 13745439023113) (lf 1157515273583230988) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325111) (lf 8707610881700160389140) (lf 12819325111) (lf 12819325111)) (lf 8523604055) (lf 9297969740255699828752)) (node (node (lf 3624206375) (lf 1157518573728776228) (lf 3624206375) (lf 3624206375)) (node (lf 119310502125765) (lf 8707745992987516633114) (lf 119310502125765) (lf 119310502125765)) (lf 131957301805228) (lf 8043681228427855724584)) (node (node (lf 130303739125901) (lf 1157555961688080488) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556239) (lf 13288505414) (lf 61028197556239) (lf 61028197556239)) (lf 1153058409375531192) (lf 9372080992216517935150))) (node (node (node (lf 113260302041231) (lf 9371909873022863589454) (lf 113260302041231) (lf 113260302041231)) (node (lf 8120639541) (lf 111060070252556) (lf 8120639541) (lf 8120639541)) (lf 5973286937) (lf 3547567)) (node (node (lf 120409073885339) (lf 141296773808142) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564833) (lf 8707745989688981749780) (lf 1564833) (lf 1564833)) (lf 761937) (lf 9371765728147973521432)) (node (node (lf 57727649128485) (lf 1157552658723962918) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 7305676355290286866468) (lf 1663051) (lf 1663051)) (lf 139654084812974) (lf 9372080988917983051816)) (node (node (lf 97318524510375) (lf 7231763262812585050120) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439662223) (lf 966772) (lf 122609439662223) (lf 122609439662223)) (lf 140754468831420) (lf 9372080995515052818484)))) (node (node (node (node (lf 1613973) (lf 9372080996614564446262) (lf 1613973) (lf 1613973)) (node (lf 3288719401) (lf 7453250292487068925960) (lf 3288719401) (lf 3288719401)) (lf 14027448521) (lf 2105593)) (node (node (lf 188437) (lf 9298276037806919712880) (lf 188437) (lf 188437)) (node (lf 103366643761306) (lf 90169483231246) (lf 103366643761306) (lf 103366643761306)) (lf 14967070923) (lf 3490145)) (node (node (lf 86441664369572614550798358) (lf 9933168660) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14295867589) (lf 15972810774) (lf 14295867589) (lf 14295867589)) (lf 66528037642281) (lf 6862999530218191224862)) (node (node (lf 8560118009301034107016) (lf 13557309514) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114947140) (lf 129753513033766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9445818464106941382832) (lf 7379535393577343860780))) (node (node (node (lf 110512261177481) (lf 9371864833728054919240) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653521) (lf 6124985642184786214924) (lf 11879653521) (lf 11879653521)) (lf 64327135043605) (lf 3424537)) (node (node (lf 117110136348821) (lf 1157532865501102088) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 747678904554274836) (lf 12685058205) (lf 12685058205)) (lf 16980353243) (lf 3416479)) (node (node (lf 1351717) (lf 141303216979990) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 8707628899397204787226) (lf 48933166964805) (lf 48933166964805)) (lf 68727060930637) (lf 8855256902879259574312)) (node (node (lf 59926403964965) (lf 1157536168196784198) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132620) (lf 8707755008982864412714) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 65978684325942) (lf 9371765740242601426990))) (node (node (node (lf 112711552966797) (lf 9372062992111659581512) (lf 112711552966797) (lf 112711552966797)) (node (lf 65425170161703) (lf 7305649320498383061004) (lf 65425170161703) (lf 65425170161703)) (lf 103367511432038939215052822) (lf 3522857)) (node (node (lf 828750302635262088) (lf 10805673996) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819292335) (lf 8781415872393642328084) (lf 12819292335) (lf 12819292335)) (lf 14967070927) (lf 9298239956233342550032)) (node (node (lf 100067236446375) (lf 1157536165915082788) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107668906183) (lf 8781695098869074690074) (lf 128107668906183) (lf 128107668906183)) (lf 69826572574799) (lf 9371864816135868874792)) (node (node (lf 8707655931444491223180) (lf 141303082811500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300615) (lf 130855440597066) (lf 114912858300615) (lf 114912858300615)) (lf 8389353531) (lf 9150485879449511854132))) (node (node (node (lf 1187857) (lf 9298276019115222040654) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 9396191244) (lf 12416639157) (lf 12416639157)) (lf 16711885015) (lf 3490121)) (node (node (lf 981886983952629915) (lf 9530515470) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 765696601867108374) (lf 2105533) (lf 2105533)) (lf 106390194915959185433296928) (lf 9372062965723380514840)) (node (node (lf 89464347826477860678582280) (lf 141298385207334) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6040436811) (lf 127554355527716) (lf 6040436811) (lf 6040436811)) (lf 1974385) (lf 8855220876281263800364)) (node (node (lf 131403519221927) (lf 7231790284410349322248) (lf 131403519221927) (lf 131403519221927)) (lf 8781587041621250719886) (lf 8523800687) (lf 8855337975369133785142)))) (node (node (node (node (lf 22541666230281) (lf 9298059835337991585850) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 127552476479496) (lf 3288702993) (lf 3288702993)) (lf 16174948557) (lf 3482023)) (node (node (lf 1220629) (lf 141298653020193) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 107761669537806) (lf 4094124061) (lf 4094124061)) (lf 1810525) (lf 3408241)) (node (node (lf 999887088878043278) (lf 1157555956050935828) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 47284235075655) (lf 127551268519958) (lf 47284235075655) (lf 47284235075655)) (lf 65978214719528) (lf 9150422816960100646942)) (node (node (lf 3087368235) (lf 17248911468) (lf 3087368235) (lf 3087368235)) (node (lf 130306155323595) (lf 107763548586026) (lf 130306155323595) (lf 130306155323595)) (lf 66528305913909) (lf 9298077842039919706156))) (node (node (node (lf 24740957921293) (lf 9150539933640156676168) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864357) (lf 7453151215494289850380) (lf 64325255864357) (lf 64325255864357)) (lf 14564368581) (lf 3391773)) (node (node (lf 3691192343) (lf 1157554855733985288) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 7231817312605183361044) (lf 1564735) (lf 1564735)) (lf 16980353229) (lf 3408255)) (node (node (lf 3490021413) (lf 10805788698) (lf 3490021413) (lf 3490021413)) (node (lf 57729259986953) (lf 111061009776666) (lf 57729259986953) (lf 57729259986953)) (lf 68177238007884) (lf 8043618178033072422952)) (node (node (lf 59926403915789) (lf 141300532674630) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139655) (lf 129755526299716) (lf 44535523139655) (lf 44535523139655)) (lf 66528440393817) (lf 9371846805035894243374))) (node (node (node (lf 43432789811215) (lf 9298239989218691383372) (lf 43432789811215) (lf 43432789811215)) (node (lf 104465954168998) (lf 8560036924712169029644) (lf 104465954168998) (lf 104465954168998)) (lf 1777753) (lf 3391797)) (node (node (lf 7969822190145161560200) (lf 1157532865769537548) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325167) (lf 111060607123476) (lf 17114325167) (lf 17114325167)) (lf 17114587351) (lf 7526983234382605828120)) (node (node (lf 1384489) (lf 141298250973220) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 84670315135002) (lf 128106595131529) (lf 128106595131529)) (lf 69276749652046) (lf 9150548923247225389096)) (node (node (lf 1433647) (lf 5460866824533992112136) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 130857453863016) (lf 114912858267791) (lf 114912858267791)) (lf 8322236474) (lf 8855364995867386429492))) (node (node (node (lf 44531361882121) (lf 9372026969911710318676) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622761) (lf 909804098462236684) (lf 12416622761) (lf 12416622761)) (lf 14564368537) (lf 3490125)) (node (node (lf 85835946946058649289785356) (lf 1157536164438687758) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105521) (lf 1062934181702746134) (lf 2105521) (lf 2105521)) (lf 2105567) (lf 6862999529118679597084)) (node (node (lf 92919941079177) (lf 1157536166317735978) (lf 92919941079177) (lf 92919941079177)) (node (lf 13826097355) (lf 11006820388) (lf 13826097355) (lf 13826097355)) (lf 111225898279995991999184944) (lf 6862999537914772619308)) (node (node (lf 131404458746027) (lf 6272586614173472079880) (lf 131404458746027) (lf 131404458746027)) (lf 1712209) (lf 115457138711701987074490430) (lf 7896134305132256542774))))) (node (node (node (node (node (lf 1220745) (lf 9371900852629469298742) (lf 1220745) (lf 1220745)) (node (lf 7010555477762724118670) (lf 90169080578056) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 5436448841) (lf 2105473)) (node (node (lf 79724190736521) (lf 9372062999808240975958) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124075) (lf 84671925010446) (lf 4094124075) (lf 4094124075)) (lf 6241869899) (lf 3539285)) (node (node (lf 121506572230805) (lf 141296774594574) (lf 121506572230805) (lf 121506572230805)) (node (lf 46184589230149) (lf 11408850966) (lf 46184589230149) (lf 46184589230149)) (lf 1777873) (lf 9371864809538799108124)) (node (node (lf 128104447402121) (lf 141298653642794) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162635) (lf 7231889380094826070054) (lf 59928820162635) (lf 59928820162635)) (lf 132507192107185) (lf 7896017206044386557996))) (node (node (node (lf 39585103085577) (lf 9150666026733141884986) (lf 39585103085577) (lf 39585103085577)) (node (lf 11879702701) (lf 8560172030501967134728) (lf 11879702701) (lf 11879702701)) (lf 14698602709) (lf 3457297)) (node (node (lf 46732801155093) (lf 1157503178686709768) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 130851414065166) (lf 8389107757) (lf 8389107757)) (lf 8389369941) (lf 3539313)) (node (node (lf 270365) (lf 270358) (lf 270365) (lf 270365)) (node (lf 117661570236615) (lf 8707601877799440515098) (lf 117661570236615) (lf 117661570236615)) (lf 132506789159081) (lf 8855211866882985787432)) (node (node (lf 11678351531) (lf 1157533969039278148) (lf 11678351531) (lf 11678351531)) (node (lf 130305886871693) (lf 130853293113386) (lf 130305886871693) (lf 130305886871693)) (lf 68177573347380) (lf 9150539918246993887276))) (node (node (node (lf 41784394874893) (lf 8855419050058031251528) (lf 41784394874893) (lf 41784394874893)) (node (lf 103366442524820) (lf 6051225687487578062860) (lf 103366442524820) (lf 103366442524820)) (lf 990910679573102740) (lf 3359007)) (node (node (lf 5838725143) (lf 1157506477490077708) (lf 5838725143) (lf 5838725143)) (node (lf 4228309039) (lf 91269397528596) (lf 4228309039) (lf 4228309039)) (lf 6376087631) (lf 7527046280379342618640)) (node (node (lf 1368103) (lf 141297579884570) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 10335731738) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132507057627309) (lf 7527172394363048755240)) (node (node (lf 95119232770189) (lf 141300801110090) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 127556637229126) (lf 43435743043599) (lf 43435743043599)) (lf 140754200363224) (lf 9150666020136072118318))) (node (node (node (lf 113811198713999) (lf 9150539936938691559502) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515577) (lf 7453250294686092181516) (lf 1515577) (lf 1515577)) (lf 8120901717) (lf 3473729)) (node (node (lf 50031738724379) (lf 141296640360460) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564861) (lf 9933078548) (lf 1564861) (lf 1564861)) (lf 778333) (lf 7600869289869380583448)) (node (node (lf 31338833174537) (lf 1157532867514368038) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262138234951729288) (lf 8560036937906308562980) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507191861423) (lf 9372026945722454507560)) (node (node (lf 61026049810447) (lf 5460875831733246869512) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439694991) (lf 15838658668) (lf 122609439694991) (lf 122609439694991)) (lf 114852675792886373586534460) (lf 9150548929844295155764)))) (node (node (node (node (lf 1351821) (lf 9372026953419035902006) (lf 1351821) (lf 1351821)) (node (lf 8781505959783715618958) (lf 8707610875103090622472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5436416017) (lf 1056881)) (node (node (lf 7674638256168252850316) (lf 9372026973210245202010) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015911211163) (lf 8559982882616152113166) (lf 105015911211163) (lf 105015911211163)) (lf 14832853195) (lf 3408225)) (node (node (lf 17044242358287) (lf 1157518572655034388) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747322053) (lf 13556596758) (lf 117111747322053) (lf 117111747322053)) (lf 9445732885817342951584) (lf 6641602572536254922782)) (node (node (lf 6789194545579406164104) (lf 17248583748) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59929625469003) (lf 108862791794726) (lf 59929625469003) (lf 59929625469003)) (lf 9445818464107210014928) (lf 9297969755648862617644))) (node (node (node (lf 13490266249) (lf 8855355999663247949896) (lf 13490266249) (lf 13490266249)) (node (lf 11879686313) (lf 7305550241306580729868) (lf 11879686313) (lf 11879686313)) (lf 1744981) (lf 3391763)) (node (node (lf 14295441557) (lf 1157516372826439688) (lf 14295441557) (lf 14295441557)) (node (lf 12685107357) (lf 8707754993589701623822) (lf 12685107357) (lf 12685107357)) (lf 8389369885) (lf 3449251)) (node (node (lf 1319069) (lf 127554154201110) (lf 1319069) (lf 1319069)) (node (lf 14362984647) (lf 7231889373497756303386) (lf 14362984647) (lf 14362984647)) (lf 136355079848104) (lf 9150368779262130241576)) (node (node (lf 26941055131685) (lf 1157555959272161348) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 8707746001783609655338) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826975031351) (lf 9298276000423524368428))) (node (node (node (lf 112710479126669) (lf 9298239987019668127816) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 8707556834106585333772) (lf 1499191) (lf 1499191)) (lf 65427317907527) (lf 3490079)) (node (node (lf 84628054252200188107210772) (lf 1157516373094875148) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325103) (lf 93468420816916) (lf 12819325103) (lf 12819325103)) (lf 8523604047) (lf 9371765723749927010320)) (node (node (lf 3624255527) (lf 17248321572) (lf 3624255527) (lf 3624255527)) (node (lf 128106595147973) (lf 8781532969282489057306) (lf 128106595147973) (lf 128106595147973)) (lf 138554371571884) (lf 8855337967672552390696)) (node (node (lf 130303739076749) (lf 141302814376040) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271330887) (lf 13288521798) (lf 61029271330887) (lf 61029271330887)) (lf 1153058409375531192) (lf 9371765743541136310324))) (node (node (node (lf 113261375783055) (lf 9150666037728258162766) (lf 113261375783055) (lf 113261375783055)) (node (lf 3825541145) (lf 127552744914956) (lf 3825541145) (lf 3825541145)) (lf 8120901657) (lf 3408201)) (node (node (lf 120409073901723) (lf 1157516373229092878) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 8781532965983954173972) (lf 2105535) (lf 2105535)) (lf 1056861) (lf 9371864807339775852568)) (node (node (lf 31338833158153) (lf 1157554857747251238) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033081294923) (lf 107763145932836) (lf 50033081294923) (lf 50033081294923)) (lf 131957436039342) (lf 6641611587432091074604)) (node (node (lf 97318524510351) (lf 8559928836122088685576) (lf 97318524510351) (lf 97318524510351)) (lf 131405532684431) (lf 140754468700348) (lf 7379535399074901999670)))) (node (node (node (node (lf 1613989) (lf 8043681238323460374586) (lf 1613989) (lf 1613989)) (node (lf 3288719377) (lf 107761266884616) (lf 3288719377) (lf 3288719377)) (lf 16174948559) (lf 2105585)) (node (node (lf 221205) (lf 9372063014101892137072) (lf 221205) (lf 221205)) (node (lf 104466155389082) (lf 7231862345302922264590) (lf 104466155389082) (lf 104466155389082)) (lf 14967070875) (lf 3514795)) (node (node (lf 86441664369572614550798350) (lf 1157536164841340948) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 116561924391109) (lf 950294) (lf 116561924391109) (lf 116561924391109)) (lf 62129453998121) (lf 8043591150937750011934)) (node (node (lf 1400875) (lf 13557047370) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 130853024677926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9445818463007429755056) (lf 7527172396562072010796))) (node (node (node (lf 110512261243017) (lf 8855365006862502707272) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686377) (lf 6272559594774731063308) (lf 16174686377) (lf 16174686377)) (lf 12544200349672429617172) (lf 3473689)) (node (node (lf 14295670933) (lf 1157533965012746248) (lf 14295670933) (lf 14295670933)) (node (lf 16980091061) (lf 9932292116) (lf 16980091061) (lf 16980091061)) (lf 14832804045) (lf 3506557)) (node (node (lf 29140078370853) (lf 17247928342) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 8781415875692177211418) (lf 57729259987013) (lf 57729259987013)) (lf 68727060930605) (lf 9150404808059149271080)) (node (node (lf 59926403964941) (lf 1157552660871446598) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 108864805060676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69277219209270) (lf 7600959373956556062766))) (node (node (node (lf 918828892453732493) (lf 9372081006510169096264) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65425170161687) (lf 6272640659568023879692) (lf 65425170161687) (lf 65425170161687)) (lf 14564384967) (lf 3391789)) (node (node (lf 972865490711117960) (lf 9396297740) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819292319) (lf 765693308298412052) (lf 12819292319) (lf 12819292319)) (lf 17114587355) (lf 9372026932528314974224)) (node (node (lf 11678318759) (lf 1157552658589745188) (lf 11678318759) (lf 11678318759)) (node (lf 119310502125705) (lf 1044919783864991770) (lf 119310502125705) (lf 119310502125705)) (lf 69826572574767) (lf 8855364989270316662824)) (node (node (lf 8707709976289488486540) (lf 141303082827884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967755) (lf 13556940874) (lf 131405666967755) (lf 131405666967755)) (lf 8523571259) (lf 9371846808334429126708))) (node (node (node (lf 9346855575561) (lf 9372062995410194464846) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 9396207628) (lf 12416639145) (lf 12416639145)) (lf 14564384921) (lf 3539273)) (node (node (lf 119859250954395) (lf 882794047180668942) (lf 119859250954395) (lf 119859250954395)) (node (lf 1515697) (lf 10334978070) (lf 1515697) (lf 1515697)) (lf 1827037) (lf 9372080980121890029592)) (node (node (lf 89464347826477860678565896) (lf 17248370730) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120410416455883) (lf 129753378816036) (lf 120410416455883) (lf 120410416455883)) (lf 62129856946281) (lf 9297942734051098345516)) (node (node (lf 105015105904807) (lf 7453151213295266594824) (lf 105015105904807) (lf 105015105904807)) (lf 8781650092566125297806) (lf 8523800671) (lf 9150485880549023481910)))) (node (node (node (node (lf 40133852274697) (lf 9371846811632964010042) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703085) (lf 129751499767816) (lf 7583703085) (lf 7583703085)) (lf 14027432081) (lf 3514795)) (node (node (lf 3557007381) (lf 141302814277665) (lf 3557007381) (lf 3557007381)) (node (lf 4094074925) (lf 108861181181966) (lf 4094074925) (lf 4094074925)) (lf 6241869909) (lf 3441009)) (node (node (lf 999903581619609754) (lf 141297177231380) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5235081287) (lf 129750291808278) (lf 5235081287) (lf 5235081287)) (lf 61579698176040) (lf 7600959365160463040542)) (node (node (lf 3892674603) (lf 17248927854) (lf 3892674603) (lf 3892674603)) (node (lf 121509793849541) (lf 108863060230186) (lf 121509793849541) (lf 121509793849541)) (lf 68727329169461) (lf 9371864818334892130348))) (node (node (node (lf 42333143965709) (lf 9371900862525073948744) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987297813) (lf 8707529812508821061644) (lf 64324987297813) (lf 64324987297813)) (lf 14564368533) (lf 3440925)) (node (node (lf 5838675991) (lf 1157555955245629448) (lf 5838675991) (lf 5838675991)) (node (lf 4228341815) (lf 7453178241490100633620) (lf 4228341815) (lf 4228341815)) (lf 14832738461) (lf 3506559)) (node (node (lf 99517413531813) (lf 10335821850) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745221) (lf 127553684439066) (lf 57730333745221) (lf 57730333745221)) (lf 68177238007852) (lf 8855274917277769089064)) (node (node (lf 90673421238059478307602444) (lf 141300532691014) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523139599) (lf 130855037943876) (lf 44535523139599) (lf 44535523139599)) (lf 66528306077785) (lf 8855364992568851546158))) (node (node (node (lf 43433863553039) (lf 9372026965513663807564) (lf 43433863553039) (lf 43433863553039)) (node (lf 12752191671) (lf 8707610877302113878028) (lf 12752191671) (lf 12752191671)) (lf 5973401685) (lf 3424565)) (node (node (lf 1269787) (lf 1157533965281181708) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 127553281785876) (lf 17114325151) (lf 17114325151)) (lf 14967038111) (lf 7600770210677578252312)) (node (node (lf 26940786663461) (lf 141298250989604) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 6272640672762163413028) (lf 128107668906121) (lf 128107668906121)) (lf 69276749652014) (lf 9150566937645734903848)) (node (node (lf 61026184060971) (lf 5682227753418909384712) (lf 61026184060971) (lf 61026184060971)) (node (lf 122609439695047) (lf 15570206824) (lf 122609439695047) (lf 122609439695047)) (lf 8456454202) (lf 9150512901047276126260))) (node (node (node (lf 82209907356971112272592904) (lf 9372081013107238862932) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416524441) (lf 81373390077966) (lf 12416524441) (lf 12416524441)) (lf 16711885001) (lf 3539277)) (node (node (lf 85837127663781805736280084) (lf 1157552657113350158) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105505) (lf 84670180179990) (lf 2105505) (lf 2105505)) (lf 1810649) (lf 8043591149838238384156)) (node (node (lf 128104447402149) (lf 1157552658992398378) (lf 128104447402149) (lf 128104447402149)) (node (lf 14631403723) (lf 7453376408669798318116) (lf 14631403723) (lf 14631403723)) (lf 111225898279995991998988336) (lf 7379508371979579588652)) (node (node (lf 131403384971407) (lf 84671522357256) (lf 131403384971407) (lf 131403384971407)) (lf 5436465229) (lf 140754603065566) (lf 8043708257722201391158))))) (node (node (node (node (node (lf 1351817) (lf 9371909859828724056118) (lf 1351817) (lf 1351817)) (node (lf 8781505959783715651750) (lf 6272640657369000624136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7583965261) (lf 1056895)) (node (node (lf 114908697059465) (lf 9372081014206750490710) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228341803) (lf 7231817309306648477710) (lf 4228341803) (lf 4228341803)) (lf 6376087627) (lf 3424599)) (node (node (lf 121506572230797) (lf 747686058761961492) (lf 121506572230797) (lf 121506572230797)) (node (lf 5100863557) (lf 93466273333270) (lf 5100863557) (lf 5100863557)) (lf 2105561) (lf 9372026939125384740892)) (node (node (lf 128104984289445) (lf 13153894433) (lf 128104984289445) (lf 128104984289445)) (node (lf 51132458688581) (lf 8707628905994274553894) (lf 51132458688581) (lf 51132458688581)) (lf 132507192074449) (lf 8043591158634331406380))) (node (node (node (lf 39585103151113) (lf 9298239979323086733370) (lf 39585103151113) (lf 39585103151113)) (node (lf 11879702697) (lf 5460875833932270125068) (lf 11879702697) (lf 11879702697)) (lf 1794261) (lf 3490065)) (node (node (lf 46732801187861) (lf 666607520298729480) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 9530408974) (lf 8389107741) (lf 8389107741)) (lf 6241820701) (lf 3375481)) (node (node (lf 270361) (lf 1318934) (lf 270361) (lf 270361)) (node (lf 117661570236615) (lf 6272640667264605274138) (lf 117661570236615) (lf 117661570236615)) (lf 136355549880520) (lf 7379481348182792060968)) (node (node (lf 12483657899) (lf 1157536168062566468) (lf 12483657899) (lf 12483657899)) (node (lf 130306960629957) (lf 11409457194) (lf 130306960629957) (lf 130306960629957)) (lf 69827109511255) (lf 9298113870836938735660))) (node (node (node (lf 11611021453) (lf 9150566955237920948296) (lf 11611021453) (lf 11611021453)) (node (lf 101167217803412) (lf 6272586616372495335436) (lf 101167217803412) (lf 101167217803412)) (lf 1761367) (lf 3408159)) (node (node (lf 5838921751) (lf 141296639590412) (lf 5838921751) (lf 5838921751)) (node (lf 8523341871) (lf 7305658332095684329492) (lf 8523341871) (lf 8523341871)) (lf 6376087583) (lf 9297933711458680799248)) (node (node (lf 30239724216359) (lf 141297579900954) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 7305793443383040573466) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 138554573168844) (lf 7600959370658021179432)) (node (node (lf 130303739125925) (lf 141300801126474) (lf 130303739125925) (lf 130303739125925)) (node (lf 61029271330891) (lf 129755660517446) (lf 61029271330891) (lf 61029271330891)) (lf 140754200363192) (lf 9298239972726016966702))) (node (node (node (lf 113811198828687) (lf 9298113889528636407886) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655849) (lf 107761535320076) (lf 3825655849) (lf 3825655849)) (lf 5973385241) (lf 3506497)) (node (node (lf 50031738740763) (lf 141296640376844) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 7453367392674450538516) (lf 1564857) (lf 1564857)) (lf 1056863) (lf 9371756720948718764056)) (node (node (lf 57727112241161) (lf 1157533967026012198) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 8707610890496253411364) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203773255855) (lf 9298275998224501112872)) (node (node (lf 61026049777679) (lf 5682236760618164142088) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 15972860014) (lf 131405532717199) (lf 131405532717199)) (lf 139104127525053) (lf 9372026952319524274228)))) (node (node (node (node (lf 1613965) (lf 9298276005921082507318) (lf 1613965) (lf 1613965)) (node (lf 8781505959233624260750) (lf 93467615510536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7583965201) (lf 2105599)) (node (node (lf 7674638256168252850312) (lf 9298276025712291807322) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 104466222637226) (lf 8707556835206096961550) (lf 104466222637226) (lf 104466222637226)) (lf 14832853147) (lf 3440993)) (node (node (lf 52228882915343) (lf 9932382228) (lf 52228882915343) (lf 52228882915343)) (node (lf 13758963909) (lf 15570108438) (lf 13758963909) (lf 13758963909)) (lf 1908841) (lf 7600833264370896437278)) (node (node (lf 8560118009301034123428) (lf 17248600134) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551710733) (lf 111061815083046) (lf 59928551710733) (lf 59928551710733)) (lf 9445818464107210014896) (lf 9371756731943835041836))) (node (node (node (lf 92919001391241) (lf 9150503904843137646664) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686289) (lf 5682263784414951669772) (lf 11879686289) (lf 11879686289)) (lf 64327403610181) (lf 3522835)) (node (node (lf 117110136316053) (lf 1157518571849728008) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091067) (lf 8781541969884674048014) (lf 16980091067) (lf 16980091067)) (lf 14832853205) (lf 3473785)) (node (node (lf 1319065) (lf 141302814277654) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 7305676349792728727578) (lf 1646665) (lf 1646665)) (lf 1117024664621220008) (lf 9371729708147047514152)) (node (node (lf 33538124898341) (lf 141300398456900) (lf 33538124898341) (lf 33538124898341)) (node (lf 8117504253868195217548) (lf 8781532978078582079530) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69277286588502) (lf 9372080991117006307372))) (node (node (node (lf 112711552868493) (lf 9372026963314640552008) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508519) (lf 6125057699778824273932) (lf 65424767508519) (lf 65424767508519)) (lf 65427317907479) (lf 3522847)) (node (node (lf 84628054252200188107210760) (lf 1157518572118163468) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325087) (lf 7231889370199221420052) (lf 12819325087) (lf 12819325087)) (lf 8523603999) (lf 9371864802941729341456)) (node (node (lf 100617059377319) (lf 1157532867380150308) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 882790197145141274) (lf 110514274869385) (lf 110514274869385)) (lf 1135039063399170220) (lf 9298059825442386935848)) (node (node (lf 6936768500368374268044) (lf 141302814392424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028197523471) (lf 127556905664586) (lf 61028197523471) (lf 61028197523471)) (lf 8523849819) (lf 8043618184630142189620))) (node (node (node (lf 927837191354318991) (lf 9298239990318203011150) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639529) (lf 129751768203276) (lf 8120639529) (lf 8120639529)) (lf 14564384981) (lf 3424585)) (node (node (lf 102265185861787) (lf 1157518572252381198) (lf 102265185861787) (lf 102265185861787)) (node (lf 1548473) (lf 882786898744475668) (lf 1548473) (lf 1548473)) (lf 729169) (lf 9371873814539030609944)) (node (node (lf 57728185999397) (lf 1157555957258895398) (lf 57728185999397) (lf 57728185999397)) (node (lf 5235114059) (lf 108862657576996) (lf 5235114059) (lf 5235114059)) (lf 1144046262788145326) (lf 7527055302971760164908)) (node (node (lf 131403519221931) (lf 6124985639985762959368) (lf 131403519221931) (lf 131403519221931)) (lf 8781650092566125297862) (lf 1153060608667254972) (lf 7896044233139708969014)))) (node (node (node (node (lf 882795696851353736) (lf 8855337977568157040698) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 7583703087) (lf 108860778528776) (lf 7583703087) (lf 7583703087)) (lf 14027448465) (lf 3416479)) (node (node (lf 221207) (lf 9372081028500401651824) (lf 221207) (lf 221207)) (node (lf 1548349) (lf 91268994875406) (lf 1548349) (lf 1548349)) (lf 14698504347) (lf 3539297)) (node (node (lf 105014032031887) (lf 1157552657516003348) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 966678) (lf 1630279) (lf 1630279)) (lf 66527500509225) (lf 7527091324072197799966)) (node (node (lf 32438747504683) (lf 17248632906) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114897932) (lf 11141021734) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727597867093) (lf 7600977387255553949740))) (node (node (node (lf 900812294652559497) (lf 9150512912042392404040) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686353) (lf 81373255860236) (lf 16174686353) (lf 16174686353)) (lf 12544308438262711230484) (lf 3490073)) (node (node (lf 954862087519273109) (lf 1157536164036034568) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16980091053) (lf 6125012668180596998164) (lf 16980091053) (lf 16980091053)) (lf 16980353237) (lf 3359103)) (node (node (lf 2953117733) (lf 17247944726) (lf 2953117733) (lf 2953117733)) (node (lf 40136939708425) (lf 107762474844186) (lf 40136939708425) (lf 40136939708425)) (lf 62129722466349) (lf 9371765736944066543656)) (node (node (lf 59926672416805) (lf 1157554859894734918) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898083468) (lf 111063828348996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2039929) (lf 8855337970971087274030))) (node (node (node (lf 1171471) (lf 8855365009061525962828) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 91268860657676) (lf 65424633159703) (lf 65424633159703)) (lf 14967038151) (lf 3506477)) (node (node (lf 972878685320454292) (lf 882794047046451212) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 17114325175) (lf 107762072190996) (lf 17114325175) (lf 17114325175)) (lf 14967070879) (lf 9372062961325334003728)) (node (node (lf 12215189671) (lf 1157554857613033508) (lf 12215189671) (lf 12215189671)) (node (lf 128106595147913) (lf 8781713113267584204826) (lf 128106595147913) (lf 128106595147913)) (lf 62129856700463) (lf 9150512894450206359592)) (node (node (lf 8707709974640019669132) (lf 141303217029230) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300559) (lf 13556957258) (lf 114912858300559) (lf 114912858300559)) (lf 8456732762) (lf 9371864822732938641460))) (node (node (node (lf 26939175854093) (lf 9372081009808703979598) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639129) (lf 8707754992490189996044) (lf 12416639129) (lf 12416639129)) (lf 14564368585) (lf 3391821)) (node (node (lf 119859250970779) (lf 1157532865903755278) (lf 119859250970779) (lf 119859250970779)) (node (lf 1515681) (lf 882790193923571734) (lf 1515681) (lf 1515681)) (lf 1827033) (lf 6641539521041959993372)) (node (node (lf 97318121824421) (lf 1157532867782803498) (lf 97318121824421) (lf 97318121824421)) (node (lf 119860593524939) (lf 130852890460196) (lf 119860593524939) (lf 119860593524939)) (lf 62129856913457) (lf 9371729710346070769708)) (node (node (lf 96218744414351) (lf 693629111150755848) (lf 96218744414351) (lf 96218744414351)) (lf 8781650092566125265038) (lf 8523800639) (lf 9371846809433940754486)))) (node (node (node (node (lf 40134926016521) (lf 8855364999165921312826) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670225) (lf 130851011411976) (lf 3288670225) (lf 3288670225)) (lf 16174948553) (lf 3547567)) (node (node (lf 5704491029) (lf 141303082745889) (lf 5704491029) (lf 5704491029)) (node (lf 4094074909) (lf 111060204470286) (lf 4094074909) (lf 4094074909)) (lf 6241869901) (lf 3457393)) (node (node (lf 8191210140627843104910) (lf 141297177247764) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5771952199) (lf 6272631660065350516762) (lf 5771952199) (lf 5771952199)) (lf 65977744687144) (lf 9372026940224896368670)) (node (node (lf 3892690987) (lf 950305) (lf 3892690987) (lf 3892690987)) (node (lf 130305886871749) (lf 111062083518506) (lf 130305886871749) (lf 130305886871749)) (lf 68177774944340) (lf 8855364991469339918380))) (node (node (node (lf 42334217707533) (lf 8855401035659521736776) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716799950966136852) (lf 747674506507763724) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 14832804037) (lf 3473693)) (node (node (lf 47830836387863) (lf 141296371925000) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 8707556838504631844884) (lf 4228341807) (lf 4228341807)) (lf 16980353181) (lf 9371630615761105649680)) (node (node (lf 11611218085) (lf 17248239642) (lf 11611218085) (lf 11611218085)) (node (lf 57729259970569) (lf 129752707727386) (lf 57729259970569) (lf 57729259970569)) (lf 61579966644268) (lf 9150422822457658785832)) (node (node (lf 97318390292645) (lf 1157552661139882058) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 13154287684) (lf 44535523106831) (lf 44535523106831)) (lf 66528306077753) (lf 9150512897748741242926))) (node (node (node (lf 42884040736783) (lf 9298276018015710412876) (lf 42884040736783) (lf 42884040736783)) (node (lf 12349530278) (lf 93467883945996) (lf 12349530278) (lf 12349530278)) (lf 5973401673) (lf 3375425)) (node (node (lf 32437673631771) (lf 1157552656979132428) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 129752305074196) (lf 466993) (lf 466993)) (lf 17114587343) (lf 6641602569237720039448)) (node (node (lf 31338833174565) (lf 765703206922960934) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 91270471270436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 61580100878382) (lf 9298140890235679752232)) (node (node (lf 25841409253391) (lf 6124949611188743929864) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 15570223208) (lf 131405532717255) (lf 131405532717255)) (lf 2072701) (lf 9298086853637220974644))) (node (node (node (lf 82209907429036952849072140) (lf 9150666042126304673878) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 7231790287708884205582) (lf 16711622825) (lf 16711622825)) (lf 14564270233) (lf 3359055)) (node (node (lf 85837127663781805736280076) (lf 1157554856136638478) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9445588753034933305504) (lf 11006148630) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1810641) (lf 9150395794262824747036)) (node (node (lf 128104984289447) (lf 1157554858015686698) (lf 128104984289447) (lf 128104984289447)) (node (lf 14631420107) (lf 8707755005684329529380) (lf 14631420107) (lf 14631420107)) (lf 111225898279995991730552880) (lf 7527082324569524437036)) (node (node (lf 105015105872015) (lf 7231817306008113594376) (lf 105015105872015) (lf 105015105872015)) (lf 5436465225) (lf 140754603065534) (lf 9150512902146787754038))))) (node (node (node (node (node (lf 1613961) (lf 9150566945342316298294) (lf 1613961) (lf 1613961)) (node (lf 8781442908838841073806) (lf 91268592222216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 5436448785) (lf 1056893)) (node (node (lf 6493974569610265067656) (lf 9150666044325327929434) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3959775259) (lf 7305604285601620901902) (lf 3959775259) (lf 3959775259)) (lf 6107521051) (lf 3359067)) (node (node (lf 8117414157133615939732) (lf 1157516373631746068) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5637734469) (lf 13153894422) (lf 5637734469) (lf 5637734469)) (lf 2105553) (lf 9372080982320913285148)) (node (node (lf 128104447385737) (lf 13154656324) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 8781415882289246978086) (lf 59928551710789) (lf 59928551710789)) (lf 132507192074417) (lf 8855247897879028072492))) (node (node (node (lf 11342585993) (lf 9298276008120105762874) (lf 11342585993) (lf 11342585993)) (node (lf 11879702673) (lf 5682236762817187397644) (lf 11879702673) (lf 11879702673)) (lf 1794263) (lf 3522833)) (node (node (lf 117108525703317) (lf 1157506477221642248) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107381) (lf 9530425358) (lf 12685107381) (lf 12685107381)) (lf 8389369933) (lf 3408249)) (node (node (lf 270353) (lf 1056790) (lf 270353) (lf 270353)) (node (lf 13826064583) (lf 91269800181786) (lf 13826064583) (lf 13826064583)) (lf 136355549880488) (lf 7527055300772736909352)) (node (node (lf 12483674283) (lf 1157552660737228868) (lf 12483674283) (lf 12483674283)) (node (lf 130305886822541) (lf 11409473578) (lf 130305886822541) (lf 130305886822541)) (lf 69827109511223) (lf 9150666019036560490540))) (node (node (node (lf 13758505101) (lf 9298140907827865796680) (lf 13758505101) (lf 13758505101)) (node (lf 103366241058964) (lf 84671790792716) (lf 103366241058964) (lf 103366241058964)) (lf 65426915254343) (lf 3440927)) (node (node (lf 47832447049751) (lf 738678858970333196) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 8560036929110215540756) (lf 8523341855) (lf 8523341855)) (lf 6376054863) (lf 9150395787665754980368)) (node (node (lf 3087335463) (lf 1157516374705487908) (lf 3087335463) (lf 3087335463)) (node (lf 114912455614661) (lf 8560172040397571784730) (lf 114912455614661) (lf 114912455614661)) (lf 138554573168812) (lf 7896107275837910876200)) (node (node (lf 130304812884139) (lf 1157554862176436328) (lf 130304812884139) (lf 130304812884139)) (node (lf 52232104534031) (lf 130855172161606) (lf 52232104534031) (lf 52232104534031)) (lf 140754200232120) (lf 9372062977818008420398))) (node (node (node (lf 95668115996815) (lf 9150548944137946316878) (lf 95668115996815) (lf 95668115996815)) (node (lf 8120639543) (lf 108861046964236) (lf 8120639543) (lf 8120639543)) (lf 8120901705) (lf 3522881)) (node (node (lf 6107389979) (lf 1157506477624295438) (lf 6107389979) (lf 6107389979)) (node (lf 1564849) (lf 8560172037099036901396) (lf 1564849) (lf 1564849)) (lf 761945) (lf 7527091320773662916632)) (node (node (lf 26940786647049) (lf 1157536166049300518) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 93469494558756) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139654084813006) (lf 9372062974519473537064)) (node (node (lf 91277957943850287122137102) (lf 78074452492296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491847) (lf 15972876398) (lf 131406606491847) (lf 131406606491847)) (lf 140754468831452) (lf 9372062981116543303732)))) (node (node (node (node (lf 1351829) (lf 9372062982216054931510) (lf 1351829) (lf 1351829)) (node (lf 3288719405) (lf 7231889363602151653384) (lf 3288719405) (lf 3288719405)) (lf 14027448525) (lf 2105597)) (node (node (lf 7674638256168252833928) (lf 9372063002007264231514) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104466222637210) (lf 8781343811501069385742) (lf 104466222637210) (lf 104466222637210)) (lf 121510733373595) (lf 3473761)) (node (node (lf 52231030431767) (lf 10805739540) (lf 52231030431767) (lf 52231030431767)) (node (lf 14295834821) (lf 15838576662) (lf 14295834821) (lf 14295834821)) (lf 66528037642313) (lf 6715398556030482104350)) (node (node (lf 8560118009301034123400) (lf 13556596769) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551661581) (lf 127554489745446) (lf 59928551661581) (lf 59928551661581)) (lf 9445818464107209818288) (lf 9371765739143089799212))) (node (node (node (lf 110511187435657) (lf 9298077857433082495048) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686381) (lf 6051198665889813790732) (lf 16174686381) (lf 16174686381)) (lf 64327672045637) (lf 3408153)) (node (node (lf 14295474325) (lf 17248092168) (lf 14295474325) (lf 14295474325)) (node (lf 12685058221) (lf 8707908115977032499214) (lf 12685058221) (lf 12685058221)) (lf 14832853197) (lf 3391869)) (node (node (lf 1319057) (lf 141303082745878) (lf 1319057) (lf 1319057)) (node (lf 44535120453701) (lf 8560054946807259938842) (lf 44535120453701) (lf 44535120453701)) (lf 1941613) (lf 7379517376979811090472)) (node (node (lf 24741897609229) (lf 141300398473284) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 882798993238163498) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69277286588470) (lf 7896026214343152943150))) (node (node (node (lf 13758734477) (lf 9298276015816687157320) (lf 13758734477) (lf 13758734477)) (node (lf 65424767508503) (lf 90169349013516) (lf 65424767508503) (lf 65424767508503)) (lf 65426780905495) (lf 3506473)) (node (node (lf 84628054252200188107194376) (lf 9395511308) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325179) (lf 8707628896098669903892) (lf 17114325179) (lf 17114325179)) (lf 14967070935) (lf 9371873810140984098832)) (node (node (lf 100067236446375) (lf 1157533966891794468) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107132035271) (lf 882790197279359002) (lf 128107132035271) (lf 128107132035271)) (lf 1957999) (lf 9371846801737359360040)) (node (node (lf 8707709976289488486564) (lf 1157555961956515948) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929432590) (lf 129755928952906) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523849787) (lf 7527172400960118521908))) (node (node (node (lf 113261375897743) (lf 9372026966613175435342) (lf 113261375897743) (lf 113261375897743)) (node (lf 8120639513) (lf 130851279847436) (lf 8120639513) (lf 8120639513)) (lf 14564384969) (lf 3457353)) (node (node (lf 119857371906203) (lf 9529729038) (lf 119857371906203) (lf 119857371906203)) (node (lf 1548465) (lf 747682203089190934) (lf 1548465) (lf 1548465)) (lf 1056857) (lf 9372026936926361485336)) (node (node (lf 57727112224777) (lf 141298385190950) (lf 57727112224777) (lf 57727112224777)) (node (lf 6040420427) (lf 111061680865316) (lf 6040420427) (lf 6040420427)) (lf 139654017433774) (lf 7600842279266732589100)) (node (node (lf 97318524477583) (lf 81372987424776) (lf 97318524477583) (lf 97318524477583)) (lf 8191291231262545068174) (lf 2089087) (lf 9150422830154240180278)))) (node (node (node (node (lf 1122313) (lf 9150485882748046737466) (lf 1122313) (lf 1122313)) (node (lf 3288703017) (lf 111059801817096) (lf 3288703017) (lf 3288703017)) (lf 14027432137) (lf 3449251)) (node (node (lf 150634838016020) (lf 9372081032898448162936) (lf 150634838016020) (lf 150634838016020)) (node (lf 4094124077) (lf 93468018163726) (lf 4094124077) (lf 4094124077)) (lf 999920078253801626) (lf 3375473)) (node (node (lf 122606218076303) (lf 1157554856539291668) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834058006599) (lf 1062977062656868374) (lf 47834058006599) (lf 47834058006599)) (lf 65978214719560) (lf 9371765731446508404766)) (node (node (lf 31888924573739) (lf 17248878696) (lf 31888924573739) (lf 31888924573739)) (node (lf 114912724082885) (lf 11141038118) (lf 114912724082885) (lf 114912724082885)) (lf 68727597867061) (lf 8855355984270085161004))) (node (node (node (lf 1155085) (lf 9371873840927309676616) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 7231790286609372577804) (lf 1482805) (lf 1482805)) (lf 102762974726248130400518164) (lf 3375389)) (node (node (lf 2080579607) (lf 1157552656710696968) (lf 2080579607) (lf 2080579607)) (node (lf 16980091037) (lf 84672327663636) (lf 16980091037) (lf 16980091037)) (lf 14832803997) (lf 3383707)) (node (node (lf 3489988645) (lf 10335035418) (lf 3489988645) (lf 3489988645)) (node (lf 44535120453641) (lf 108861986488346) (lf 44535120453641) (lf 44535120453641)) (lf 68726792233005) (lf 7379535391378320605224)) (node (node (lf 59927477723173) (lf 1157555959406379078) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 127556503011396) (lf 1695823) (lf 1695823)) (lf 66528440393833) (lf 9150485876150976970798))) (node (node (node (lf 25840603766799) (lf 9298086866831360507980) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465954168998) (lf 7231871351402665394188) (lf 104465954168998) (lf 104465954168998)) (lf 122060287959238) (lf 3359023)) (node (node (lf 972878685320454280) (lf 882782501436162060) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819226783) (lf 108861583835156) (lf 12819226783) (lf 12819226783)) (lf 14967038159) (lf 9372080975723843518480)) (node (node (lf 12215238823) (lf 1157555957124677668) (lf 12215238823) (lf 12215238823)) (node (lf 128107668906181) (lf 1062934182374506522) (lf 128107668906181) (lf 128107668906181)) (lf 69826438094895) (lf 8855401018067335692328)) (node (node (lf 8707709976289488437388) (lf 141303217045614) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967751) (lf 129757942218856) (lf 131405666967751) (lf 131405666967751)) (lf 8456732730) (lf 7822347327737772490804))) (node (node (node (lf 26939175837705) (lf 9150666041026793046100) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622839) (lf 909804098328018956) (lf 16711622839) (lf 16711622839)) (lf 16711885013) (lf 3457357)) (node (node (lf 1286173) (lf 1157533965415399438) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 1044919782924828694) (lf 2105529) (lf 2105529)) (lf 1827025) (lf 6641602571436743295004)) (node (node (lf 101716168335525) (lf 1157533967294447658) (lf 101716168335525) (lf 101716168335525)) (node (lf 119860593524939) (lf 11006804004) (lf 119860593524939) (lf 119860593524939)) (lf 111225898279995991999184976) (lf 6715425585324827770924)) (node (node (lf 131403384971431) (lf 9126985736) (lf 131403384971431) (lf 131403384971431)) (lf 8781650092016033906830) (lf 8523735135) (lf 9371864823832450269238)))) (node (node (node (node (lf 40134926082057) (lf 8855419042361449857082) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703081) (lf 9127755784) (lf 7583703081) (lf 7583703081)) (lf 14027399313) (lf 3408145)) (node (node (lf 29139004497941) (lf 17247928353) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107765) (lf 127552879132686) (lf 8389107765) (lf 8389107765)) (lf 6241869853) (lf 3482023)) (node (node (lf 999903581619609742) (lf 141298250317846) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5772001351) (lf 90170288537626) (lf 5772001351) (lf 5772001351)) (lf 136905372803273) (lf 9372080983420424912926)) (node (node (lf 102816082665643) (lf 2105460) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 127554758180906) (lf 112713566560397) (lf 112713566560397)) (lf 68177774944308) (lf 9298086849239174463532))) (node (node (node (lf 41783321034765) (lf 9150548940839411433544) (lf 41783321034765) (lf 41783321034765)) (node (lf 93091568025198314593222676) (lf 9395421196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14832803989) (lf 3490077)) (node (node (lf 47832447000599) (lf 141296371941384) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 90169885884436) (lf 4228341791) (lf 4228341791)) (lf 1826911) (lf 6641602564839673528336)) (node (node (lf 12148088997) (lf 891797397272313882) (lf 12148088997) (lf 12148088997)) (node (lf 99135754527527676485877828) (lf 130852219371546) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 68177036410924) (lf 9297996775047603634216)) (node (node (lf 130304007577771) (lf 1157554860163170378) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232104534087) (lf 13154304068) (lf 52232104534087) (lf 52232104534087)) (lf 113643749955258445145505848) (lf 9298086850338686091310))) (node (node (node (lf 96217938927759) (lf 9372062994310682837068) (lf 96217938927759) (lf 96217938927759)) (node (lf 104465954168998) (lf 7231889365801174908940) (lf 104465954168998) (lf 104465954168998)) (lf 8120901719) (lf 3408193)) (node (node (lf 50029859676187) (lf 1157554856002420748) (lf 50029859676187) (lf 50029859676187)) (node (lf 1056817) (lf 130851816718356) (lf 1056817) (lf 1056817)) (lf 14966972575) (lf 7822194189957278826520)) (node (node (lf 22542605918217) (lf 1157518573862993958) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 7231871364596804927524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 69276682272814) (lf 9371927866530652176424)) (node (node (lf 61026049810471) (lf 6272523563778688778248) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 130857722298476) (lf 113813078204559) (lf 113813078204559)) (lf 8389566573) (lf 9371873829932193398836))) (node (node (node (lf 82209907429036952849072136) (lf 9372026971011221946454) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 9529638926) (lf 16711622809) (lf 16711622809)) (lf 16711884953) (lf 3391829)) (node (node (lf 85837127663781805736230924) (lf 1157555955648282638) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 11140382742) (lf 1613893) (lf 1613893)) (lf 2105565) (lf 9297969746852769595420)) (node (node (lf 101716168335497) (lf 1157555957527330858) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 891802893958037540) (lf 1679437) (lf 1679437)) (lf 111225898279994892218925104) (lf 7600869300864496861228)) (node (node (lf 131404458746023) (lf 8707556831907562078216) (lf 131404458746023) (lf 131404458746023)) (lf 7583965263) (lf 140754602934462) (lf 9298086854736732602422))))))
set_option maxRecDepth 524288 in
private def p24331 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3126630860d0c26202c308880f0946183c408850509fe0bec17b878f0a6627442cb87cb015a110c00380d8900b02b462d4049806e1834309880b0c22203c2bc87f50a1e119c204860304de17043548617021a0494310870100921b2c1108080821b00dc30686131016184440785790fea143c233860f1022180c632810d0a621b2c02687f69007184c30885248af3128c3068611101e184c405860f102220143fb85310af2200c2ca89d08af31834309880b0c1e204440287f70a6215e400b84a30a0e0bec17c8c4918da023c46f86cb007602bc3804c6d801231262bc80170a0a1834309880b0c1e204440287f70a62128c17d82f718d9201640284a318922742636c91701b21ba4064892e9893128c3068611101e183c40885070a0a13fc2ca88030616110c00483b4900b128c30686131016183c408850709fe14cc3c7830d0e2f013c1da410d8c1e183440882a50956184c405840d0442049c308880f0c060bec2e086a70d52185430b86390c421a3407e807d09e2036c086805518921c5a2bcc4a30c1a184440786131016183c40882f905ee15e428685110e6a201445c81910a661e3c09d87cb0b2e22f2402c60d0c26202c308880f0af214440158734821f183c30688110c0613e417d82eb09560a9427880fd05c2043c06d811b0e2d15e6251860d0c26202c30788110a0e13fc2bc85330a621e3c3fb880518da31cc1da8037009a01443658701024e088425582a51002187c30a863918e203fa402c60d0c22203c28282f704de201461086e898db1834308880f1006183c4088595117a1834308880f1006118c30788110b2a180c2e086a90c2e1884309880b0af214c43fb85330f1e128c28384ff18ea20041da83591395200601b804d0d96049c636457989461834308880f0c26202c30788110c0622e44e3835506b231d42bc869b0c2e1aa440288011006165423185c090031834308880f094622e440289c706aa26d4196880108be0c72402c26d04de1cd401986e89003128c45c89c706aa0d643068613101631d42bc869b0c2e1aa4318889d0c22203c30788110c06141427f85c10b7e165c40284430f96033405686e88af3128c30686131016180c28384ff09f215fc2bc840507fe10342a787f710021b2c1da808307e931d610f82210e6a00c436548058946183428284f9138e0d544da8457089e2012639c4a30c1a184c405860f10220c2c3fb853111720d644e34c718a0a13fc637c099088531b6206808098d70884206857e98d30a7c2f14c65854a12ac2e085e318bf1a9c612c6b10d5d128e309860f0a8a151c632852f0c1a1844407880b1022180c27f82fb05e2309439a826d043e128c04c8c6918d6170435386a90c2a185c357869b0afe13a420685e30d960a940268c5e98d7128c04c860d0c22203c28282fb05ee11ac06a86e898d3128c04c860f0c1a1844407881105ee0bc42cb82430f95128e3068611101e309439a826d0c1e31944088603094631a2616c50705f60be4026808e8947165423184a30b8210d461686a698d33094309860f0a8a0dfc632860d1006319c48a84410612269a633c6110c26149a612c6130c1e151c3068611101e204417b8c2498cb1834308880f0c1e2044309880b0a221cd417b8547184b30943e58c638b2e267a630c60f0c1a2044308880f100616544cf4c5f82121c0248ec91d0b6e24524aac97d11be06bc4aa4c5d8c26183c2a34c5b8a0a0bec17b80d498b30bc4175828e98af14cc4e84c558c2618342b34c538a0e1414006800106cd314611d8138989f184c3078544989b183426e850a8b9714842e542c388be182413382c30b52312e17085bf186a1982619cc3301fd312617584f90239311e32c823e988b04ac15582c905f9095e16882569887088c0e945938c2610742c948d591aa236417e4c418c26164a61fc5730ab930f60ab818a987704ec0c84c3988be30ca61bc61d0d29095e0a68256986b185c3544c3389e218e4358868a9863241c07c4c2f89e210cc3458c2d8d6219fa348c61b0d2213c2615c2a30cab129c29b81bb072a195433cc6930cf11ad635b86b498531ac432c465f85c21964358865e918f08ac157813b1192231c17e4c27825a308428282fc984b04ec157824081a304b4068495d86160d9a483c63f05c2186c3324905920a241c17e490b92ba257c17e49099212242c17e4c23825a11f406b4c21825a035a60fc36b072517e630284cb0bf1307630285f898371ac431c4c198c1615f4170869d0d3e198a34bc6070c1614ea33ec6970d6e19f260bc6130c1e183443a855310d91cf60ef81e511d91cee17c82f1002600340eb47378c26184439e87370a1e1cea60ac1d90339304e0ee819c9073184428284ff088610c441c487d8c26184443e4c11800a073245fc16502c222fc002895a981f184c3088525065a0c6a606c333067226bc605c007117d202630986110a261454404487d8a26145443e4c098c26183c6014c078c26183c0e28546980b0d2c2924c03873a1512600c161026d2ffe0f2814a97fb028c48d4bfb8a0a13fc007801308852fe6041806a8f8b16a443947738c26183c3e2877297ef25340b089a68f8b184c30785350a6e1f123b9c7730a621dc25fac25502912fce1c3830897e3184c30681f70ad12fbe0ef819c97db25ec0ef89c897d70be417b814d0319) (ReplayFast.packedGroup 6 0x183c44a82a50956048c27f84f90caa0bfc18582c30076101c07e839301b60da424b8bfc8cab1834309850705f20bec337808f0da6086430a86af0c1e225425586111126180c27f8527118a00e401d87a90cb204ec1da87e50a5e1baa10cc60f0c1a184c44a82a5024619bc30888930a0e141427f82fb05f218bc61687e512661bbc235826f019a032c00b80990142023c43c86d30032006c3b1884d187604c409d87a90072110c10c82ff06160b0c203865498770bdc17882489267141417d82f701aa2fb44994c2d8c1e183430988950c22224c2cb8932923b247448d4703824a1c0a45ec2f705e2090a318c6ab0c6119be004860d0c26003400588bd0dde183c44a86111126141427f82f705e219ba3e9c7d31371198633082e08cdf110c12488790cde1f92614c6130c1a15a2058c87901621f925fec48711152fb6307860d0c26225430888930b2a165c43c80ad0fc9245e0f1896c917b0be417b82f105d6000461348b1842a15fa44fc83b10be0ccc5f6896890bf25944bb81df136d02a630986110a0e1414008835f0a4a02a242dc1df115920ee4ba89ab03be258a3e9c8bd066a26b2054c5050a0e00441af80a90c2218340b988511076216c4e5859701661f4a42dc0110a0a1834283835f02e6184442882f905ee1bc400781908f1f144c3c748318c2618341008568901f26cc4de83c11391202e2cb82690dd6139c2e048058c26183c400c37f0a891f2e15280fe8dd7165c63441738dd605cc4d18339134d02a605485950022313c1bf87cb139626b44dc87e786660c123e5c37f135a184c30885250e9f0cb418246f18c261834378850f0f951bc6309860d0e9e2132328c2f905ee30ea311c5110ca102a600880a90c451b56278807d0c321a3a311c0030c1a184437885070a0a0bec17c835f10a2002404786d500361a9c0b940a98c221834400859b01521f9a30cc6190c45200600886110c1a141c28289ad1372000c1af88bd066a21423fac3c110e5190e35b86428e07033c25180fe8dd705cc19e86ea8d97184c307860d0d961c0c44a470185f20bc40eb86cb0e011f5604786d28f9714543b1479b935e0e1c4e2474f8a221d3a3c7c01d116d1d46307860d0c22225c30988950a0e14141b388530a1e006c45b47358c22183c30688970b522212381c5350f591c06307860d0c26225428382fb05f20bc404781d70dae1eb401e853511bd1b2e309860d0d951bae19a89b28d9b184c308852d0c1a224c3778763109a145400f88b68d9714c429b87a88d4f184c30885070a0a0d7c292466f8b2e2ff2161c60d0c1e2184161861110be0bdc178824118c61f52331c6130c22060c29346598586313c306860f10c2184c42d82f905e2075c3cd85331331194e30e86268ca3006445b42c3801604c462786110c1a217c30788610c26216c28284ff05f60be417b82f105861434287851110621d442bc86cd0ca2049c32981d302761f5414f865902121c0c331818f01b21bac5f8809f123215cc48b466384d2005c01986eb08d6027c067823f185218ba32cc6110c1a217c134860f10c20a7c309885b0a221d442878831189e026411f86590c2a18bc331801700661bac23580ce8cc7143417c82f7031e27442b98bf113a9194e328860d0c26216c627860f10c2315c3cd46518c1a184442f861310b60b0c28887510c1e21842cb86508af3141c17d82f90062023a161c2c318ce15e2161c60d0586194609f87d48c3f184c308817b0a4d0b0e308860d10be183c4308597113e0a7c2bc861310b6141c17d82f90a4e14940ac818702f60cb4047896f0d9a051c0a48221060a0b0c4d6831d069626e22bccc4f0c1a183c43089c70bbe272a251c6390d6218ba0ddc6190d3905ce45988b1066622da087c69f0cdd043600980070321029e17c82f7031a00140c740498c261844307860d0c06141427f88111016203c2bc87f50812119c2878c61014e1ba4092826f00921e3c10d85330afe1a6c30b86310cda043406781730689043608680370c1a029c37485790fea141c17d82f9002e006c04786ca821b1834309880b0af21fd42048611101e143c307881100921e3c2998603043615fc34e86190d1e198c34d86170c621a6430a86530c72128c4e885970f960a8c05386e904de0494630846705ee0bc40dd81310492026405880cb021e1c02024c60d18c2184c4058611101e15e43fa850f0946183c40882f705e201242cb87cb021a1fdc29889c70c3e02cc124461f8c26184409d852c82e70bfc637410d8c1a184440780a70dd209bc09285790fea119c309880b081204340b9803700a2013438086cb0442200430f86210c46185430b86190c7218c4331868f021e03320b9c10d0c1a1844407860f102201242cb87cb014e1ba41378613101615e43fa850f08ce1024251850709fe0be417883b503ae0bfc098813b068a1cd4339821f02e6187432840498c1a184440780a70dd209bc309880b0af21fd428784670812128c30788110c06141c27f89d10b8214c435687f70c3219bc086834500920bfc1da410d8c1a029c37485790fea005c00d8c2d0d95029e630860d0c26202c308880f0af21fd428784670946183c408860305f20bc4624880518b6026405680a70f961c0414f82690b82043435381d70c2a04c4623480598c21834308880f0c1e20442cb88050f95)) (q (ReplayFast.packedGroup 6 0x214c43d801b0142229a312c60f0c1a141c282800d00160d7c36687d310a51016307860d0c22225c05684050a1e1444429802b0ed113b6307860d0c22247444b44e98c1e183417d84ff05ee0bc404c810904921c1c04f87e8880b183c3068611112e195431c8655043e1c141ac804b0c1a183c20286d7024e005c27486930c4a01fc040863f0d3a1a7c35686350c22225c30184ed0ed200cc0c386f308d6033c2e080990d9918fe01b80ad0c1e1834301850709fe15f42bf86d30a5e18fc4d144ed82b2319a274c60d0c1e101436b86550e0a0d64025821f002e184444b80ad0c06193c350857d0a9e19bc0a181830ed209b40b8440580521952026c0a1094a1c0a025c0170c1e18343088897015a0bec283850509fe0be427684e9081a101436b8861011600c4017804d009600dc3b486f30f5a1c1c13682a10e06028435947058a0e141432a800706b91bbe48a824904761fa210fc0ad0c1e183410f82210ed200c436b46d38c1e183428384f90a9e0f341fa88748cdf141c27c82f905d619ba366c60f0c1a184444b850509fe0bdc178824908861b2e3f4859910f51956307860d05f613e4175811f0e3e1b2c37988030caa24b2365c2fb0a0a0bdc00180d48cab183c306850509f21952359c099088621ea337c3f5041619ba357c20b0f9119be307860d10ea02b43e485550cdd19fe459807311b519be307860d10ea184c3e4856d00b623fa32dc6a10d26189232cc221081a01f232ac0bd08ae2212326c49d183d188e36b86230ed118fe1c783b510c118e6136826f0ed200cc379462f8956204230ec0ad0c1e1834283850505f20bdc0c883650ed2186e3c788528c2f06c44a943118c26183c18882c28957183c3068735095622122f1c6930c7d12ae05f8934886f0f7c1be4393927a0a1c4b942198c3a1932059c0ad0c22183441485110e8102c6143819a815b267c178866f09fe0bec3068613015a1c14084860f112a184444985950b2e02c2056c66f0c1e183430988950c22224c28382fb05f20bdc17882eb015a023c61386d30dde02cc161803b114200643b188e30b2e1f9410c83118a9a1b2c46f421985f20bc409d8c4f03ad02ce283866f016613fc18883ac815b18343098017086e21e405686ef0c1e225425582a504321844449846b04de08fc04f87e5013222f211fc123072502b610c80b30c1e18343098895054a12ac091866f0c22224c30185070a0a13fc17d82f905ee0bc406a8bed015a02643f280fb0c7618fc30b861b0cb61acc11f85e3026214bc0eb8658886f02cc306861309fe13e417d82eb086e036c08d871d01be125c44544378c1a1844309889308c6183c44a859501660a9425581230cde180c283850509fe0bec17b84a30dde035404c80fb0c7618fc30b861b0d021acc21b85e305fe0eb4161838f11c5128e231812304de02841c9c0cf094603ea059c6130c1a02cc1c9849511150e4e30686130a0a13e417d82eb0726130c26284c110de1c7443f811f07be115a1c9c481016603dc0798481072518560e68546872702cc06d80f70cde184c306860f112a13e417d82f905e20bac146837d0c2a0e4c077811f00ca0f7c0d1800f000602a40eb43938cde184c306850505f60bdc06a88c307261bba30ac6130c1a141417d82f705e2026406a86ef013e090c3f243938c1a1844309889304de11ac3078895054a12ac091866f0c06141c17d82f901f618e430a862f0d16033c278801700f21f52059c60d0c26141417d82f7043202cc37780d517da250a059c0b30c1a184c17584f905f6046c05b871c8623184c3068011000e0c34188884d10f219545fe4219812a02ce307860d0c26225415284ab0c22224c30182f705e2086430a86af072619fc29786eb0bc61f942ca8249016621e233fc66f118a24bc30686130cde0bc417c839303ae1ea40dc891e872700141c94675860226b232cc3b10d960b0a11fc59704d208fa1c9c2190c2a18e4307860d0c26225425581230cde1844449850705f60be404786d30cfe21e461685970fca19d43e580390f5204ec1c9884d0d9a02b45fe43938cde1834309850705f20bec04786d30c1e225425581230432185431c8c2d0c22224c2cb87e50cea1f2c01d86590cfe21e4282839312b919d6309860d0cfe21e428382f905f619bc04786d30cea18e430788950956141427f82f7013224cc06c84430dde0bfc18582c30076101c61d8394985b184c30682190c2a19fc43c850705f20bec337808f0da61abc31c860f112a0a9425586030a0a0bdc2f1852f185a026406c86ef013e1f94499839306ce0c2c161803b18771b2c450813b00321d8a499c60d0c260bec17b850501320364377809f0fca141c17c866f011e1b4c42686cd126604ec01c87a8985b1834309850705f20bec337808f0da6183c44a84ab024613fc3e5803b0cb20ed4185884d08822ff630686130a0e0be417d866f011e1b4c28282f701b2229c00d86ee8cff1834309850705f20bec337808f0da61abc33f86390c1e225415284ab02461844449860309fe165423185e30a5e19543e5843700760bfc1da86588cab184c306850505f60bdc04c80a10ca924ce30686130a0e0be417d866f011e1b4c3078895054a12ac091850505ee03fc45080990036195606c86ee87271834309850705f20bec337808f0da6086430a86750c72) (q (ReplayFast.packedGroup 6 0x1c923a4c75b0a1e1d223a3c74703ba07944bf4747922e257a354c6110d521d1a3c7c1b103351dc62ef804a8ed30f241e689b08de30e1c1b746a98c221bc443e86a88ecf0f0c4e04763808a075a3a3c6f1107e14443a346f385d60bdc12c87010de6265a3b0c00308851d7e308860d015a223c288875e8eb3184c30780ad1112173c40f47578c26183c05685cd10d91d56199831a8ea3067c2a346238c26183431147458be2176a3a0c48706e11c1630986110e091cd628888168e67275c22789308e63184430680ad1106143c420472f8ff2169c43346f18c261bc2394c3b703b215b2380c70112c11c7e36686130c2219bc2e787371046145440a466f8c261844307866e8de31d5c43e883c8d9b184430680ad0de21b3428988508e3b144428987b68e0f024448247058f861ca428a87b48de7184c30886f310121fc428887f28e03268412a89288de7184c30887310e66143c39746ef8c1e18343e087bf0daf17341b846d38ea61d5428787448d9b184430686f10ecd1b2e2f8855e8d67184c30887bd0f76143c3d946af8352151a354c50f0eb11a76222831e8cdf22443b08515109519562e985d10095193e4e783c1136918fe1bf836e8c731dc42a8876e8c6b23840d989ce8c5f23841c689ce8aaf155c2aa80ac8c4f0b0c309860f10aa15443ca853310ad18961d385448c471ecc41b85531065188609180a104d6033a1b1c55b0a2216ba1b0c3610a060d8a2f6c2b70bd9187620b84af0a1515f6305857c8c3704b408f4615883e022a1cac4b50bd504260958108862311bc26b84110a150c3e180840307290a66091829901c603ea12fc461017a032a124c127007612a407f417184762b5a09fc47301a9012e306860f027e1bcc62d8003009504fe025813f0006012c124891b000a1b3209fc2490c1e183417d850509fe0bc404c844302e2042412f404b8c1a183c17d82f70a0a035c379850705f205c404786d704921d4430886130a4e1834307850705f20bec0b8808f0dae092417b850501ae1bcc3a8804b0c22225c301846b04de143418886ab0d521704187813f05f20bdc175818b09db07d412d8156827f183c3068611112e04fc5fd86ca86231834307850705f20bec0b8808f0dae09243a8850d015a103411081270096015430184ff0c421a6c03f8c6b003214bc3b483b510c20c4409e8700861f0c3c0b8c2490002002c0048170861f0924307860d05f20bc418780050006073436687ad12b2238c0d7898089d327240ef8968861f183c306861305f6141c17c82f1011e1b5c18783110a8a074a188c60d0c1e21843d6803d06210c3e28382f905f6023c124804b0c1e184c28284ff05e20bac1d683b5061e0f7c0358c55040a0c9c1b3861f0c290c3e306860f0a0e13a4124c60f0c1a184444b82fb0a0e141427f82f905ee0bc4003800d00260044084808f0492036438386d70fd21bcc04f891b114e166400d887b061e214a202c1f5034d097e43d80a10e0d012e307860d0c22225c05682f905ee101430d804b04be12ac47d850f0a22214c3b4834d032112ae30986111809097e02584050c1e1834308889705f6141c17c862504be1b5c04683551005097e12f842b0c36012c47a89010d9a183c30680030156228c379801b060d097e02589010c36183c3068611112e0bdc178887b0b3209043f4421f839a0eb42a6404b880a0bec28282f70c4e012c1aa80d70c1e1834379860d0c1e141c17c82fb080a189c0258355011a1b5c27c82f705d6047c38f805700b21f2443a8321110a02f425588a91022006412f814d0ed105c6307860d05f6141427f82f705e2092406c86cd08861fa437981711235012e313861b080a183c3068611112e02b428284ff05f20bdc178804b049218e43f485110ed206441a6803309da110c3798171814621ea025c6270c361014307860d0c22225c05682fb09f20be417b82eb009614443b48191006200cc36b86f3023e1c7c02b80590f9221d45f583210c5d012e04c86270c1e183417d850505ee012c379800301ad012e307860d0c22225c2358405043e005c1a6804b02e1087e30d860f0c1a184444b80ad05f6141c17c82f7011a064431141718c1e1834308889704de186c4a9889b065a10140568603116e033c10f834d0c6a269c349864f0d4215fc2be854f0c3a050c0b883050a6a04d2313c627015a183c3068611112e214c2878803116e186c00186399396254c307860d05ee0bc437746278c1e183442982fb0a0e141417c82f7002e023436b801b01ae1bca312c90111f616dc481461d939223ec307860d05f20bac30e89688c37003c30d461d83ca1aba30dc60f0c1a0bec28382f90c361b5c002808c8c370014005860d0c1e0bec17b850501b21bcc09880ad09fe0bc4084863f0e0e028404f887b0fd2110c30e803900761eb4430813b06161da4633861a8c3b0bfc307860d0c22225c05682f705d62284313801910a61da418588c7062113a630986110a0a0d7c429852502e51016306860f0a0e0be417d8405011a1b5c2748011001e1a9c30e44e98c4a1834307850705f20bec202808d0dae141427f82f705e2036408486f30e0e18e400984e90c7f230c453807311cd189600484050c49189e235840d0442049c287801b01020d1431386690ce518e6306860f05f60bdc28280d90de6141c27f835f0886) (ReplayFast.packedGroup 6 0x102403c1b10ff11ff620987fc8fff17bc2b747fd84663102331c6630a791fee0d887c08ff305bc09a47f58496055a3f9c445076e0caa3f7c20102a51d3e3a783268fdb055c3f2c1d903311f8619687cb876e0c9a3e2c38706d91f0609a819902b207640a947bd8a2e17bc2b885668e370e341b647018bde16b2375c3c3063d1b6e0dd868a8d9f048c61946b7824630c2358c049113d095e13982568d57026441c469f8a9e1fb2026c4650099128e25284a28d2b1824405469380921ef2310c4650c41097e092825e861f1284187468f8c121baa346c04910bd19a630588b0815302a402545cb8c22172a2e0c6090b8116fe30485be81fb048c07e40fb824603ea07cc12301f103fe09180fe80f7049c03d4081824e020203ec12700f915de30585768aff182c2bf40cf824a033a065c1250195033609280cc8af7182c2bd462d8cd218b2320c6690c8119c634986708c971a4c32546778d3e19da342c6ab0d091a0635586808cdb1aac336462b8d6218aa04bc6b7012d1a1e35b868689e31a54278468b8d1e13c2344c68d09e1199634584f08c531a2427842e18cca0b8204bc629012d18ae31580968c5b18b404b411182420442089c121022501fe093807e8c37136c30d43958c1e0e522f6c60f0bd918560978614827f04b409f4659824e196214cc49f05311a9e3058c6a8cff155c60b408f825e023a044c12f0111021e0978086811b04bc04641078256041a045c12f0115047e094811e823704a408d45918c2616422c7c6130b1d1636309858c8b17184c2c540d9825a0362069c12d01a5035609680d48b9318442e445c78c22171a2e2c6110b89170e30885c2823304a408c411d82520472300c60d0c0117fe30685fe8bfb18342fe45fb8c1a17ea2f5c60f0bd517a630785e88bcf183c2f34667809225da331c571076e15aa32ec2e109e230dc33344ed8cba0b821fbc2e10cd2199a1f8c3eb06550bee0b08148841b0fdc27b83f0840f081c173820c82170e1c18240a78c1e255c4e789ab13aa24642ef843104761f82024c0a70f82184c307860d05f6141c27c82f90e0213b41fa804911ee26dc4dd85f10096198c06b808d1372177c4da854518120e9c38e867f0d9d01260538701009213e428387c109da0fd41bc82f90c3e042c17882eb0ece0a3c0d2804f03ad035e33186a680930bdc175825b014e1c0427c85070f8213b41fa82fb0a0a0bac22b811f0f8a1fb438d89c5126a0c7c39782fb0a0a0bdc02480bf018e198c06b86da8f8b13e428383f513ae23fc38e871a89db13b438040498c1e01243ff85cd0ff5195e35b86568e031f2c17582f704b2268438085f100911ede0eb81a28217184c30885070a0a0e74292866306bd029e08580a711ee13e428387c107ea26dc4d9850513761f142f88c07129e1edc38e837906fa0e74240835d0d9a05642ed8135050206a40d247b79366184430688730b6e26e2053c0a7021625940fa815302b2068c0d487c10f8a301c09a894e8eaf0df4075806e8e670bdc175825a8e63001c1b2472f89020dc238dc7b70c221834397410b8f82141c27c82f105d61f2c39987570fca0a3c0d381a503ea0fd41bc810b073a1cea085c4f90a0a115c283835d0c1a1c6c08583cd120623d43f785f10666210238dc9cd125a17c42278730821713e417582fb023a1fa42f88903128a24d44d7810b06661c6a3f4c6110c1a02b4439850f106d1d5e05385070a0a0be417b896912e217c4056857312d6301c0c686cd18120d72399c7c10f96029c28384f907da1fa427687ed063e0bdc175825b132e1edc4e2837106da1d5c1bf8c4f0ae61ccc4e947f1839206923f7c903089e23a23f6c71d078223e23f4c6110c1a25a44b889670be20f0443985b712dd1f963e0850709f21d9c27683f48fa7009c03347318c1a141c28280ad10d20f3447d87310ae60d7460488fc89db0bdc17584ec8f9307d40ab47378a261cda39ac0ad0c26183c40e85cf10d9029e3e481430fa612541bd80a70e6a1bca3e9c5070f8213e41f6898d0f961f4c4e689c50782303418d47d586fe0db23e9c6110c1a17c44cb899f132a16dc3fa47cb8f82266a3e4cc59034e07640a1870102951f164db89bb13661ea42f880ac8f8318343098bf10f8225944b88567076e1f0c49047c18c1a184c2b383b70f82303c4c647c1931a1f14283860d0c26159c27c856903f60fbc3e08495033e0bec175811f01e91f16283860d0c26159c27c856903f60fbc3e084950c26183c2a3860d0ad207645f887c50f92273445f81468f930bac17b82590c22183c3e480490b4a201c2e6880c8f9326642d587718ee2267a3e2c60d0c26159c1db831e8f83183430985670ad22fc40ec83b70e021f1417582f704b21c040248c590c22183c4d087c10b4a173c40647c582960c7c4b247c3889e0c7a3e0c2eb05ee0964308850509f21c0422b80490fda16943f747bd92ee25ec19989748f6f184430687b70f8a01223dbc5a50b561ff23d9c6110c1e213c2e688448f5326dc2b989b48e671ccc2278573125d1d36288874c8f2b16dc2d846d38c261b4c3ca85150a2220ca3cac6130c2221ac28988348ed305940a44767892a0df23adc25512611cbe39788688e6b141c282830d06b91c1630887048da7184c30886d28e57184439a87368e3b1da43b389b68e0b1c1438e872b0a1e)))) (q (q (ReplayFast.packedGroup 6 0x141c28284ff06420d9c3b084288d3f1ccc0ab457987be01ac2bc83268d37055c309861105f20bdc0c68c3d06aa149234cc13d000a319c1b3469585fe184c30785470a8a141c27f804f809e0eb2312c5f11399188e614899a815330a4054899a83971c7460740a98152184c3708507185213e41f680490c1e0be417886230396189430f81cd0a9a18e41bf888b0cce253c0d788da8c4b02a430986110a4a188c2938159065a1a5418d8c290152184c308852702b2188c37086950a0e13e41f686248d2b155c1e0814712c91a361e483c111ed19c60f181df11d5189634686ee8397184430980a90a4e14943708507185213e41f680490c4a072c0c38bf90d2a1cf433881e08d2b02a430986110a4a149c31281cb0a0e30a427c86e107da2fe402482f905ee0bc4175890b11d6078c35841cb8c26183c283850505f20bdc1af818b074e072c2a646258c2602a4307862501ad188e17880490dc202a431182f918ba07344d88507185213e41f6867112ce003406b46718c22184c29382f905ee050c607818b17f21a7a31cc6130c1a18e2311c04912f21844309852702b2187c4b3817383be051a054c6e10a0e30a427c83ed0092184c30782f905e202a44bc89c102e6151c0d481cd0c46076c4b3865183be0662311c9b1137a141c28288b506ca0ce43114345850e06720b9c1730c26183c31242a3835e1f02054cc29015227240b9850709f21b841f6850505f20bdc15188ff0e3a001c009836503221b4a151c173001a141c61484f90dc20fb403582f9000e023a0f0c6b10ccd076e0bc8152815305cc2838505185213e437083ed01521cc431140a98dc2141c61484f907da01241968775078202a435986b112f502a63ba83c102e60bfc2838c2909f21b841f6804910b625ec27481530e6a01244bd81db03c2226c33f852f0c221834301850505ee10242a9866910e61a8435186990d36119c3388c25186a0d1434a80170fbe02a432880d90f421bb4151826f07ed1cd617882eb051a1cd242dc507185213e437083ed0cfe1dd41e0832d0fd31b5c3f44775865a141c61484f90dc20fb44d987750fd217c44dd47758cce155c358c6130c1e22aa0b9c5050a0e0d7461484f90dc20fb43ba86230d2605cc309860f10b62fe435888ab8d5e0662358c5050a0e0d7461484f90dc20fb43ba86230d2613fc0f186b111e60ccc47d485b8a0e1b84309860f100b13fc382c3ad0a891ac6282850706ba30a427c86e107da1dd44d987050c461a4c0b9804903c61ac447b817917f2087a3bac6e1185226ac4e089b713920ccc3ba8957060a184c307837f071215340e588e08eeb30a43ba86130c1e1abc09a421f8c26183c28384ff05f20bc410f477582c205640a9896c8c731ed431c87748f6b155c309860d0f3a154c3d0470787460de2370c7270dc214142838c0906ba30a4309860f0a8e15140d4837f07461c1c402862302a61ac43a547058e0a155c369470785e2012417c81cd03521414283835d0e0e05cc31183051355188e309860d0c46155c3da85510f711c1e3838805935626dc3f389c88e0f05e40ac80490e0e25ec4b484e9028d1c1e0bc81590e0e155c3a5c049033225d434983048e4f302402486130c22183c283850505f20bc429285470a8a149c1af83a3030e0732392c1af02691b8660486e10092184c30782f905e2151c2a283a3027a0732383c7070cce1a340cc470786361ac4199814712c51b86402850718520edc024850506ba054c370885b0e9625ec27487270e4a1c1c0b9474b8a0a141c1ae86130e0a1b3435885530e95216e4d589b70eaa2722370c049189e1b84383c3a30c26183c17c82f11822151a370cc290092054c282850706ba22ac4a3895302e60be417b82f105d63084007870710b625ec45b892b122a13a406486e08e0f0be417b82f105d61c1c490485b8e0a059442d4953917627240b2896c928f251c4a989571292077c38248ab92c222dc0b088aa92c3057c0b789688acb159430042dd824e1a2c34486190c6201fc16e80ce92bf08a42c7495d806609ec06c48f58ae614f2479c8f311ea142a4acc32d0a512516113808e928716d42d8492d80e201023fac1d90fe924ae496892b05f924f608a81fd00dd24d608d806e926716dc28e459f8b6e167a498c419188124be1a6818e925306a40cc491f871a0e1c532491d871a0e1c52b491b88f2035248cc22f0b1d245e0ac89058b6a14aa481ca85066a2792480ca99066a279a47ec1a9033523e6209832691d305ec0a948e7867a042a463c43117e523160d98808918711142d948bf87821f0a45ec42b17e522ce3e5837091630f5c43a48a985a20822453c14d0fd9228e13b85c684c30f5c1a7832684bb0984172825c914310ac184474f870e1f141db874e913f0c143f0836c912b06242e3489384aa0bea445c3c106d9222620c858e9107104c2c7487f85ce0bcc12d487d8ae6146a43dc17d02a521e6137865c90eb0d1c193486f86960c9a434c15f0269219e0f1819890c30f0418f431987820c6242fc36d0aaa14f242bc1dd10ab09540a547ff876e1ffa429c1dd029521361a58328908311c42e3483f8206005241ec165028d20e60af8146906f07740cc483586720c72411c24b02b2055240fc3c306d920760ab8153022a2046139825a90170edc1b641f183e205d40a9480980e6) (q (ReplayFast.packedGroup 6 0x273c194844513a60c3e2f885ac8607013c6148bf103b2051c4b5418d82f2143c286804f0c22183c28384ff060606341878535074d0d36309860d06da0dbc1db8655182a15b2187c04f13a61434287817906060d3401b818d04361844307860d112e1024027850709fe17c42bd86a1061e0e9e42e810d07550c3e33c804f061e16744e8434d809e1844307850709fe0ec446f885d071204344d4418d8c22183c30688970a1a013c17c82f10f560d341d3885d13a617c44e7818d03ae237c009838913510e9e30786110f56183444b804f0a0e13fc1bf83b1031a273c2a8836c831b013c0c6821f12f90d3628685730a7e0e1c1c6810d0c1e18443d589ab11b206344ba821f815207820c6c2f905ee070c5f8818c83c3184c30681990e520dc20cbc13b039d05e6287804f0c22183c28384ff02f226941d5819710ba0c040f04179809e26fc0bc850d021a0c0a0f0c59d1385065e02789bf02f3177c4e1404f8c26183c28384ff009e1c9c0cb832d043e05e44de81e10a8a151c0e4819f075a0d3436683030e3e173c39b41e18c26183c2a381a90e4e05e44bc87e5009d05e60bc863f03c10c360b0814686070cb4308860f0cde144c287876483c3065c196832682f3013c0ec81e1061a01243588c55043e065c3938303101e0c5c1e08333067226ac45d8735074e0be40248197065a184c307850509f20bc42a381cd02f2115c35446b18e4e1aae28384f907da20c41f7430d8092013c17c82eb0d56081210fc197065a200a0cbc6130c22183c10f81970a4a0c342a246af847604da355cc550c7f313c311c3b70fa9065e0cb89968af306bc628421f8c7e188c3558579076e087c19346ab832e188c2bc8727076e31544074579832e18fc311897b0e4e15e44de46238c7e013c17c82eb0c46035c1028c55189e0edc1bf8305181e268a311cc4f06fe18443098527009e18fc311814d0c1e0c144ba86af0fd918fe39386130c1e141c27f8c5d0a8a07241d6434d980e0124393804f0a0e13e417c82f7031a06445f881f5069a0fcc19341978d62065a059c63f0165188e02786130c1a0be4175820504060fac2b3421f8e4e314c3114197832e1c9c309860f0a0e13fc10f86ab0fe21c141868c4e816702cc32a875e8d57013c309860f0ea118fe30986110c1e18fc32a85cd104a209c288873e8c7f183c3ac863f0a221d742e787388c7f1844307888d0b9e208210fc983043e26022a6c6110c1a223c32a8828843f184c306821f0be225fc2b383b70e4e25e4181c6130c1e20041b6421f8b6e013c309860d05f20bac2d7851d0496056410f8567076e055410183eb04830c6c333421f85f20bac0aa8204832f1cac31f8727009e184c308860f0c1a065c10f89a5138a25e42db884f10a2173c40b819f0d3e153210fc1970e5618fc28686110c1a087c4ba89af180e16dc42885f1135614745f88bf712c5087e0cb872b0c7e0be417b82f105d6087c4c1873d0b6e1aac0048908843f18fc02786130c22183c30682f705e2301c10f85b7109e21442e78817033e1534120837f0fa2166c181421f8c26183c182837f071215340e488e4832f065c0c98327076e15e410f473d8e4e184c30785071009087e395863f0e4e26944e285b70d56244c004800f043d1cae0cb86130c1e1cac2a38735074e0be4178801303991cd6309860f05f20bc42a68013001a0732395c04f0c26183c395804f0c26183c2a3819f0e7a109c194463f8e4e270c39a89810e9618fc627474b809e184c307872b8ea21954307860d0e551cf6307860d102621242e788468e57206c2e68818832f012402786110c1e183417882eb0e7a065c4c185b7109e21442e7828d0e55065e39e8727009e076430986110c1e183439a89c50b6e213c42885cf0d5e065a39ec7270e7a1cd44e1473d80922602395c1d90c26184430682f905ee0bc41758817103620542d3872b02961fac0a6890a8d63013c0ec86b08e6b013c0ec86130c1e06640ce81a90caa18fc2a647318c26183417c82eb040a080c1f285668e4f30243988727009e0764309860f0a8a151c1bf81a90e951cce2db85ac8e631cd4309860f0a8e013c37681d905f20bac39886f3076e0f7c10581a90e6605540ac81350d96256a39ac6ed13351cc602786ed05f20bac60382090e5b0f7c379c32b084e0df2376c6130c1a0f742b346e1835204d2369c25b02a91ace47085f111c91a7e1bf83048d3307940a346958392068a311c6130c1e141c28284ff075a087c34c854c8af3184c307836d06e20dfc32a88fd0a9902a632a819a809f188c34f860f0c261514027839d0aae0dfc1b68994809f184c30785470a8a141c27f804f01521acc0a981590d3e1a5431186130c1e151c0d485450a0e141427f84f9074615e447981e312ea071409a894c8d671a7c34a86230c26183c2a38545015230a4283850509fe13e417882eb0d6620ec4b181c903ca0eb447983df034e1d5c14746b38c1e184c2a2839d132a188c30786130a8a1a7c2ab87d4821b0be417b810c8d3f1a7c308860d0d661f1c056869501520be417b898b0956265c288850f0e5a24bc3dc46b38c461a6e2f889a08d2b1a5430786130a8e04f434a82ff0a0e141463381530de600141b346958c1e184c2a2869507460bfc2a380a905f20bc417581cd034e1ccc0ab869b18ce0a3c24a87670de6) (ReplayFast.packedGroup 6 0x184c307850709fe0be417883ab03c214cc0e982c30b9a1e6442c836d0aa20d3431a41e180160be417b81e1000206420f0c187016612040bc86130c1e314c2ab87b30b9a1d3442540b3932a02a40598371076e109c19540b3932a0dbc0c38995016614cc0bc86130c220be417b8c530002002c4228843032214443a440b383260bc4175828d030e043405941cb876e0dc20c3c187076e013c4e386130c1a272c2ef804b0c4a159c4e44187809e271c4ca836506d902a6309860d009202a41078143030e25ec0e581d909d1072e05481870092083c0a189950a0e13e417c82eb03960fb4102880f0ddd072e4ca80a90092061c4bd85310699061e0e5818700920bc417c804f039e083c0a180a9132a184c308850709fe0bdc02a81e1043e149c29283190316005c1ac83ab000214cc181876d0d860b0c3cb82150aa610342be865b00fd087e0f0804905e20be402781cf0152184c306821f076e15b4407421f841e02a402789c7009225ec0a189950c26183410f84e98ad213a210fc77306d907861078143015201244ca82f905d608142a685ad12f6078410f45ad809e184c3088527181e05644da86670c2e253a2a6c20f02860be402482eb040a184c30683b70acd0c66309861105f20bdc29385250062062a0e5c20f0092265428384f907de315418c85ad0a9a199c0e588ec8a9b01240a182f905d6080c02786130c1e153460787bf0b7626d22d6c9950d1a1c7447f43198092141c27c83ef0152265440785bc830f184c30885070a0a149c0c38524841f141c27c820f07de0fb441886130c2216b429285270a0e26542828319030f061c009835e8b5b083c05486ab12d114c602789c7132a0d961c3838d06ca269a107c0a9041e25a42e785310b5916f64e4804f138e25ec17c82eb11f608240f185bc8b5b013c05489c7132a1f144d345318b9e16b402780a9138e01244ca86130c1e0be41788013039e1e7c3ce853106d9173e05489b3132a184c306880f078615b410088fa8b5b013c05489c7009225ec0f081b300162372107c20f132a013c4b585cf071a232c30886130a4e0c640c385070a4a14142d645cf841e25944ca836d0782173a18cc04f12d6184c3088525065a149c17c82f703160d640858962841f315402482f105f2013c30f81cf0c261844292832d0a4e2654301820f0c9e189c18c81b1114e18e2313c20f009e265432786130c221494196861f0c06149c0ac8626841f184c3088525065a187c301804f0a4e056410789cf0c4f255c30bc1b10269083e4ca86130c2214941968603009e083c18d89b4841f035c17f836d06e20e341c18655033a066c107867f036230aa301c9950092199c4bf85e187820c6a2e7cc5512d916f6309860f0f7e16ee1b685310f7515360c986710a9916b6006835e8aaf0be417b800118a60644366453385f20bdc17882eb0a660e3446a83870a67013c4d4838911bd144e2cb8136874f0e241b64365801a23721aecc350d110c664a883c1129d0b16289813483c3013c30b89c683b706941bd828109021762056c0ad0a62012a09dc49506f502a60ed813b015206342ab804918aa0edc1b6838d119a013c10f819780260c0a09dc197031a155c0bc804f0a0e13fc27c83ed03b60ec409d835d071a236a09dc04905f20bc402781d30a1a184c2838505058a0f0431381e102760d92162c2f905e2013c0e9860f11c218bc4bf81b30bbe1e620edc00d015104ee1c58383009e184c308860f0c060be41788573078202b4435886d0b7a16ec29b85970bc21e743ec81cf02761d4c61f831904220b140ed84c9113219721aec04f0c26183c3d485df10b1065e0548557031a065c1c6800d11c5065e0cb89b883c315cc1e08832832f184c306836d076e0f042b389d48153155c0c681790a1a013c30985070a0a13fc1d5835d015226b41c3882b0ae60e9c4ea40a98a0e13fc02783ab0a0a14341ae8049032e0e1c299897501520782299c6130c1e16b20cbc04f0c26184430782f905e220ac417882d0a66165c2888793032e1f3a2d6c5350a6e212a299c6130c1e20ac299882e83b7013c17c82f103b21ed40e781d303b62fe43384197832e1d0a2abc1790aae0edc4e2804f137e184c3068567138215cc28b85b71385155e0bc831b136115363a388fe86072554181894903662322181c1b1037223320f0c38703320dc40f08557135505e60bc80ad031a15342e685df06060dbc4e14303831a15342ef8179015a173402786130c2214dc18188870f4e1cec3098611084a19d443b4303831a14340bc854d0a6e1454181804f0c261cec0868722860706342a685df06051676088821909e1153630786110c2605e4448832d0cde06342868539021a1e6c2db830393860e1c4d6403d807a1b420c6c04f133105e60bc832d0a26143c0c68303009e16744be889d0812180c2d684a70a9a273c10f821b0af61a842e789b50c7e26a419d8691090a22ca31fc04f002600344aa45cf809e0ccc19c89a9000e22e22a6c04f0a0e13e42a7854d0c9e0fb43f4454d85e20bac3e586d706e21204146854c8b5b013c1b6834d076e0c9c327459d8ae614cc2ef8981043e2752181c3030ae614c402483a713ae16742d6896d0eb605222d6c1570652092c22285b08b3b012428384f903b20c9c1f9814703ea25b21d3c80b18a90c0e024804f0606))) (q (ReplayFast.packedGroup 6 0x1f6206807d0cb615ea3a1c44f06391cfe233850f0b7d1cf625885ea8b9711dc2e5457d855a17aa112c5550af9080e11282d1029a080a36dc26f0b7d1a9e20686db0d4d1bee06e86fa816716dc059473b835e04e239cc5810ad11cde1f2837c8af708842bd473588d621e2398c5f10b651cae1d1837a8cc309ac330472984de11ac6254727813203ea330c019043a1984067435d8c1209bc235835d0b7d1c8e2908c408e3f199c0c6471d83ea054a38bc4db02351c1622e84c709e11bbe116808e8ddb0e741bd46d783f6069a111c2b504460732368c37b081e0df2366c39902750b9630d847305ca0352361c4e10bfd1ace16184d106f51ac61a585288d5b06e409a46ab83b21b2a354c1f70ad51a6e19681590a551a4e11d85a28d1b177c29f46618c621982163c4cd058e044a343c2bd05c1028e18380a3026d19fe13a81548c3b105430e427984f209c40aa4679867a0c1a0eac355064d07460e882ef03a919d6110840d0af919c61398225029a063a337c4e1023d199e23a846d065119560fe806705a6055a327c3df06f118fe2c588f90b21164e2c988f9188118e6193832b08de0d9a31ac22906b2162c193462f87ca0de22dec62f03e707cc1e483cd178107ce5e883c3178d067e0f4819f0b7907060d281a7038206f40f9810c8c5f2a8c54d83c11539189e0bd827702a918960cf88e88b7b05ec0d181a50aa605040f982710b79187e2098359034606f40e28c408c3b089c031808a8c27070c0e283b48c23134c2ff42cf85b20b3c0d3453385b214ca307c2ad03491226314868709110bae26e82ea8c1b1374301c2cf0bfd173e193832b0a0b133c28245cd87120c122e4c1c50a9516f6153810c8b7707640d145ad897604222d5c33d060916a603980228b3f0de42a383990b21162e20e85908acb08040ab455797860cd45db455382f605521d9c1c103490ebe1d984fd075d153619a83048a6713742b2453181920092115c1f504561012288c1a70552068a285c1f70345141e0c181528a0b11bc024410787920dc2074c1c90fe2014c15580e90012041a27fc39b0692063227cc1a70457054c0d182c904e608aa255c2d309b6047a188c1f709560c44274c2cd023d12ae26f84e10add08ae11582a902190fb62188306875305ec295412f825e04a40fa806687270dfc18443738a8e15241598365897217aa1acc4130ac608a42c8434d8a8e0c6620c8590862307dc0d3430389b6046217ec5690ade1ff40a940eb859a1354075811a85f308b43b142f7863a16a40a442f189b20bae16a85fe85870e741bc429388fe09fc06c4235846a023a148c1650a39096623f80d4848f11fc2e4424583ee1a52120c1a30596069211bc581043e0b642b3421f8b0215aa107c3a9040b16042a44049809218720e9c049062106fe0248c44831b0124285410d80920bf206bc287156d02a614882e30525029e12382ed0489013e2c8858b0452012e0df81a28093012402789830152029c376804f0cce3154024818d021a19541db86110c1e26041c985df092a012c44685a5063d013e1028049009e02a4309860d014e15a439881d30c3e1bb406b800d06050816309860d014e1f942b441d3831a02a4309860d014e15a40ec8c55076e1bb44cb898d0636066419c81b1115e00144a5410d8c2618440868525065a1834053856903b2067405480a718aa0edc3768240821b02a40538c55076e1bb4024810d12f6199c18d86930672001c456410d8c2618340538c150ad102b61bf83b706f1029e053869b1335029e02787711331012602480a90e5a029c02481d301520be417882eb0416068c0d380ad051d029e05480a7034e0bac178828f034602b6107813a814f081417b82eb04b6055402480a9021a074c02786130c22141427f82f905ee0bc4379821f0486110c11b8001001606440538525064210a41b9869b015908de024810d0152013c28384ff05f20bc417583b502760a3c0d2813d03ad087e054804f0a0e13fc17c82f105d6003c00481d7076a069409d828e840b0764102420f809e1cec28384ff0e2d0816027804903a6273c05486f313a607861db86ca83a71bb4054410d895604320e7c09101f5065e07e818b8cb2061e30c863c8167147441185b08153013c4cc81870a0e13fc02780a9016612ac1d580ad0be2062a056c0ad0585062e05480b30956184c3088525065a1e6c18289ae830f184430980b30a4e0be429280a906aa0bdc0c3818b031a056425581cf135625345f8861712e9061e0c680a9016612ac30986110a4a0cb44ca861f030e074c0cb80b3132a184c3088525065a042a0cbc6110c2602cc29381590a4a02a4255860f0c1a26b44b185df0096051c0ec81490ada16ac2d3819683a702cc05484ab135e073e4ca80b30c261844292832d021606320c3c10b135505e60dd86ac8167013c4cc899f0166061c02781790c22183c17c82f10bbe07844c185b7109e14742cf8159046e073c0a08c5303a5073e02786110c1e0be417881cf129204cc3d541e18bbe012c0c38179132a184c30781e1133615cc4258539071a314c35941e182f202a44ca86130c1a0bdc1758bf1185207642b383b704b207844b8836d028e1e6c0b28c0a83c3012c308860f0b6e203442785ab032f0c8444040b3816619540f0819b001a013c0c9819683c302cc4ca8193009e) (q (ReplayFast.packedGroup 6 0x140c22c847d0f121e0c3bd8609018e1ddc02b86bf005a022c390803704da145407e863b0bc6190461a82e109fe16fc108877f0b4a1dac299878c80af18243bc82bf01ba048414a805708161dac3328c1b01fa01d432e826d04ae1c82050c4030cca306c07e80370076022c35f409f813e1b740508780813f029404f86de8e1b1c345218b1d03662c8a36cc057042601fa13fc47f04fe171a206c40d0db1232646588c9176206e453048cb96fa29440d98b68919306c40d78a74819b02f406648bb8b02159a3efc2610f2604ac22a87de911b028c086828b038117462e8819a8e6b105444645db8bb606742f78734916f11ec208812a8f771eec0af816f171d22760b08a029133284c1998a148aaf155c443c339067a2eca42ec16114310f5e1eb812a80fb07740ef807c90232b040d98a2e8d1f08ec51a45c195b608ec5ed426984d21a3c2cb85c08edf06bc52d471f97720e245e74715850e291a386c70d037206bc598470d949606c452247098e1a018403187088e1b1c3402f876e8d0f085434346d9844201fa284c2ef05e6090a146c0ef05560a32282ca1f047627ba05bc0b710b9140605b8886895b02dc25642c9816e0b2227cc0b70e3d0fa605b881087bb02dc1f443ad816e0f720e0c0b703810d1e05b8504833f02dc0cf42f5816e0d1a174c0b709f1012605b804883a702dc0e9418d816e3132095c0b70319043605b810c82530e5c1bc40b7816e004409440b7816e04ac44c412d8afa151a05bc0b70253227449240b78a02142405b8009075902e61c781b90d1902de44c80b70256264205bc0b7124a0244487800911a102de17a82e904b6261c1c48925025204b405c8715016e1b9a05cc925025204b406080b90db104ae094812b116d22e61db8766916f125407748b583ca1b2a459c15f026d22be0d8853e915b0e340d9868c91570f24453c1e30d952276048890e91370f3418f4899924a025449c489783ba051a448c4770b8d223e23d88a2911b08c4047488788da12d40c64881856617aa43cc40f075a0ebc25c85468b83317c2e042918b6e0cf414842c984e20b2242ec1f910b91c7e38f83f483d3104c2b1895e814705d40f48152804b057c051802490ef16041cac5490a8a0ad41ca44ad895a11b4267818c90e70d3c47c85248ea707740f28ba28d4f057c4348753028d08ae09386a6844b0ffc112412f825e08aa436c56f10d7187c2b4485d83da04322c9c2330b25202e097880a90b70bc417e45a9867a05bc2d4485986aa14aa428c41d1231213e0c18154909707140d285490a8e0e842be48278aba209a424c5810a49211e0e4854a904f0c6c41381468f830ccc3e048458b62210e19689049067106441946078c0a181c2eb483b8a5620ce119858e8da71b4c39548318be21752417c1c705120692416c4d90bf50d9e20f8366905716042944829855a151a413c15912b115762b8855c864b0d4c19248258712296a411c1c50a15208625885449037078c0ce481987120dba247c3a1091e0dea40bc38914811aae1db86aa9027077c42a481183ee13e2407c1d9028d20361a7858e901707d427c4805865a1a7a162c38f03720b12401c1e500b9200612a8ae28ffb06c40cc47eb836221a23f4c33d0a611a0e320868287d30fa41ec818c8fcb0fa419547df87ce0caa186c16106191f665568573155108a611487508f7f0fac10087ef0fb21efc03547d987d608043f7806b00620c9a3eac907049103ae075806e8fa3060c3f7476188621d8234ec3b70d391f3e1c781b900851f360b087248f9706e462847c7970a06e4529474b886208ec3a547c1863602b43f3430d826a1d4c186427382ae09cc0a947bf846206460a9815704e606423ddcb7102ca2d723a6c16f0e990b1616283048f730cd41f647b5866a0c6a162c2c50a790b5e16b811a8a6b0ccc09a87e70a6a146a3d9c1f702ad08a60ea818302a605543a382288edb0cb422283288e2701f428d471182c2057c4f546d387461c1c26882450eda13f41fa42af855e0a9c0d2417d85ce0bcc0be86d285930b2408646fb866a0c7237cc1571022054a37ac2c90f65039617182ef05da096c0c8815481bf037c07286f501c61c4a072c0e50df5037e37c87cd01be1c423d9c2cb02ad1ea619a810a8f4f0e1c44547a1890e0dba3cfc4f309ea110a3cec4fd0a06110a3cdca89151e0f0454347978eb2110a114c32104521e5a3ccc22701191d8e3b18aa48f2f0c8429684130ac6163a3c9c45306a20ca23baca7f012a2a0a114c2290a591dce25885e68ee307dc288476d89a20914074841507e91d9619683288ec708ec53d4761826e0c1c28a85a08b9f07dc0a943dd87ba0df42e783788ebf077c186475d850e2fba3adc15f02911d6625684b306f51d5e0ec86948ea706a42dd475186aa0ca23a6c1370b3214723a5c3090b4614dc09c4749862e0dc239ac1d90add049609287348d4f182c3534729824a1ca2330c1270cc11c16164825a86bb04941ae44ff87fa1c121a3c34709fd01f6110807c844b085411246b3873a1aca27cc4f902ad19361fd864c8b9709f42e546db88d61b6a13ac27501a908ae11585648e2f07dc2b746c385a61c5a16dc2db0d8519be16d866e848f09fc123474788e2228a11ac4210469096613f82588bdb11f44ae44bd897a17b217bc33305ee14722bdc5810a4d) (ReplayFast.packedGroup 6 0x10043248619081a1b643c3876b0ac20342016c29505660ad41568779056e1bdc0918033005e1afc00c812b03a6037c07e803b0efa037425f860501fe135426883470e161dfc3c182c7005a100432486430f1218a430c8461081a1b743c3851f048d03fe15982b5055a04743bc40dd81ba04aa06fc779025602fc06ec0770e160164065c77f031a096205fc6370c861de437b81d3097e029608780798e1601de26a84e104ad006615982b5005e1afc01982b70dee0ab43bc829505de0b8c27a845908f611bc23e81110f121e0c36e826f00ee015400c8703019e00dc01d86330efa186420687870a8231041ab83b480ef00c407d863b0c62097c08f870a8063036c052401985660ad423e86dd08f61e24137860908de1e0c15b86f70222116427a8123055a1de4176829505de0b8c02a801900ee01e4018808d81ba03ea018c63b0bc6306c31882e10cca097c15e84c70e161dac032877e803311f436e80190e42005c23d878904de11bc3c1811108b203fc31b863b0c7a195c31886190196196405f87870eee148c338818f0b161dac0a1854f057a084c0f3402f856e0ad415986f702460ab43bc829505de0b8c01786dd006213d422c847b08de04443c487830c1209bc06f8017011e023401b80ff0c76178c320863104be1c2c02f80610ed61dfc15e8687098e0b843c384f104220fec390877d0a46150449840df84de08fc06ec0db01ba046c385403185660ad401786dd00660adc37b82ad052a0bbc09581bb0c2a023c02a801700621c8413580df0132073c04f40df8ef21bdc0e9823f01f6118431b87830c86037a0e9c0dd01c61c2c26a8784839f0bbc0dd808f0066001c22141bb800200cc177808d025600341af84550fca0d7a06fc4bf0ef2136c267870b01be043e15f8112805f0bb40178c2280670adc15a82b30dee0ab43bc82ed052a0bbc27d84b9096a1794258877d0f0a038c087863b0c7a306c3188619037600cc0e7802f011e002406c41cf8ef21bdc3c280e30f021df405a86dd039e023c046800d01e62ae41af8abd070e2aec1ef8376839f005c01886210e4100ce37b877d03761de43c280e30f02048c02986bf0076101c01980b50dba28b446084650cca121409d8a388067308c00b80330102087439041bb8132027c06c85ed002e00bc39086bf0076101c10e8080821f03f407d803b0132027c35f802f01b101d606682b505660124016877f055a1de415f82b70dee037409182950c8a306c07e80fb04da043c3bd8111025612e425a877d0f0200ec03a86be822311d423e809e821f0a5406682b5055a0acc3bc82b70dee03743228c1b01fa00dc10c8049005a1dfc304812305de119c278840b0806102435f877d0f0e022c25c85410b1e0f941d840cd856a0acc024802d0efe0ab43bc82bf056e1bdc06e82ef0932139c25284a9093e1e043be878509a212b4095878308f211d436e877b017a09bc08886470c62033400b801b0d7e011c0474049856a0ab41598779057e0adc37b80dd05c613dc281810f0952127c3be87850092106c20c840f0ef61afc3c3877f0a1e01640898649037604fe33a854f0aa218043c6410f87f20ad415682b30ef20adc37b80dd0c12048c1768295021e19143218c1b0c5203ec22f846b013209d43c1410f87f213f43bc82bf01ba18240918113021e306c332846708be1dec3c181d3083e1dfc02c86be821f1de415f80dd02220a540e740c78ef203743048123052a1e04231866509e2306c10c80fb0132015c04f402d856a0ab41598779057e0adc37b80dd0c12048c14a82ef005a1e0c063810f0c6e306c321811300aa016435f808d002e04fc3c084630946199436e83fd005e1dea09fc2b5055a0acc3bc84ad0a021e1426c85d30f19031e15982b5005a1e0c15b86f7094a031c2368780821f0acc15a802d0f060ab43bc82b70dee0374176829501f60264087813f013d043e15982b5005a1e0c25685010f0a1364087878c84eb04fc36e410f856a0ab415985d30ef103462a0858e805b0ad415682b30ef20afc15b86f701ba182409182ed052a0bbc22f802d0c8a190c60d810f01fa18a401b840107fe0fec35f87870efa0344047410f85de0a5417682b3056a0adc37b82ad0ef2037415f802d0c8e1a1422f82e3094a1e0406384f508f211d436e877b017a0c5c22885a501f317fc3c640c7856a0acc15b86f7093e1e1424c80c7025500b622f86090246044c088805500b202f435f86dd011602340168037002e00bc390877b0a2a0ff418b83430cd6043c60d868b01f2129404c891b0f01031e15a82ad05661de415f82b70dee037414a82ef099e134c3c1878d08be169427685f90d721aec60d864b0226044402a8059018e02f435f87770dba022c13a8037013203e2276c2b5055a0acc3bc82b70dee03743048123052a0bbc2a785510f0e163c2c885410a1a1df425483fb0c5219941ae864318361b74393805684db137412cc4d104af1e3408ec5d30f09029606e80e30e161e1426a811c80eb0a543228c1b01fa00dc10c8643056a0acc052842b013e026417682ef00ea0352090c2b505660fe420184090efa1e1c068c4b90a82001c1da40758a0611fc23e8473011e1e243bd8783005a182439084ff04da1dfc276861d04221daa02bc779057e037409082ed052a0bbc088811300aa03540688259027e))))) (q (q (q (ReplayFast.packedGroup 6 0x10643bd80070efa014c180803b146d015e17686f70a06013604c80d5013d00be3c0846308b61e244208782803b006415b82b505661bdc09182ad0ef20bb414a802f0f0e107421084190ef61afc3be801d09de119c22e84690f121e0c36e87470b96246c3bb872101320aec10e82650fa9007615b82b505661bdc00c802f0f0e10643be84a908261dfc21086bf083a1dec1fc8123052a013404c82490c7a190430c801d09e213fc2618058803b0adc15a82b30dee0064017878708321df421086bf007610743bd83f90c120b7c3c480810b960074390404d856e0ad415986f7003200bc3c384190efa12a421086bf0076104c3bf841d0ef6140c1fc82ad0ef20bb414a82e30066013433d80570ce60bfc1a0864d062e01663c284230f05015e3ce8018809b190432980fd00f6012602a80308067005c00d80d90db900be15a82b3084a1e1400c8033081e1dfc26184170ef6106c35f82b70dee127c30584f707f2048c171802f0f12119c28786910d4204fa019c2b5055a0acc3bc82b70dee10943c280e3093e00641fc829505c61df401984c1098613143c1877f0e16105420886bf0ef600ec11080fd032e18f402a86190c36020400d86dc80670ad4159877d055a1de415b86f7084a1e14071849f0c1600641fc8123052a00bc3c480490e1600cc02b86bf0076013407e8c390f05015e15982b5055a1de415b86f700320fe430584250f0a038c24f8123083e10543bd877f08ce0dac244404d8c16048c01d80fd032e306c02a866505ca11ac36e4033893e048c04c82991836199423580ab0db900be00c850305da171a016c5710729006615982b5056e1bdc1768019094a1e0401688910f1100b615a82ad056600b43c682b70dee006424f8785094a1e0425684a90efa13ac2718499052a0bbc17180cd0e161354095847508f21b74019802f0f0d00ce137877b0f0616943bc82c10a1e1cfc39486a50442085435a86bf0ed6307402f854f034a0822017c5410ee500b615a82b3056e1bdc00c849f0f0a0b8c3084019856a0acc01782b5056601343c3802d00321dec03b812b006611dc3c4850f00ad00ce01680770256116415a82b300321dec0268787081200cc15b86f7055a1de414a82e300f21e2428780590a5e0234264878308e61b742f985f70db605e42bb408d8a5e048c17782e30d22031c11586a10d7e15dc334854f0aa21dac3bf87090c3a1fc4104407988b2048c238847f0f06027c264807589e219040464059856a0acc01682ad0ef2016403a812a80b313ec2f34057856a0acc00c877b009a1e1c204802d096a1404095878308f213242d2835d0db9013615a82b3009a00be3c6802d005d013615a82b3009a1df42a080770bcd0136016807702560ad4159804d0f1200643bd82b70dee0a541bf8057099a132c264870b0efe1e0c28084730f021b7404f80b5060201643bb85a706262bb202cc4ab0d86018406d86bf0036128a02bc2b5056600643bd8403005a01dc09582ad0ef20b04026878908ce00cc15b86f702460a5427886290c821ad402b854f183a16942d387830eee140423980c7013e1c2c07d80db0d85015e15b82b505661bdc091802d006600643bd804d0f12119c20186290d6a0dfc03b812b055a1de416082ef0b1e1644297850d00b230742d2805680b30ad415682b30ef20adc37b8123005a00cc00c877b08ce100c34586770d1219b42e9837f0be20d7402c86dd0f0611e43c08301067e1d241c84077856a0ab4159877900eb12c408e4059856a0acc00c877b0efa100c23986dd0bee0d7202bc7830a0211cc3c08313013e02d41808aea809b0bb42e282b5056600b4017878d0a421c8401980190ef60ad415682b30ef20b0415b86f702460bb414a88410b8e09fc3c1845908ee1b7404f84c90f02007c1358661009a033c35f80370c6208d4090868880670acc15a86050f1a00be17185fe805b0ad415980190ef60adc37b82ad0ef20a5417784f309ea074c016877d006600bc302878d09c20634269877f0f0a03c41b58375128100be20181d3097e048c05084f100aa0864052402d85660ad41568779056e1bdc0e984f5097e13cc00c877b024600b435f80770e1600bc019805709e20ff4065405785660ad41568779056e1bdc0e984f509e61dec302878d031a134c26c877f01e21e0c18b8323127d00ce27a82b505660bb423385c70f1100be14a82ef0c82086407e810f006e0154045402d85660ad41568779056e1bdc0e980190ef6048c176840b005a00bc36e846900f213d425f84f3057e00cc02c877f031a135c3c687830c0a02f42ce40338226192432186190c520b7c03f402f852a0adc15a82b30dee0ab43bc81d300321dec01780fb01320bb4016840b097e0bbc03b870b00ae00cc32480750c321e24206807f0f0e08742a087230e4100ce20584f5097e13cc091805900ae1dfc321818d09ae1e343c1860508ba18a2017c40b0ef21bdc27a84bf09e6048c32080bf00ee1c2c02c877f031a135c3c687830c0a1174278402d89ea005c00d8c210db9006615b82b505661bdc156877905da0a54019802f0d7e006409581d301be03ec07e809900761df4016801701b2027c185879e805b0a5415982b5055a1de415b86f7006600bc35f80190256074c06f80fd00761df406e84bf05de00b43c684e1031a1c2c3bf82bf0226) (q (ReplayFast.packedGroup 6 0x20ac1aa89e4896706740ef8b3e895f095457944ad870e06c437884ab8ba214fa254cb3f0947077c1e086ca8933052c0ef81d280b32a2c57b881310aa2d440ec83eb00b111ce4a1847287bb0f74194449793f60004523447f82b211fa244c1f705d71ce4175821e88ff0cb4415447d83060d54415447982a605540ec824b0d961fcc39844759056223c2bd436382b2054c0aa81d904960d8a239c31d0d3605221eec3dd064d11be42488bb0b6a1c02236c3c90f8911ae214849500a511a60488b1288cf0f041d3428d851a03d2232c80115650f7622983dc88c313742fd44519652110e04a8b0288832d0c04a8b14887f06c40d78a6c887b025458540d7850e035c11d8b408867024c565440b97420a1c59e42ef85de082a1e9c41305850ad660186ed056a1522160c3d505810d262a48545056b0ad439e41138692044a1bac37906f60f4c137434988720d24189411382260dd413783db0815108e2ef8bce846312bc2598428804f08c420d8047004e023a210c43904dd107e5cd8287166d10563cf842887a30e7c00880c68643114c22a811d06ea1154229811d07a20c84087831286eb044c137837488230d2c13e42e7831a023c4a282e7126904761cd811c881b17c45dd440b807604aa204c68301f5101e32784af086d100e1e6831a8803148c2c9426f892209ba1ffc3a1073204aa1f1cb99050e2cd21ebc5b70f7a1cca1e7c093169d062e0c585048763059428d4397941a279c0ee8a0687230254593435f82ea05dc086435d8696099a1a3c74704ee0374194434392661db43ca4341870e14fa19fc33f0fae1f6c2ca87dc867f0d0419f8862868316642cd8870867f165c432431189ba17fa185c5f30cb90c0e19e83018e9a19e217ec161112d0bc602c81d910a90b96225865c85c328c40488a3c8097012c08642df888a1cc216ec2f105d60caa16cc1d9017900be165802e85af087c311820485ab0e8c31742c98b6e16ba163c6d106f60e8409542c187c604aa15fc34908a60ca215ec16502e50a860aa815702b207641504019803217a215bc39f0c5d0ace15982b70f46166c3d542b78b32165c3d242b38f161e242ca878082330c0c08c84df065509ee13d867e854330fc3f0887c8533055c139819105ce096a14ac52b1066149213ec83b0a4909d602981a484df122c095426d8e2a2972071c27101c509ae443889884cf0fac193425f896215f212cc12f0621022620f808884af106c4a24241837221a2113c207044e09041054249812a2c3a123c09514fd08fe0d7865082e32f240b88b6c846705e4559422d94e21a3c527422b902206bc0d88a3a844b09545f4422387fe15fa110c4bb014908760498af484330f344534215891a10fc21442138ae614e2108c09315dd079e19c831a83a72c4404a8b3e839f174c2af41bb8126291a0cbca35012228fa0c6c06905ae01aa0c5c16f0b8105e611d8b12827f2d7c5b1833316c104a6549815f13d1048e0a0800f0a1104862378471109104761cb812a82370ccc1f6411387a204a2088c3330e85043e22a843d025503fe222842b085103f6155810881f30f9c1eb4063882a018a078c1ff05fa0b540ab40e384b60b8c1214039894a00e415086ce81bf0a9c16440dd88f6171a06cc52b101a149a06ac32d0a6103461c781b30a7d033e1e1831a819b12541cf83970736110421c812b018e032e26f8766818f03d407782ab0b5902fe1c7854c80c7018c3cc40bd835e066205ac3c9074d02b61c7830881570e1c40b40a581de13a407940a18ad601242b3409f82de04da046c3870fcd02061c3881e80f70f043aa4079863602b4182407783ee216c3d94075845a021a02fc38d0d1901662b7832b0bde230a02bc3ff0aaa089433e83ce80a70a3c05482cb034501362f482b50c1d012616c85fe807710f4189842909f613cc190845680671514111854880633014358827d10822132017c2ad0219007633a865b0819006e11985230b15006615a82b3056e0bb437b80190a06007402682b50566006400d86bf083e1dec00e878108361df418084210f0e182c17682b70dee00bc25283f9024630bc15a82b30032006c35f84150efe13dc024401b803a006415982b5056e1bdc156877905da0a54171805700361394019877b082e104420e877d0efe1e1c01d82490996131c110863d0f1a1e0c30c88410cb20bc43c480550eee099c01882bb0d6d00ce171829505da0adc15982b5055a1de400c801d00ae006c37b802f0f021294019803101f618ec34080530efe103c3be83010865014e00c84f705660ad4024c2e3099603e2019c2e3052a0bb415b82b3056a0ab43bc8019003a015c00d84e509ee0fe427e86f702460154019877f0996131c261878d0f061e1442082f10c021e243bb854f04ce0aec0248787083215843be862f0ed600ec24b821301b61ada024c2210a1e3062019c40f08261df43c3803b0316092200dc6f7005e1e0425284f707f2048c00d80330f0e182c03a403380e21bdc3c084a507f2107420c877b0efa014c180803b0d9e004446b401b8dee00bc3c084a50a06012406c86dd0066182c4528787003610743bd40338a060fe409186cf09e200ec320877d01f6105c018877b00aa00cc16e40498dee1e0425283f90246005c02c87870c161a2c27886190c82103402480fa80b301c43c086f7083a) (ReplayFast.packedGroup 6 0x2de423e88ab16e911f657e809107622afa0b4c36902d201dc23e85970b4f00441c64597890e025451f8819160d11f6004838c82d305a423e85970b4e0a8c51445a78792078c05e86cb14e5165e00485970b4b29fc0488a7a8b2f0f240f186cb0ac32c540488ae288fb2e5c4558a9482d3064c0b4847d17262f640be884f1152141a23ec0010ac211f42bfc2a314d51586001857688fb11f4114416986d215840b48bd9082721341f9c86f08aa0fcc209803082d315840068567057e15fc0b48a6a8aff22c41a5884d10de115408780f9062612341104567802215da2b0c561172601141518a6e8ac315842bf85970acd167615189e08b2f0ec415181968aff2a545038a55171206bc2bf4561820a01142b087df0b2700242a2458b801215da2c4c09115bd15fe1c488088aef2bfc0488ac28acf29ac5c7816982d202f21d8c7df09e6040c1d845618fbe2c32082c4f3020a0ec624680a4808b2c44048800915bd008e0b2833d11ce20f401183b080530fac13381fb0ad601ac0d1841d0052011437743d987b221d22aac09113dd15465328001142515160488ada8a83297c0008a0e8a6728d40068ad48a63025403b452581262b52291c09315bd148653380011429147e0008a228a3b024c56d451b94d6000450c423d847a2444486865e8a1f2b7c45f8ae28a1302444fb450181222c1a27fcad709ef024458444f589ce2c2a277c0e1008513b6534857917a5075e2c381d689d7024456e44e99596024458144e781222b62272cba717ea2c0a271c09315ad13860b0869880af056402b44dd879a079441344d983ca20e2266cb37075a2cfa03ec58907e9008e03e80228993025458344bf866a01e2255c09513ed117e0b08616808f011c0c6441b88360632200c1df10710e36049809515650d1e04a8b08867707ec0d1430b87820dc2150c15f17e909b60b78339100e008c2f08725019e1c4a127c1a90a1509160fb80070531083e0488ab680ef01dc00884cc82db00bc0a6c5810a8d05162db816f0a3904660f7887a80ef2d0c0a6801d167204640a28b21168e2d2403b8b4515ea113c1078835165627f42558001071a292203bcb4716422d2400e84bf00ee2d2c15085f104960b245a64145967204640a6814516762cdc04683330e862be20a2c119028901de03b85cf0f6607dc194840105ba15a208ccb35029a0464088c111167505a60ec82988233046459c801d1016136459f82450992227a08ccb39003a053458f8b3b015209b43df889f07020e145948119127624dc5798b410b6e02cc1a18795059205640b4816d0186113422485f502aa19741a382830e3102ce12580c504a6093c3f680b30e6606b40d5833b061509b613681d282232cdc0888af2829b053459a420f889e22fc3758b4b025e2a120a6c20f163e00745a18b39029a117c59b84dd070e1534182881f09c207dc09785071205138659c84e1140222fc4fa44e18306141c38e81d90f361b2c54744dd89ba2d540fb812f0a0e2a3413489fe89bb0f0436587b503b2141c4ff445f9672122459b8b3f07821b2c1d387b503b2141c34a89da829b2ce40a6845f0ff62cf222fcb2d16620e1c2a6881f09ba27e454087d1166505360a68b3884d30f0c3da4195866a1d0a0a6c52f16520654134814d167d09a62978b29032a213c0ab87ed03b206a459f8565040a0dfc0ce836d083e0f0c4808304832b14342f884e103b2055c0a9824b02b21cc42d78137026a117c0ca87450bae120c13444e18d960f0459b44dd87821b2c3da81d90a0e27e2107c20f1685136e0c18858841f2cd41078145828a2ce2107c01d041e136c24481d289b72ce440584d995060f2405a86cb0eae291a107cb1f003a09b41078b2885d70dfc102420f967e083c3f6814d88ea0534175420f835206bc59f8a47041e1f7a136c26d16522d0439885f108f211142d781590656144c09a83b70bae0654365426d96520a8c125815502ae05640ec8137033a09b400480d6891312243d944cf84961cc2266cab70997024457944c98712291a012c3350049130e0ee87fc803b2c9c58f801d0022001c4fd815f16821abc55b44ab89560dba260c82b112a212200ec01d166912fe59583e30f1d12ae0d884aa89670e2444f44a38b02057c4348147035207641028879043d007600e8b4289330f040e7c1df033a073c1b8401d803a2c9a02cc389103d015e0d4882b100a081200ec01d163e12bc17d8b3a803b015c58f80590a1a2ce424c801d167a0e1c40f8b36803b12bc251849707122cf40dc853d0296217c00e804089472cdc3d48b3c893312bc59b8af3096622fc59f42f787120b36218830880b32ce402c81458e9e2cf202ccb3900b212bc5ff8149029605640ec84a303a501662578a830296076434a8511034e068c14781a9059a291c03383891259015e02b8b27163e016459d8b3702c20bda02cc145095e214c17d8058828b2cbc0b08bf515e1015e5938b3900ae05145948b1f167a12fc5a04145963e2ca40a284990967052c0a484a983b20564251c7390af617bc2da85ae893312cc254841e828b2cdc2518b3f093207640a286e105ad126605e8839092d015e2868b1f0932015a25fc38703621a3202bc315165212bc429814b167a0e1c0d887c50de214f4261805689332c7c2578b2910a605240a5849902b2057c0ec821f07d6))) (q (ReplayFast.packedGroup 6 0x2ca2082c01d17aa04140188b8c820b00745b78bb5012a01dc2738009000629a450b85a9020a2f3221ec1d3082f125409d86f30da20f6c20b442d85d21aac3794417814a12ec27c812b08a610a20f1c1e30689103e222842887cf037429343c9854628fa1e3c3b1012a0eee1518a4687630254594439794d20a8c5ce40a180ee10f400ec0a1003a29fa061c0c30e1d07a637887310902111445e8428803b028400e8091001e29ea060c09315f50286050801d162603040e5c00f00162acc17b8a3e8183004c58340a1814207a400e8091072e095406081cb17cd0e5e5ff8353801e2b7a0f4c01d03d20d060098323801e104a126c1c50b7621520f4c0a1003a07a4126801d04a3003c2b0424d90ae085600784e883d3007405081e90122003c57141e9812221545fa81d902b207a410a81c5034508560d181a9042a0e1c33187c4842b2f5c56e81650006286a0f4c00b03d207142c08373028107a60d181a9001e065c570805f15b9072e1e48802836f2bf40dac091157d04a62a28b0c8063079442a401d8062028400e8129036a2c4458684e115f9007601880a1003a04a65538a9f152205845fa8a7e803b00c4050814306d204a45bc8afd16e22ddc12a85b70b62052404a844501221eec00e8abf042a280a094c12902c20bf418684e482532c345ee82550eb62864048800315b500c60508031025200c405081b715462a9c54882550e621d6c222875113cd06de05081b5812206d45f383c903ca2ffc060805c836b09545fa8bff16ea2b7c0af80f980062872018c0f901420da42c08031036a2bf453f81b713ee0d543c984c0836f20e425181d903ba1a5458141b581f202841b48143012a00740da83b10ac106d612a885509522fd2094cb1114fe2c541e488b481f303e40508a7f02522c3c4938afd12462c5458985df04a209342618b03036a2c1c00386a713ed06d65f983410f8a1bc424d842d036e06d41dd83c70cb904a657e8b0f0eb627dc003874f160d03e607c80a1025209545f1874f000e2efa094c12901f202840e5809100062afa0e5c14902c2072c5eb874f176d04a607c81d5076e001c000800306da247c27540f9814203e409481e904aa2de45ee8aa705fa2e9a0f4c39702920d4c3888a90825303e4050812904aa2de41868bdc8253028407c814302921eec44e8a1881f3028407c83e703d20c8c09443e784aa2de45538a2109b22f9a0f4c0f903d20c8e1f3884c83d30c8c05040f9814209843c980f904aa07a41d5c0110ac107a6057844081f303e40f4879304c20da4057853081f302841b48129057e213443780f908aa165c29841e9806221bc2c3800d03d214443db412982520e5e5538b7917c6130c5d3412982920d4c0948a97154212b454843538296050c42b83970eb62d9a181c23106050c8e0a581d9034606a41a9875b16d62dcc1918b7686a7287c5098a1b06470e1c34643038756105c20783228493092459e416995ba041e0488b0e81670c0c259800b032d02861a980a102d202cc1a7810708fb0e3455b41078166003c083446d960e025459a4245812a2d0a083c36900ee0254123848706e2041c1db83e908860a1c2ed40b38166002c1228197096610ee0098412848b003c059c0b30ac20c0c209800d032e09140488afd162615e41688b0307d22c42122cabf15c20d0c16881d915be02f41228aca8827140456a4303913e0e240cb80010606024457e83d116250c0e55f89ef06062b82059c011001202cc5df8b6b14ca2ef41a182d103b22eec05e83e9173102ce00480b3076712cc53940b38012227c1c08385071228fc5278a710012233c469830305a22784537821507d2111452e80b30f2905a60508169161a02440078ada8687055c0a9824b02b20d0a1a9c17d0765085610a832b06520d4c07c43b3952a02841d98b5d000e2e5450387bb0d5e004456143b382d22e245ae85770766281c2d4800914a90ece0008363913e0e2452a42d18b6e17c41878363088a1d94499427781460fa40e2863f0a8e152425c857d076617aa108c27704222ac213bc091012a2ad2104c57700222e22050c0a101b205f6007857681b3002c2a9817b02a60b440be825b05da09c413b8141041203640fb8c42841315ec0e2820888230edc3a043f387121e82050c50d01410496304812487cf0c841f942b5873a0ad21e8c23b0ec106060c085c2821f10e40874351892a0f421a7c0930995072e586809100222b6a0b4c0a102d2072c5c78a9f173e2f645ee83c90d96076417442f38fea1b2a0e5c0a102d22e3c1f48b9e814305a41f385670141040e018841111060bcc2e340a1882605a41f3836915fe14c405084810926109c08181cb0645040e1a7835108f902862bb80a1042a10a421d80f9065502862298455014a040c07c812b0b0a0282209c16907ce2a545c08b8917262e5c1e4846d0d960e9c5c881d90d2a29521f3c3690f261234209886f01f20f9c2cb83e9088601da246c369020a01dc22183e9048e121c04a8107820e2c42082c793030221cc26d80af820a1154249832b09be10a420a80af01dd0416246812b020a00522e5c091159512de563809116011236004812b091a12da0c0c5c7114606040aa45bf835e066a2d7c8770851165e2468221007512de41f80a488fb04ac2468429096e02920b4c16916e22a4457e8095163e) (q (ReplayFast.packedGroup 6 0x30c00e80d9161603941f5826707e20d741968455160e01240858b0e81cb0364581804501862c2c0108aff1246249c2868b1103be02ec2f88b0701ca27dc3a781df039e2fbc3288173052e0a1410b81630ab60fdc351822281cb07840ea40d98256039409580c301b2044c022812b017603640e9825503c607bc50e875b01220d4c5ba41ef83aa0edc1d3800114dd078e095881301b1074e4098bba81b32e8c022812b04aa0734506875b01b1073616f875083031fdc3988445060504ae0108045018600745c6812b07d6099c1f8835d065a11545c4804902162e42095c045017600845c480c3171a15dc00483628227204c5e84049843e012445d410f8be2041606486e8817700743c983d906962134437810f062602ec1ee4103905a11841954045804200740228267065a040c57f8b15161a2c4c499816102ca041457e4103803a0114133832d02062f745f485610022000c0078bbf14420c045bc4103808a0084072801d07e21114133832d07d62e5c5c783d71729039600e83eb04aa0bc2022c021008a044c00680110026049c0728bd914de1f345ba40e582060392093cb9514aa2b0c2bc8b5c82272c0c0108b81174e09545cf8ba30be204361648ba4808b00840228b1115fe2c0c072c0e51619041600289f681cb0af44fb8001000a28fc11f8afc808b00840228bd917762f9c5c98be5052228740018588808b0114072810390262f7415e875f144200145bc40e5973e2e9c12a814902ca058406aca0d000a2d9a022c021172e2e3c5ca85b70be20c3c06282c880770de421b87070732124413782e708a60c92010c021003a0fac2b2820105ba15ba015c589162100860108ba3162202440228adf14de003c1518b748043153c010803b005502ee1d28102805700840158b1516062c34589800d068628fc00981d9017a2bf2015c021003a153c019800d000e0044009829901ca07640f78635039a00ac2b084790d9605641db8199021a0c9c06a822a806700442e5402b80660d942a34021804200ac58a8b03162611e40ac817b15fa0f243578009156502ce2f8855a8143096c08a80f48057008458a8b0d05a22c4a010c0c3005602cc010800f02f6154c47480e303b224a40a04021818600ac059802116f202445718009054629ca010c02b003a030c059810508f205640c1802101422dbc5e980090d5e2b62010c47902b202ec08984b30be201544698a4f119e008453841138b3a280a05dc5f100aa00dc004810d01222afc570890d1222008644f8137026a0e041c2829b047206ac010830f0e6216e428982530baa121432e4021889a112405d86d50041043650189ef0d5e287a082cbbf0226003c0488ad481672e645d38b9d174a11e40ac817b16ce1abc565800909662972015c1050056003c06184e7025602440598ada80570414095802b16f2043414c81d9017a29cc092c0090ac104360618bd500020eca015c0c3020a04ac00e854f00560a6407281d903de07f42fe810d04c609ec2f884790d9605641db832b064e18e42ad844508a60cb41b383f9061e1cc4183830504a6118c250812501422f3450b8b6f00120b442ba87e90ff204dc0d6823c824b182c1e28199033a0a5c10d81250cba049c35e402b88f200ac1948327088a0edc179873082572efc191811396d611e40ac872514ca00242094105973e2e9c1688ba4805b00b42ac40d9842a2d9a061c72d003900ee00e82bf03020d2c426886f10e60f7413e8427074a00ea050c39716dd00c65e78a69179a0b145b7401d806200740898a828063091c00ec105003a030c1d680a103a6030c0f180a11686030c0f180a101b200c457784af17fd00c606181e3014203640188b2681430074050849502761d9c368800b07b6029425d83b50c2604ac41781a508a6199c23540d983c6007406180a1062a03640898277099a1bcc1db82e903b210b45a98c3f16ad078e06180a1003a0eb406d81e300a607140e181a90992025451f8b0f071e001440489f680a7068c0d282cb05de014a0f1c01d01860eb405080d904ee025458882e903b21bcc1db8095085a2c6461f8b1a8187030c0f1811315e5078e061801d075a2c0c0f18b108187044c1228315003a0eb4110811304ba081c17a8095164e098412a87530cde030c3d742f5803a0eb44168113062a088412e8207012a098659384cd04aa1d4c2f887b08443044c12280a101b2007408983ad012a074c5a082d11675044e00e83ad082d041600980a0803b007458580a1003a003c27340a181420414190811306520cac1ed82f4820b028400e80af802213d2050c01d020a0eb45ea8105075a00745858221171a2a7412a80a110a62e72050c105075a00745b78221171a2c2c050830d179a1e4c13080af0006139a050c3ad0141088600e8105075a0fa45ce8b6f041f2c2c15184e7001229a20f2c4ed15b10416082801d153a105c3ba4105820a2c440828afd041e041411081e5071a2c5445c86ca871b08840f2810515e6051c0af838d000627da110c20f082e083c0828aff162a2bcc21681e31605083e082801d16150416082801d087a2f42082c105041e105c04a8b1e841f0414107839100622efc09d837f092a08821c8c0310489083e20b820e84430c24215842908a6115436882210255083e1c88441032602541e38009041d11061228095085a) (ReplayFast.packedGroup 6 0x102c2df8a6d000200240068a1b15ba1ee45dc40f597be17c400e8bc5092a2c3c22787430f861ccc187832d076e2f5c2da814881cf009c40581fd174e2e8c2ef85f11062175c240828101ea039c59440f5974e009c5d185f1003a2e6c0e780f301ea2c0c25e8117089e1d0c4428733061e0cb422b8b9f0b6a140c13e41fd803a1fec0fac12b16d907be5e9801d1792009c405801d03de2f845f28be9174a185c0ac8b1302aa113c26741ef82562dfa0f4c12b16f5078e5e78617173907861e0871a83430edc39781a083bf080440e418b826a062c09c41d581262b720e9c40d177d073e230893d0bf9073620885da81430804033c1570df20b4c033408f82ae09cc38280a080d301a414686d103fa023a033c06f00ce1cd40a941cb84020a620dfc44f108a1d0a0dac3e70a5104560da811506f9009e1f28201004e18ba08ac11500ca1be20a7c81d00dd009e035802702a5023e0338735011e21fc0a741b5818e0dea0d0c0f5037e03ba034c06f00d2095c1bb418f80ca031a06cc01d031e03640be418f82fa1254395418d8ece125409d86cd06fe0fd426b8181914210a206cc82f0ece125409d86cd0b5a03bc06583f481571bb4359839d01b2122c055843906ae0c4a0bec4950ece04ec36883f509e6032c26b835101de0ed4080841482e71cac0e483a30d2a089c0744021889e00820b2c2c30d66058e15a83d307e9052614a8376825704ac00181b6825704ac5018afd066a1d0c5bc412b82162daa092c37f0a99044e19a840280370e7416186ed056a0f4c137842106260d5c00d835902a5043e2b98104821700440db41058bbe14ea069c5df036601cc36240b781a61fc2025c0b70095040e1d1884681cb0ffc1ba40d9856a0f4c02740d387461cac0e480c984be152a061c40f063d02ee1bf868c81570b041ff8378810b0e3c47a4045831e050201dc91d104900c619680d8805306c4058402184aa1cc200ec031001e15840188013003a0084018880b04ba030c0078029001605f4002803b0f26034c081804517a22c2c50b8ad904aa043a022c005001e1e4c06980c3008a2c1c0e58b12808b0074014800f04aa093402283af021602141c486e70fee03242f88ade810b29bc0878a34808b2b54509840d020900ee0108031003a202c0be8005018600ec5858255025500ee00e80210062003c405800b02fa001401d81c50346076442a8b0d107a27da01dc41300762c344fb80ab0b5500ee2a282550ed21552018c03100760eac5df403b806200ec53980c309662f5201dc125006300740108029008a00c401d8113010a2bf45ba8b6f149e095405d8011036902ee5b583890e621fcc1b64085803a0084022802901ca004405d808481cb011408980e5004200c401d814916160a8450b41498d4e284c25989e0822700240db8045004200c434a81d901ca1a9c42a89f681cb000c0db8021000e00c4000800300760114042875103aa0d5422283b701ca036458540e582e6036612a8bf5122e16c2042c085161a2acc0b080e4810b0c342a24031808a008406c8113006202145b78bcf14d2090450b4085803a0f7c327843709221d9c20d82e6806300740148007010a2f445858bb504aa07340184085803a001c1ef864f086e101c2488767076a02140c6411381b2011400e80210052052408980bb02c62bf45878b0d13ee28fc0b286ac82c7044c00881b5008a095400e80210052044c05d8149008d044e0a480d9008a044c57e8b0f13ee090451f4113803a0084014804501b2052412a811316d62dd40f48b728227050c12e801d004200a40818113177229941208a1282930364003814903aa0edc0b18173960e0e9c51f41638292007401080d9000e011401482550ea211141b483af02860974081816302e60e1c3fb85f103dd05ce3988bde82c71cc45dd4149803a008406c800700060114014816302e62bf45878b0d029228fa0b9c1b504aa05cc44981e917b105ce17d8bd682c72dac5dc8a65176e05260b086ac81b3002406c80c309e904ae50b87691799036600e8021001200a400080d9017604ac57e8b0f15662c1c3a58b12825700740108029017601140da82550286097400e80210052040c20981138eb6042e1b48a1d14360e1c2f8818081b30114004800101b22bf45598b0d13ee0594072c6af1625036612a80d916e21da450140d984aa011e0a4875b10b9011600e8021008a202c57f4045803a00840148045101600ec5c6804714aa036450380e5017612cc5c440e5971e1eec104833d12662e5206cc01d1016295400e880b000e2e242598b8c808f0074010880b16ba00245618001140e032402387bb0d5e2e52023c01d0042202c5618b5d00522e4c3c980d302062e5405385f104761b92022c01d00420114023880b14aa281c0728b9116ba0074010802901b202ec3dd86ac808f042c00e8021101600745c683df0c9e10dc2488767008d042e00680d9003a00840fa87c904e6096c17186f50caa0be40d04045803a0084022880b01cb030c5c64045803a00840038001008a08a406ccb910e9e2e22022c80b171e2d745c88b89058a295201dc01d07be1d9c01d4021803a011406180d917aa00841f5826707e20d741968455177e01240858be2804303645d3804501862f540108b9717ce0394510840104a22de2072cbe703aa0edc0e740d9808a)))) (q (q (ReplayFast.packedGroup 6 0x6401f807500ee020406d8bbd0bbe26244c283c3177e02bc1c5838306e21bac2408485088a113c22384f1085218b42158692813f284c0408a1a80ef0f0c04f8077012f1ed45dc407787860da406d808100ee26144c48bbd11360dc42018bbf0906121422e8337117e18a407b823b012d027e5098a1b0f4e287203ac0750032006c01f809f019a2ed419a8b0b0e862f52066c13b06fe02d4057cbb9177a177c457868d049e2e6204fca1f142e286c09d837f0bbe14fc45781a90a16283203ac019003600fc03a8315013e0edc3b381f2813f0c543da817d176901d618a817d142d006600880188053142c0fb8543034e15a4354828b0621006600c803f013e02bc066807500520454274857915650456375844f0ac10336037850b035212243fc812880eb11a403a406f80de2c4c11980f7162102be008801e813f004401f8019078600a438d8168805300340cb401f8a1227ba00cc03f062a006401480ae8033006c01f8019003e027c0a780cd022a2f3a066c0110396029c0e8843f0199045608e81cb022904760d881d10022029c27a80cd892a0df41bd83e1019a0e6c08e84290bce11c4159414f97a600440e58ae114e21cec0488178813f2e945ce8ba10022072c56587cb14b9007e18a801f076e0f340f98be517be2e8c24a85df06ee00ce1bf88ae803f00cc00f8b11013e2c3a019c0331605007e04887c300222b8a00cc019003600fc0448bd30846007c0fb81a716160a040a783b70e2e17bc2eb414f8f862f5200fcbd3007e0c540f98bd1041a100c19c8011003d006600d803f062a287c50b80110396022401480a70a0a07444f08a1b0372006200fc0a7003d04960ac83c110c20c2c445831b088a12041bf832d085210ac2d085a30b6a14542ee852b0a962aba07bc3c3061621841b68481088a0dfc2148139026e033c21581a902b20cb42d085a30b6a14542ee85370a56152c58b40b5824a04ea00cc0190bbe1e2a044c495002203641bd825906a100a60a78164803700fc0148a83126e24ec4fd8b4100362cd45a1807d866a0c743a187b50f720c1c22d844b0c560ef42178664803700a45a0801b001a00445238579156d01de5dd808117a100a61238029016901d60088ae08053091c00d803f062a169c014809500ea2c1c12487070e560e8c26882870f822c3447e807680eb00fc00d85a7095600a403e809501122c1c19a8075016206a40d78a6f0d3e081203ac09500ea16a4586407580ea29c2044c19301522ee421f8a6d03a2102c19a80730f220224360407d8326206c08983e280ef1524102807c805300a400d407594d60514539401b807e03dc4fd8b2900ee006c25f8b3480372d0403b89fb1506004400d800d009a029c55b8b3d148e08ec2ef807303721b2403a878a81ef091c07b80b5807e025405a8b0a828b0ce40a2401f865a2f3456c823b0d5e056400f852b05261b8a0a7c2c3056a160c2c08563032103de01f84ab0b4e12fc236401b87d2006a077c33902de21f205ac3c30e8100fe00e8b6d039e002400e803f17360a8c53340518006285201fc01d153600fc27b8ad70012299c1f48bc1178e004405a8bb2807f00740e7803f00a2053a01fc003142a2a6c5338073029e1254008876702761b445d981a106fe16a45e1848907ea00fc06580f701dd073e00e84fe839b03bc06580a483970e7c09d40518da605f409d849504b2142c02880ee83431254368813b02fa0ed412c84bb01dd06760018aca829f0d1c59b410d89c62cda073c18308ea213a04fc1b110cd023e24a89f880cf29b45ef84671771009e405801d00ce009c5cd8bc3011e2854290801d16da000c0b8873a811f00745b6816f013e1c94533800902e1009e033802706d2023c100856501ce092c03b8117174e2e7c3a083b70ade17bc0864117850e045a037c0910a1d019e00e806f16da00745cd8067002e0a8c2904067803a2e6c0338119801213fa033c06705b2299a037c02706d2023c1008565023201dc2438371076e01bc16986f882330464047c02706d204ac0478077090e0c2c5d182870b7e29bc0048522811f04ac013808f17462f9c58887c301220edc56f814f0012076405e8a6e811f0f041858481011e0764365855f174e174c0ce41198402159408c802704e6077c0d0806e82930cd42e64117890e0732073c7ef0402072c0ef87d2804f039c0138b6f041e202c5ce4115803a2f040008009001a019650b8ad9176a1ee45e94027822a03d400e81171016019401381488223044459a414997962e9c5df8b43097e0a1c51080010b7e29ca013c117003a009c5cd8b99165212fc50680030865009e00e8027022e073c5e3841f054605243a241cf83d208ec0e782870b7e07bc0f1800914ca12fc4f041ef8002000c51a41e9827204dc0d7815902a607641a28b35097e125a0f1c23b0a0a12fc29941cf956e00241dd414989021cac533411581ea007408b880b00ca2ef45a08bc9174a12fc1438a1f0b7e01a60008a7080cb12543b3872b022a000c034806500cd045e013801a81eb00740fa40e783de039c07a812f0fde05640f18b6e81eb07bc0738bd517a2108c2f885d7050210140f780e7003a07a45ea8bd10be2108c2eb8281106212045e78b9d03620a1c6288b3915b2073c0798009097a07443d640e7804e202c00e81f501ce2f145d08be301ea) (q (ReplayFast.packedGroup 6 0x1f608f81c50352014c0078ad915ba017c51a405380160074061807d17922fa40188b12808b07140d281a3008a033402982750c3e20a2066c10701b101160e280a501ca011427d8767105e17ac30f854680fb030c03e80cd17921f045ed40cd80262ef2061c14f0186047c066807d038a068c0a181a5059603c41058013001e1404218810704ea0ab41c985c8820f125409d818f0ecd03c62c0884a8187030c21880f1178a02b453340f180fa03c40a2810681e312fc00289e08187030c03e801302a2125409d80f10da21d641da414f829e01f40be8bc3000a12fc50c417d80262eda0a7c14f02f9014e1be81c503460694029825f03d6167a0bec0c300fa05f4009815082fb1d9c00283b7002609ac18d414f823610c40028679142901160e281a304ea00140f682ed055e0112078c093166a12543b3869d0851029624880a48187004c5d9407d8016047c009807d17a629c45de8389003a2f2406181c50346119c40f8be503f62a92061cbd314e22ef400e8bc9029e00140c0407d802601f45da801d178200143dc8a1680fb004c061800f03760bdc03e40c380260074061817f14cd030e08f817d038a068c002882f00260614078818d06fe0e242e48bbb0e7a17ac1e084b501850636166888b177503c60ec81fb031a0dfc1c4820501e10636166881f1531061653287b913c105f60c28013001e05f20c2c00f002605e40c288c70825061638f82cd177104564fd81151201060e50a84991439060650d8a1f118e284a08fc00b023d05fe17b8bb2823f001408f417d94d22b645da8bd3028a2f3a0bcca3514e229b4532891f059905be0488b0482d7177c2d141678352050208fc11f068105960498b4082a3024c59a4145886202b208fc11f0253003c0e74125824a27ba08fc00f0252047c4f089ef142e0e241668a1e823f003c08f8129001e05140a88ad907e62ada0a2c0bf0252003c0a281518f72053e19a85cd17a5051656c8add07121f9c445836d15b62b7c1db823711760b6c2ff8493051904a625f8120824b024c4fd4121801e007a08fca350f7229c208ec88311120de208ac4950e6d01b62b7856b05b608d40364113803a05f2084c3730b220c6427e88810b9103de1128b1281bb20ac06e857a81e3284c41e8bb681cf115c11840cd837a061409140358a5609fc01a40b5978e1d7459b4029839600a201dc2ff0075009e0138018809302d402440cb87860dc205ac3e10b0215ec415847b116e0ffc41082c680930df402484d3117502be0a3847f00f102961f0837c813f160415a4089803a2db2037c21f0e720f84033c2cf0bfd00c622780310e8500fe2278834805b135408f4029892a00443b3813b07c20d441cd80a5023e0b8c0844019807e04ac014801900061692014c029003200fc03380890002027c016806f07d2039c1cb83c3074e1d54535406f807e006401480670112027c001806f09e900b60338019015e039c01f80190052019c044809f005a2ed2057c03f003200a40338089013e2ed41e1800114ca2edc01683e9177a2e640d7837103361fb42e9824b05922efa04fc001062a12543b3813b0d9a000c1db80c701960fd41f480e7013e1d542bf8b9e813f2ef45328ad50af22e62044c089003101ce28e8b3a80cf0064033807317420a8c0008a6c80e700a400c803f00e6027c04080af000229a2057c38f0f9e0c2404e800315b1027e5da83c30e360004532407380ce00a401f801900e6027c3e080af0a0e07643fe40af800215fa04fcba5000229740dc8c51033901ce0008b9905462992033c029007e006418a80731772000404f8bcf07861d545eb81830b9e019a04fc0010342000c0ea8b3c80e7006404f85cf0f6605fc0c18072813f0064014803f013e000405783150b7a1f1453480b917a502be5da807714c9027e000831503420226001807480fb149459a407787861c6a03ac34f08f901ce078825a8053001c00c401b8ec604e200cc01b01b600fc00c88f111de279c014807312022a645528aa70f6a1d0c18e83070f720efc1dc862d08b610bc278407380ea00644f3803f00ee2a945538145153e122454b80730e4a02f40ac81d908ea054203bc019154200fc00c89e700ea153c0148077152e06c44778aa50d1a041413686170f1e0e0c0b5816705060a1460c4077803201d4014850b03522a9402f8a290012314453d407580520da401f801913ce0c542de80750f6a2a6203ac02900322a8c01f8369062a16f455280750a5e004453d876318a21abc0d4812480eb2a8438d8073801a28a2014c019153a006c01f801913ce00a405a8a98805300440e58089154a29ec5148579152d006601f801900ea00a41e1807300fa1ed41e1875500ee286203ec3c31426079c5db807786da1bac1b8837f088a12042d74073807e00a41e18075003201cc3da802d97760f0c1b683710dd60dfc240844503a600b42144073942628741e18a2104321b2c2338a0d03b21a544f0402980ea006401f801b00ee027c01480b517a6264c4c780db00fa2f52014cbb5092a04ec395837f005229945cc8073035e010204fca13142e12543b3813b076e0f841bf83ff0eaa2864090818080ef006c03a8019007e01dc04f80b502262f4204fc03f17762efc44d8097889e2c1a03bc01b007e0c54509818d142d01d600c803f00ea0f0c04f80970036) (ReplayFast.packedGroup 6 0x2a5401c833b005e2e340278001039228240468a0a809f00bc5c684b706661734170403b805e2e341c3804f149a071401d404f838607245b24045805e2e3401c857707860db406586eb0eaa0dfc1c48481088a10a401e8877001200ea01ec00914b100e62c5802f171a2e4c1e0857700222184185836d088a12041bf891d08522e441ca85710ab217c45cb402f805e15dc008802f1712000c004801d007200bc52a8b91171602fc5034039808a00e400e802f17161f045c74039807200bc022803d01ea04d40ac804900b215c4027837b090201741408b970e8a2e4a02ec02f034e076402e404f807200bc022813906fe150c18481a50502013a02cc05906fe256418240398352015401780390742068c0d281d90afa151c0a6857100bb2e5c0598b92809f2e542cd8b93172e17c42eb4039805e035c01e8b95008a06a402a837f06120c141d081a5003a013c2be813f0a8e00e42b881330b3214645c7405580aa0dea027c1a50742013c0964039835206941408607034602dc19d80a501ca07b427d850308b2022c2be80990a960df43b3837f090210942138275060a0c2416685d905da0abc15585950b8a0cfc36386fd0fc6131c1fe803880ab03240d24045805e035c5c4403d805e0714009800b000a068c0d2800f003a2e5402280f1019a09d415685c906fe2e24166805c805f009c0178067004e028c08e803d00e203ec084403d803a009c041800501460154405811d010e044c0268aa501362aac51587d90bbe14ec01e853881372a841238a2713ca02fc0098a8480ab009c02a8113013503ee0bb80fa823f00244f64063803a018a08ac05315fd042e01181268213223414481c08207014c5b3410195fe008c58140b1803a2c2204dc071002611b400e800f021a1f040394071814602d40bd809b023a02c40bd85270c4a189c0e0401b80a6006c5b3406b9786299c5d98bc104d6173202dc175024501061db8041033201c402d81d900d62a5207dc6270a4d03b60138ac281d7008c5ce40e985422f2a06fcbc70be22f2a06ec0231715013e20c804e81af0e7409d80110421033e3e381b10edd00b6079802d01d9030e28185c7075102f600e8a9a803316940078018816b05ec05181c5016306942a980df028102be00780748157014c5b7409b83ee1dc404d81a7059e0a3a033c0a500cd026e013850b03ee069c312886b0e2d020e0058026805f028c41181c5034606940cf8083005e05dc0848140810707141a685c880cf020c28581f7034e1894033886c8133068c1ac854680b30d241bd404b80de012c0c48048809707e402581c700b2069201ac1590069020e097801880ff05ec2bd862701b901f60fd86d707ca03ac39b40799416000c564406385861acc055816280bb2b1425f89ec80af1a5408183a30e561c1c25880e902e6020c031402b843e075c2b54023803a006e00d8023005601745338057016a1254395807e80af006c03e802b00f2006c02e8a670056008c0c980991536015c20f8c128133299c16a807f8a421fac5e240799792014c0b88ad7180204e43a582cd178606a41758bc48047006c5e0805d003600ac03e84ad178a148420088691072008c5e381a903b20b5c5e1405d80362f2401581af18a22b5c015801b0e4a057c028402b80a6006c5b64025881210d200dc07d01c2009400d80090055015e0808495039900ae070807d004a006c01584bf00020492015c495000212fc3958a1f13de1d2c50d401b803600ac25f8057035e20dc00189e680af28a40ee883705fa10fc53580af09ba29ba015c05500360bfc00184bf13c206bc08580b1022a01e200dc0530056006c0d78056803720dc00d405794e228d411686af023610c41f685a102b2210c535402b8186005c0158057035e16fc06b813880af28d404984968057125439b802a804b01f407080250012015c53481af10d2000c50b40578132017403f8a73000627840af8bf5147d009603e80e10136009456c8bd30f72000450b402580fa038404d807d01c200dc00080570eb60094232405780fa038417f81830a0a27bc6008139026e015c0c0409b83ca026c02ec1dd106e0f0c06580cf103e304c4298897017a06b40d5805d093a1314198832f0576099446988cf0cb9026e07d809b00fd03ee061801705fe014c0bc822d0932300409c813714de015e02b851a81c3014c07a407f835e1c941d383890082010c40c85bf10d204e40ad83b900fe038424f829d030e03ea04dc1af0712010c04d813880fb014c03e8bbf16d62ef408f855102be2fd4583411f80a62dac0d7857910d22b540018a1280fb001c03e8011001a030a085c65110d22872061c01f02be1c940cb407d80a6042a015c197047e00aa036c053036d01660f6816c80a70074005805900a6003c56b4059800a01640098053001e27bc25f8ad480b3003c02c805315c10166002800f00a6004c02c8ad7001e014c0a24059801e014c56b807d001e004c029806d15b2047c19d800f00a6030c02c8053001e053c0a483c30f6a1bac065836d03ce1114240837f0b5e2b9a0a4c14914f9053e0a48ae880b327c402c89e28187276451b8269144901b60098053001e030c08f800f00a6053c03b871b076e054405f806d14f905464f1806d83f601b20a7c9d90f5228da0a2cad9146a2b7c2338ad481872b9451c80bf13e5))) (q (ReplayFast.packedGroup 6 0x263c4c98bd317aa1d1433287b90e860a1c315403f80a2009c01f85530496009c0bd8bbf037e2c1a01fc051176e00fc5de8bbf03a6025c399403f804e01440028bbf142601fc5db803f160d00c600a8041173a00c41db876708a100c600a800316ce01440188b98808300540288b9900062d9c018801500062d9c00e801b17020edc1e083c3174600643f7856504022e940bd824b0ade2e9c5cf85ef059100c63da80051419000e02880150006008c5cc8ba5174e00c45cf8161066624ca018c003004600545d38131004e00c4080400380c204c40138051003a000c5c68b89008e29540d7838900820e9a023c0010012011a001c0510262009c0308b890262009c25f8a070002000c08540618262009c00a8b8080a3001c028801500ba01542b3405d8022008c5658a0d174a057c35740578262009a028c05100ab004c013405181c2012e0098b5c809300740334047972a2e245618b8b0f72281a01ac4bf143e286408d89ee805f1d541e18018805700540088ad2805304c40138021802a007406e8b9a802f110c00ac01500422c4a00ac02f001200a400b802b0042005451f8467074e0e2405c8b11076e0c143f38b0f162a0cb418b846f161900be00b82ff005200845598c510e960f4416681a9161e2c341bf82050069005e0238029002e00840178ab30d5e057c00389f6808f0044017c021160d00ae05880218056005c0178029003a024402e88b30006008450a402f802e005400e802b005e09540628bcb10c22f9a017c017002a0244015805d001200a4024804b003a1d6c028802f14e6119c5f3402f889e005c014875b003a16cc06f801510c203e2015c0170122007401584ff0ac211940a5844f0f8607643ff85b28057005c014802f001200ac12a8003144100ae00b8053029607640d381a30a22011c02a860d0055011e001804680ab1ce40eb85688097005c014801d177e2ecc12a82fb00622eda024c01700520074008809100a605c42b08465089e224c23985c08053038400b4015802e014c07a804b002a00a4008800d0092001c04f802f1436287c4f787cb13c1012600b802f061a001c50c4029802e015c0148bbf10aa2c1a014c04b005e00a40268055002e012c0248029009a092402b814b01ee1d2c001846480af005c014804b002a0294024805702ba056c0ec81a3034e14440d486030ade15a41db8571063e0c6c22e8059009a0cbc09c828f0572092434b853b0a7a0a7c25385df133a0b945f44059977a04145dc4057802e051c0ec86e10345012600a804b002e015c024806f02b2203a02bc04b002e00a4017830d14322edc026800300e5005601480150043005c0178a21143a00844fb40158096000c00a405593ee02544fd404d8ece04ec24a83b706fe0c7c07f83088097012c00b804d061a2f32026c01700522f540188b0a809702ac00b4029803a2f0400e8029002a012c0018a151612005c00e80e88097005c02980888053005c029801d00fa03d4026802900962f145d98bc90e9602e456b800914cd012e00b805301ea1a9c00b805301ea007450a804b061a2f0a026c54f003a0d1c2664035809a00d400b8be704aa2c4201ac04d002e00d402e814b03b22f940d181a918a1013600e80350826013400a8bc1002e0174353852107120b345e4404d802e00540268bd500422c2a026c035082601741e0807b0f6a0e9c28d83c10f6a0e9c026831b065a08ec2188c510b421abc0d485b502b2068c29681d90ab901360348a1e806b01b400b4015802e014c0db804d00c6005c02e80590286015c0298055091e1d9c09d8495020e031c16081a300c20c340d48c51026a005401a8bda80ab0134031805d011606a402a403586b600d202ac017034601540ec837f029601c410e8255079d01c6184843100e22154060407181262d62026c04d00e2007406c810c80e3013400b805d00a606dc396802f178a28540038bb30e962f22026c071009a005c029812b00ba1a9c04580990146154404d874b0002286a051c09303722cf204dca650e9629b204ccbe1143e06e4034408b98a20592038c04d002e014c09580d90ece04ec24a83b707aa0dfc186831f06361a9c222832d085208c4215879708ee0ed4184827d0a3d013600b80530256017402684690f9605a2026c01700a6029c026805d025601c411d8139035205a40d285df02d6076c04e839f073603f437f407180ba024c53881cb1681017600e8ad7002e2b7c57180211565016606c8074805f1a9c00b401f883a163a00bc01700ba00bc27a401780b2001402e8059002e007c03880b5003a05a427f87a9087501c600e805d00b2007c00581970026104c2ab85cc80cf2c2c50b8bcd17aa00fc5e0405d801e01660138016808b01140bd81b510a2030c48c404f8a06171a022c0fb0c4e21441d4403d823e277201dc03d158d00e652a800901d9005e00e8b8b0ace2e2401c802f171a011454a86d706760a040d48017066a1ed4182830706d60e2401d8139172a166c2ec4017802e000c50340178072011454a86d706760aa40fd802f171a005c5ca804f00b227b40028001005628c41db83a680b306a40178b8d0862314418483890075013e00b8039172a011454a81fb005e2e343da87a90f720edc10f8ac8802f011454a8039067606a40178b8d009e005c19a83050b9a062c01d404f808a) (q (ReplayFast.packedGroup 6 0x822008c011001e06c46284013801e04c4076400f800a03d4029800f1586024408a400f800a03d4029804b0026014c004800e802700140204011802a00145c040018002004c0088053002a2d9a000c011002a010c00b8013000200a200bc01d0062004e0118011800a000c5c88013000200140088003002a2e5400b8b5b019e007c00a80050026005c5ad800114a6000c067805f1729005e00b801b000a012a00fcb8d017618ba00dc005172a004400d8b8d0c5e177c019401b800200145ca88ad14a9003e002800e8027004c00280031722005e0028001001f2e24005c00514aa00940104001800a0054000800f00a60404009800a801f00dc0028003002a003c5c08b9116ba06c45ca8c510071003e0078001002e0014001801501d600840118ba1141a1ea45cc40178002005400e805d0035003e00882b70002001400a81010042002c0118b99097e2832005c00500422e5c5038195171100160088027001e05ec00287ef0016020c02a8003002a00745338b9b142a2f1405e8bb3071e2312005c0270016005c02a801500062e645dc8bbd14ca06cc0cd868d00be0f8c1bf813b1769005e00f8335002e29cc3a18a3e802f0cd417f8003004a005c59e8305009a1c7a00fc027000a000c4f080251435003e0138005001e007c0138005001e000c005801300220dec36883b509f600741be83e101cd007e24a80af004d003e013800b002202840138003002600440f8800f00160074043802b02ae05540ff813d06be01ac032801f0ee612f415680f300e900ae013800f002207c40058087005a000c009801d00d601940158153027a007c2f385e909e613f417185ff18820fbc2b6402b802a07641018167005500b60168074803f000c00e801f00d600bc54f808117ad00ae0cc802a805b038c0168279048500b6008856505c60ac4153802c8057005400e8b9f17362b2c5cc811b1749007e00180151732284c5dc8a65177a034c54c4011806a00ac01f801f0022213c0018b91000e2e24012800114a90046022803f006a000c01d8047007a2e445c98b8d0782012409581b10f6a2e240088b9518a22b0a024c035007e000c01d8047007a2e345c880130f522e2201dc03f003e00ac01d8a06808f00d425f8046807b007c01e4047807e007c015804700762e22023c055008a003400880130215011601f801f0056005401d8b80807f008c022803f0012008c02280151732007400d800317422b2c3a58ba4808b007400a801b0087001c02e401f803e097201fc0350053000c00a8ba1173200a452e4035806a008401ec02b0077154c01340358042007e0158003004e05ec022805b028209c40da801f009e163a00fc1b5003e14aa015c003005600745e2801d00562f1c00e802b006a2f0c009801d179215cc0018015001a23240824035805600d400e8118806b00d40158003003a2f145d98a67178e2f0c0d98084806b00ac00e8031802a2e6a015c03100aa00d40018bb90062009c005803f005600d40018bb714ca15cc0d98058806300d40218b89006204c4021804a806300fc0018047008604ac00a8031019e31445c787f9021e01e2018c047008600ac0958037000200c40d88c5100761fe401e4047972a010e011802a807f00ac0238055006a2eea015c03f0056004c095403f805604ac01f8035002a2eb45d780150016297c0018bab03c22ea400785df159a084c1bf809302762caa015c035007e015c00a8043173200540b7802a808700540218bad170e058400886af15a1010e001801500862eac5c1816101de1ab42a0404380060054021805100c22e14003804880c305840088003002a1abc3568ace80a3294c0b080110d5e28ca021c001000600540218b85009303bc5024043802a017201fc015173d00d601f80350b262c3201fc035007e29aa01ac035007e0bfc0018015003a0ccc0218049004e00141b0808d0fce0dfc028806100c615cc5374063802a145c031813b0e2a02a440a406394f216dc53b40618b1a08bc02d405193be12fc5314049802a297452a805308be04aa023c0231725010e01a800b0256023401380430f822e32021c1610a6900d601f80350006002c536404180a600c201ac003004e00d45c8403f807e009c012800317ae2f7c0208005097e286a020c07b179d00fe01280031722009401ac003002a008c5d04025805206cc1c7868d004900a6012838f002e00dc00a80290902010401f80b90086125401a8b248087040c5c64041871e0dba01fc0270052005c00a80bf000a023c508403580060054029870d0d1900a60148429088a009400a86fb01720352014c38f114100960128015174900961c781b3008602b400b80d1054a0e3c1828331013a12940124017802e00a41c781b309de066a018c003172100a606d80030491006600a8b028007000c00e801900522db200cc1290007000c00e8015003600645cb805117122d740028a07066a1d0c08040198082006404a8b11003200fc0188027000a014403f800f006a045c0324019804e002c013804100a2007400c8b3f168601fc0884019807e009c02080050032287453783350b9a01345e84019804e001403f80a1007e009c0028019009a0124134802f143101060138005008204840134041807e00c419a83050f6a0c1c1fd83c1079610ac250831d088a116c2148481097e) (ReplayFast.packedGroup 2 0x2c0078009000a21a400a8011141a00040038b99003201341d8400180020044005800500060054075808100ee2e640068a5c8013000c00781b90022005452e80190012172a000c0150002004454b4005800a0082001c003002a2e84008c023001700140018b91002e002c0028b95002200240094017800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24331 : (runProg 6 (evenMask 217) (s24331,get4 s24331 0) p24331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h53 h61 h66 h75 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u57 := (R u121 Z2893 121)
  have u122 := (R u121 (R u113 (R u105 Z2927 105) 113) 121)
  have u123 := (R u121 (R u113 (R u105 Z2933 105) 113) 121)
  have u125 := (R u121 (R u113 (R u105 Z2936 105) 113) 121)
  have u89 := (R u121 (R u113 (R u105 Z2939 105) 113) 121)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s24331 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5686,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1193,Z6789,Z1193,Z1193⟩,(R u48 Z2039 48),(R Z3261 u125 125)⟩,⟨⟨Z379,Z5860,Z379,Z379⟩,⟨Z1466,Z7070,Z1466,Z1466⟩,Z2295,Z3710⟩,⟨⟨Z702,(R Z6160 u122 122),Z702,Z702⟩,⟨Z1723,(R Z7326 u75 75),Z1723,Z1723⟩,(R u112 Z2480 112),Z5137⟩,⟨⟨Z1024,(R Z6484 u122 122),Z1024,Z1024⟩,⟨Z1925,(R (R Z7567 u25 25) u89 89),Z1925,Z1925⟩,Z2867,Z5436⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5744,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1221 32),(R (R (R Z6837 u25 25) u89 89) u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2076 112),Z3394⟩,⟨⟨Z472,Z5956,Z472,Z472⟩,⟨(R u32 Z1533 32),(R (R Z7123 u25 25) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2359 48),Z3831⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6244 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,Z7401,Z1796,Z1796⟩,Z2672,Z5314⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R (R Z6528 u25 25) u89 89) u123 123),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1958,(R (R Z7638 u25 25) u89 89),Z1958,Z1958⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5487⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5778,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1355 u89 89) u122 122),(R Z6927 u75 75),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,(R u105 Z2171 105),Z3458⟩,⟨⟨(R u9 Z524 9),Z6035,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1576 32),Z7210,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2402 48),Z4802⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6319,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1840,(R (R (R Z7441 u25 25) u89 89) u122 122),Z1840,Z1840⟩,Z2774,Z5372⟩,⟨⟨Z1126,Z6616,Z1126,Z1126⟩,⟨Z1989,(R (R Z7697 u25 25) u89 89),Z1989,Z1989⟩,Z3078,Z5565⟩⟩,⟨⟨⟨Z335,Z5816,Z335,Z335⟩,⟨(R (R (R Z1412 u75 75) u89 89) u123 123),Z6973,(R (R (R Z1412 u75 75) u89 89) u123 123),(R (R (R Z1412 u75 75) u89 89) u123 123)⟩,(R u48 Z2249 48),Z3616⟩,⟨⟨(R u9 Z624 9),Z6088,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1642 32),(R (R (R Z7245 u25 25) u89 89) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2437 112),Z4969⟩,⟨⟨Z993,(R (R Z6408 u25 25) u89 89),Z993,Z993⟩,⟨Z1867,Z7492,Z1867,Z1867⟩,Z2822,Z5413⟩,⟨⟨Z1163,(R (R Z6720 u25 25) u89 89),Z1163,Z1163⟩,⟨Z2017,(R (R (R Z7724 u25 25) u89 89) u122 122),Z2017,Z2017⟩,Z3176,Z5636⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5702,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1198,Z6812,Z1198,Z1198⟩,(R u48 Z2047 48),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z401,Z5864,Z401,Z401⟩,⟨Z1500,Z7074,Z1500,Z1500⟩,(R Z2317 u41 41),Z3758⟩,⟨⟨Z723,Z6186,Z723,Z723⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R Z7344 u25 25) u75 75) u89 89),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2485 112),Z5208⟩,⟨⟨Z1035,(R (R Z6495 u25 25) u89 89),Z1035,Z1035⟩,⟨Z1931,(R (R Z7578 u25 25) u89 89),Z1931,Z1931⟩,Z2878,Z5440⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5751,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u96 Z1236 96),(R (R Z6890 u25 25) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u105 (R (R Z2131 u73 73) u97 97) 105),Z3401⟩,⟨⟨(R u66 Z499 66),(R Z5968 u75 75),(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u96 Z1547 96),Z7139,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2363 48),Z3860⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7423 u25 25) u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R (R Z2677 u114 114) u115 115),Z5336⟩,⟨⟨Z1095,Z6552,Z1095,Z1095⟩,⟨Z1970,Z7644,Z1970,Z1970⟩,Z3009,Z5505⟩⟩,⟨⟨⟨Z287,Z5782,Z287,Z287⟩,⟨(R Z1359 u122 122),Z6936,(R Z1359 u122 122),(R Z1359 u122 122)⟩,Z2199,Z3464⟩,⟨⟨Z567,Z6048,Z567,Z567⟩,⟨(R u96 Z1599 96),Z7222,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2407 48),Z4836⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6356,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1846,Z7448,Z1846,Z1846⟩,(R (R Z2783 u114 114) u117 117),Z5377⟩,⟨⟨Z1131,Z6660,Z1131,Z1131⟩,⟨Z1993,(R (R (R Z7702 u25 25) u89 89) u122 122),Z1993,Z1993⟩,(R Z3103 u123 123),Z5586⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5827,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),(R (R Z6984 u25 25) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2260 48),Z3620⟩,⟨⟨Z654,(R Z6108 u75 75),Z654,Z654⟩,⟨(R u96 Z1646 96),Z7252,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2462 48),Z5001⟩,⟨⟨Z1002,Z6428,Z1002,Z1002⟩,⟨Z1871,Z7503,Z1871,Z1871⟩,(R (R Z2835 u115 115) u117 117),Z5417⟩,⟨⟨Z1175,Z6738,Z1175,Z1175⟩,⟨Z2021,(R (R (R (R Z7730 u25 25) u89 89) u122 122) u123 123),Z2021,Z2021⟩,(R (R Z3206 u122 122) u125 125),Z5652⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5707,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u32 Z1206 32),Z6821,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2061 112),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5869,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R (R Z1517 u89 89) u125 125),(R (R Z7084 u25 25) u89 89),(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,(R u105 Z2332 105),Z3762⟩,⟨⟨Z747,(R (R Z6191 u25 25) u89 89),Z747,Z747⟩,⟨(R u66 Z1756 66),(R (R (R Z7349 u25 25) u75 75) u89 89),(R u66 Z1756 66),(R u66 Z1756 66)⟩,Z2646,Z5236⟩,⟨⟨Z1041,(R (R Z6502 u25 25) u89 89),Z1041,Z1041⟩,⟨Z1945,(R (R Z7583 u25 25) u89 89),Z1945,Z1945⟩,Z2891,Z5454⟩⟩,⟨⟨⟨Z186,Z5760,Z186,Z186⟩,⟨(R u96 Z1244 96),Z6904,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2156,Z3434⟩,⟨⟨Z504,Z5992,Z504,Z504⟩,⟨(R u96 Z1557 96),(R Z7175 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2377 112),Z3875⟩,⟨⟨Z883,(R Z6280 u75 75),Z883,Z883⟩,⟨Z1820,Z7429,Z1820,Z1820⟩,Z2748,Z5359⟩,⟨⟨Z1102,Z6572,Z1102,Z1102⟩,⟨Z1974,Z7655,Z1974,Z1974⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5531⟩⟩,⟨⟨⟨Z293,Z5787,Z293,Z293⟩,⟨Z1378,Z6950,Z1378,Z1378⟩,Z2214,Z3515⟩,⟨⟨(R Z612 u75 75),(R (R Z6058 u25 25) u89 89),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1603 96),Z7234,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2429 112),Z4899⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6372,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1852,Z7475,Z1852,Z1852⟩,Z2795,Z5389⟩,⟨⟨Z1144,(R Z6680 u122 122),Z1144,Z1144⟩,⟨Z2004,(R (R Z7708 u25 25) u89 89),Z2004,Z2004⟩,(R u61 Z3115 61),Z5614⟩⟩,⟨⟨⟨Z353,Z5835,Z353,Z353⟩,⟨(R u96 Z1440 96),(R (R (R Z6989 u25 25) u89 89) u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2274 112),Z3658⟩,⟨⟨(R Z667 u73 73),(R (R Z6127 u25 25) u89 89),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1651 96),(R Z7295 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2471 48),Z5055⟩,⟨⟨Z1014,(R Z6444 u123 123),Z1014,Z1014⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7516 u25 25) u89 89),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2840,Z5427⟩,⟨⟨Z1181,Z6754,Z1181,Z1181⟩,Z2026,(R u61 Z3222 61),Z5668⟩⟩⟩,⟨⟨⟨⟨Z158,Z5715,Z158,Z158⟩,⟨(R u32 Z1215 32),(R (R Z6833 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2070 112),Z3335⟩,⟨⟨Z459,Z5906,Z459,Z459⟩,⟨(R u32 Z1522 32),(R (R Z7118 u25 25) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2348,Z3827⟩,⟨⟨(R Z772 u75 75),Z6220,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z7386 u75 75) u123 123),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5265⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R Z6516 u25 25) u89 89),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1953,(R (R Z7633 u25 25) u89 89),Z1953,Z1953⟩,Z2962,Z5479⟩⟩,⟨⟨⟨Z261,Z5771,Z261,Z261⟩,⟨Z1322,Z6909,Z1322,Z1322⟩,(R u105 Z2164 105),Z3452⟩,⟨⟨(R u9 Z515 9),Z6012,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1572,Z7192,Z1572,Z1572⟩,(R u112 Z2388 112),Z3882⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R Z6306 u25 25) u89 89),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1828,(R (R Z7436 u25 25) u89 89),Z1828,Z1828⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5368⟩,⟨⟨Z1114,(R Z6592 u122 122),Z1114,Z1114⟩,⟨Z1978,(R (R Z7692 u25 25) u89 89),Z1978,Z1978⟩,Z3055,Z5550⟩⟩,⟨⟨⟨Z309,Z5812,Z309,Z309⟩,⟨(R (R Z1408 u89 89) u123 123),Z6965,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,Z2242,Z3564⟩,⟨⟨Z617,Z6064,Z617,Z617⟩,⟨(R u96 Z1607 96),(R (R Z7240 u25 25) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2433 112),Z4928⟩,⟨⟨Z989,(R Z6392 u122 122),Z989,Z989⟩,⟨Z1860,(R (R Z7486 u122 122) u123 123),Z1860,Z1860⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5405⟩,⟨⟨Z1148,Z6714,Z1148,Z1148⟩,⟨Z2010,(R (R Z7719 u25 25) u89 89),Z2010,Z2010⟩,(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),Z5628⟩⟩,⟨⟨⟨Z366,Z5849,Z366,Z366⟩,⟨(R u96 Z1450 96),(R Z7014 u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2281 112),Z3677⟩,⟨⟨Z692,Z6140,Z692,Z692⟩,⟨(R u96 Z1656 96),(R Z7302 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2475 112),Z5116⟩,⟨⟨Z1018,Z6464,Z1018,Z1018⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z7520 u25 25) u89 89) u123 123),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2862,Z5432⟩,⟨⟨Z1189,Z6781,Z1189,Z1189⟩,Z2030,Z3236,Z5681⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5692,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1195,(R (R Z6795 u25 25) u89 89),Z1195,Z1195⟩,(R u48 Z2041 48),Z3264⟩,⟨⟨Z380,Z5861,Z380,Z380⟩,⟨(R u61 Z1475 61),(R (R Z7071 u25 25) u89 89),(R u61 Z1475 61),(R u61 Z1475 61)⟩,(R u61 Z2303 61),Z3715⟩,⟨⟨Z704,(R Z6164 u123 123),Z704,Z704⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z7332 u25 25) u75 75) u89 89),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,(R u112 Z2481 112),Z5164⟩,⟨⟨Z1025,(R Z6488 u123 123),Z1025,Z1025⟩,⟨Z1927,Z7568,Z1927,Z1927⟩,Z2870,Z5437⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5747,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u96 Z1229 96),Z6842,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u105 Z2110 105),Z3395⟩,⟨⟨Z475,Z5960,Z475,Z475⟩,⟨(R u32 Z1534 32),(R (R Z7124 u25 25) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2360 48),Z3832⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z6249 u25 25) u75 75) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),Z7406,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2673,Z5323⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z6536,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1960,(R (R Z7639 u25 25) u89 89),Z1960,Z1960⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5491⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5779,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1356 u89 89) u122 122),Z6932,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,(R Z2188 u122 122),Z3460⟩,⟨⟨(R u9 Z525 9),Z6036,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1577 32),(R (R Z7216 u25 25) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2403 48),Z4804⟩,⟨⟨Z936,(R Z6340 u122 122),Z936,Z936⟩,⟨Z1843,(R (R (R Z7442 u25 25) u89 89) u123 123),Z1843,Z1843⟩,Z2776,Z5373⟩,⟨⟨Z1127,(R Z6620 u122 122),Z1127,Z1127⟩,⟨Z1990,(R (R Z7699 u25 25) u89 89),Z1990,Z1990⟩,(R (R Z3099 u122 122) u123 123),Z5581⟩⟩,⟨⟨⟨Z336,Z5820,Z336,Z336⟩,⟨Z1413,Z6974,Z1413,Z1413⟩,(R u48 Z2254 48),Z3617⟩,⟨⟨Z628,(R Z6092 u122 122),Z628,Z628⟩,⟨(R u96 Z1643 96),(R (R (R Z7246 u25 25) u89 89) u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2456 48),Z4983⟩,⟨⟨Z997,Z6412,Z997,Z997⟩,⟨Z1868,Z7495,Z1868,Z1868⟩,Z2823,Z5414⟩,⟨⟨Z1164,Z6731,Z1164,Z1164⟩,⟨Z2018,(R (R (R Z7725 u25 25) u89 89) u123 123),Z2018,Z2018⟩,Z3184,Z5640⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5704,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1199,Z6813,Z1199,Z1199⟩,(R u48 Z2048 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z403,Z5865,Z403,Z403⟩,⟨Z1506,Z7076,Z1506,Z1506⟩,(R u105 Z2326 105),Z3759⟩,⟨⟨Z735,Z6188,Z735,Z735⟩,⟨Z1749,(R (R (R Z7345 u25 25) u75 75) u89 89),Z1749,Z1749⟩,(R u112 Z2487 112),Z5209⟩,⟨⟨Z1036,(R (R Z6496 u25 25) u89 89),Z1036,Z1036⟩,⟨Z1932,(R (R Z7579 u25 25) u89 89),Z1932,Z1932⟩,Z2887,Z5441⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5757,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u96 Z1238 96),Z6892,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2136,Z3403⟩,⟨⟨(R u66 Z500 66),Z5980,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u96 Z1548 96),Z7140,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2364 48),Z3861⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6270 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7424,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R (R Z2678 u114 114) u115 115),Z5337⟩,⟨⟨Z1096,Z6556,Z1096,Z1096⟩,⟨Z1971,Z7647,Z1971,Z1971⟩,Z3018,Z5506⟩⟩,⟨⟨⟨Z288,Z5784,Z288,Z288⟩,⟨Z1360,Z6941,Z1360,Z1360⟩,Z2206,Z3465⟩,⟨⟨Z588,Z6052,Z588,Z588⟩,⟨(R u96 Z1600 96),(R (R Z7227 u25 25) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2409 48),Z4848⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R Z6360 u25 25) u89 89),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1847,Z7449,Z1847,Z1847⟩,(R (R Z2785 u114 114) u117 117),Z5378⟩,⟨⟨Z1140,(R Z6664 u122 122),Z1140,Z1140⟩,⟨Z1994,(R (R (R Z7703 u25 25) u89 89) u123 123),Z1994,Z1994⟩,(R Z3104 u122 122),Z5597⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5832,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),(R (R Z6986 u25 25) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2261 48),Z3653⟩,⟨⟨Z660,Z6120,Z660,Z660⟩,⟨(R u96 Z1647 96),Z7253,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2463 48),Z5028⟩,⟨⟨Z1003,Z6432,Z1003,Z1003⟩,⟨Z1873,(R (R Z7512 u25 25) u89 89),Z1873,Z1873⟩,(R (R Z2836 u115 115) u117 117),Z5418⟩,⟨⟨Z1177,Z6742,Z1177,Z1177⟩,Z2022,(R (R Z3207 u122 122) u125 125),Z5653⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5712,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u32 Z1209 32),(R (R Z6829 u25 25) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2064 112),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5870,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R (R Z1518 u89 89) u125 125),Z7085,(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,(R u105 Z2334 105),Z3763⟩,⟨⟨Z748,Z6204,Z748,Z748⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R (R (R Z7350 u25 25) u75 75) u89 89) u122 122),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2647,Z5242⟩,⟨⟨Z1042,(R (R Z6503 u25 25) u89 89),Z1042,Z1042⟩,⟨Z1946,(R (R Z7584 u25 25) u89 89),Z1946,Z1946⟩,Z2892,Z5464⟩⟩,⟨⟨⟨Z187,Z5764,Z187,Z187⟩,⟨(R u96 Z1245 96),Z6905,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2158 u41 41),Z3436⟩,⟨⟨(R u66 Z505 66),Z5996,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u96 Z1558 96),(R (R (R Z7177 u25 25) u75 75) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2385 112),Z3878⟩,⟨⟨Z894,(R (R Z6284 u75 75) u122 122),Z894,Z894⟩,⟨Z1821,Z7430,Z1821,Z1821⟩,Z2749,Z5360⟩,⟨⟨Z1105,Z6580,Z1105,Z1105⟩,⟨Z1975,(R (R Z7688 u25 25) u89 89),Z1975,Z1975⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5543⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5788,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1379,Z6959,Z1379,Z1379⟩,(R u105 Z2217 105),Z3528⟩,⟨⟨(R Z613 u75 75),(R (R Z6059 u25 25) u89 89),(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1604 96),(R Z7235 u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2430 112),Z4900⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6380,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1853,(R Z7477 u123 123),Z1853,Z1853⟩,Z2796,Z5393⟩,⟨⟨Z1145,(R Z6684 u123 123),Z1145,Z1145⟩,⟨Z2006,(R (R (R Z7709 u25 25) u89 89) u122 122),Z2006,Z2006⟩,(R u61 Z3121 61),Z5616⟩⟩,⟨⟨⟨Z354,Z5836,Z354,Z354⟩,⟨(R u96 Z1444 96),(R (R (R Z6990 u25 25) u89 89) u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2275 112),Z3660⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6130,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),(R (R (R Z7296 u25 25) u75 75) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2472 112),Z5056⟩,⟨⟨Z1015,(R (R Z6452 u25 25) u89 89),Z1015,Z1015⟩,⟨Z1899,(R (R Z7517 u25 25) u89 89),Z1899,Z1899⟩,Z2841,Z5429⟩,⟨⟨Z1185,Z6756,Z1185,Z1185⟩,Z2027,(R u61 Z3223 61),Z5669⟩⟩⟩,⟨⟨⟨⟨Z159,Z5716,Z159,Z159⟩,⟨(R u32 Z1216 32),(R (R Z6834 u25 25) u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2071 112),Z3337⟩,⟨⟨(R u9 Z465 9),Z5930,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1530 32),(R (R Z7119 u25 25) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2349 48),Z3828⟩,⟨⟨(R Z773 u75 75),(R Z6224 u122 122),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z7390 u75 75) u123 123),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5269⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R Z6520 u25 25) u89 89),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1955,(R (R Z7634 u25 25) u89 89),Z1955,Z1955⟩,Z2965,Z5480⟩⟩,⟨⟨⟨Z262,Z5773,Z262,Z262⟩,⟨Z1327,Z6912,Z1327,Z1327⟩,(R u105 Z2166 105),Z3454⟩,⟨⟨(R u9 Z516 9),Z6016,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1573 32),Z7194,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2389 112),Z3885⟩,⟨⟨Z920,(R (R Z6307 u25 25) u89 89),Z920,Z920⟩,⟨Z1832,(R (R Z7438 u25 25) u89 89),Z1832,Z1832⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z5369⟩,⟨⟨Z1121,(R Z6596 u123 123),Z1121,Z1121⟩,⟨Z1981,(R (R Z7693 u25 25) u89 89),Z1981,Z1981⟩,Z3066,Z5562⟩⟩,⟨⟨⟨Z310,Z5813,Z310,Z310⟩,⟨(R (R (R Z1409 u75 75) u89 89) u123 123),Z6966,(R (R (R Z1409 u75 75) u89 89) u123 123),(R (R (R Z1409 u75 75) u89 89) u123 123)⟩,(R u48 Z2243 48),Z3566⟩,⟨⟨Z618,Z6068,Z618,Z618⟩,⟨(R u96 Z1608 96),(R (R Z7242 u25 25) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2434 112),Z4929⟩,⟨⟨Z990,(R Z6396 u123 123),Z990,Z990⟩,⟨Z1864,Z7489,Z1864,Z1864⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5409⟩,⟨⟨Z1152,Z6716,Z1152,Z1152⟩,⟨Z2014,(R (R (R Z7720 u25 25) u89 89) u122 122),Z2014,Z2014⟩,(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),Z5629⟩⟩,⟨⟨⟨Z375,Z5852,Z375,Z375⟩,⟨(R u96 Z1456 96),(R (R Z7042 u25 25) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2285 112),Z3679⟩,⟨⟨Z694,Z6148,Z694,Z694⟩,⟨(R u96 Z1657 96),(R (R Z7304 u75 75) u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2477 112),Z5122⟩,⟨⟨Z1019,Z6472,Z1019,Z1019⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z7531,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2864,Z5433⟩,⟨⟨Z1190,(R (R Z6782 u25 25) u89 89),Z1190,Z1190⟩,(R u48 Z2032 48),(R (R Z3258 u123 123) u125 125),Z5682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5697,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1196,Z6806,Z1196,Z1196⟩,(R u48 Z2044 48),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z386,Z5862,Z386,Z386⟩,⟨(R u61 Z1481 61),Z7072,(R u61 Z1481 61),(R u61 Z1481 61)⟩,(R u61 Z2309 61),Z3719⟩,⟨⟨Z706,Z6182,Z706,Z706⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z7340 u75 75) u122 122),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2482 112),Z5189⟩,⟨⟨Z1028,(R (R Z6493 u25 25) u89 89),Z1028,Z1028⟩,⟨Z1929,Z7573,Z1929,Z1929⟩,Z2872,Z5438⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5748,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u96 Z1232 96),Z6884,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u121 (R u105 Z2115 105) 121),Z3397⟩,⟨⟨Z478,Z5963,Z478,Z478⟩,⟨(R u32 Z1535 32),(R (R (R Z7125 u25 25) u89 89) u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2361 48),Z3858⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1813 u67 67) u97 97),Z7411,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R (R Z2675 u114 114) u115 115),Z5330⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z6540,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1967,(R (R (R Z7640 u25 25) u89 89) u122 122),Z1967,Z1967⟩,Z3005,Z5492⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5780,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R (R Z1357 u89 89) u122 122),Z6934,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,Z2189,Z3462⟩,⟨⟨(R u9 Z528 9),(R Z6040 u75 75),(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1581 32),Z7218,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2405 48),Z4811⟩,⟨⟨Z941,(R Z6344 u123 123),Z941,Z941⟩,⟨Z1844,Z7444,Z1844,Z1844⟩,(R (R Z2781 u114 114) u117 117),Z5374⟩,⟨⟨Z1128,(R Z6624 u123 123),Z1128,Z1128⟩,⟨Z1991,(R (R Z7700 u25 25) u89 89),Z1991,Z1991⟩,(R (R Z3100 u122 122) u123 123),Z5582⟩⟩,⟨⟨⟨Z346,Z5821,Z346,Z346⟩,⟨(R u32 Z1418 32),(R (R Z6982 u25 25) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2255 48),Z3618⟩,⟨⟨Z634,(R Z6096 u123 123),Z634,Z634⟩,⟨(R u96 Z1644 96),Z7249,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2459 48),Z4990⟩,⟨⟨Z999,Z6416,Z999,Z999⟩,⟨Z1869,Z7496,Z1869,Z1869⟩,Z2833,Z5415⟩,⟨⟨Z1167,Z6733,Z1167,Z1167⟩,⟨Z2019,(R (R (R Z7727 u25 25) u89 89) u122 122),Z2019,Z2019⟩,Z3204,Z5649⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5705,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1200,(R (R Z6818 u25 25) u89 89),Z1200,Z1200⟩,(R u48 Z2050 48),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z404,Z5866,Z404,Z404⟩,⟨(R (R Z1514 u89 89) u125 125),Z7077,(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,(R u105 Z2328 105),Z3760⟩,⟨⟨Z739,(R (R Z6189 u25 25) u89 89),Z739,Z739⟩,⟨(R u66 Z1751 66),(R (R (R Z7347 u25 25) u75 75) u89 89),(R u66 Z1751 66),(R u66 Z1751 66)⟩,Z2628,Z5214⟩,⟨⟨Z1037,(R (R Z6500 u25 25) u89 89),Z1037,Z1037⟩,⟨Z1934,(R (R Z7580 u25 25) u89 89),Z1934,Z1934⟩,Z2888,Z5442⟩⟩,⟨⟨⟨Z184,Z5758,Z184,Z184⟩,⟨(R u96 Z1241 96),Z6902,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2150,Z3410⟩,⟨⟨Z501,Z5984,Z501,Z501⟩,⟨(R u96 Z1549 96),Z7141,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2375 112),Z3862⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6272 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z7425,Z1818,Z1818⟩,(R Z2680 u114 114),Z5339⟩,⟨⟨Z1100,(R Z6560 u122 122),Z1100,Z1100⟩,⟨Z1972,Z7648,Z1972,Z1972⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5508⟩⟩,⟨⟨⟨Z289,Z5785,Z289,Z289⟩,⟨Z1369,Z6946,Z1369,Z1369⟩,Z2208,Z3467⟩,⟨⟨Z590,Z6056,Z590,Z590⟩,⟨(R u96 Z1601 96),Z7228,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2411 48),Z4875⟩,⟨⟨Z967,Z6364,Z967,Z967⟩,⟨Z1848,(R Z7450 u122 122),Z1848,Z1848⟩,(R Z2786 u114 114),Z5380⟩,⟨⟨Z1142,(R Z6668 u123 123),Z1142,Z1142⟩,⟨Z1996,(R (R Z7706 u25 25) u89 89),Z1996,Z1996⟩,(R u61 Z3108 61),Z5603⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5833,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1431 32),(R (R Z6987 u25 25) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2269 112),Z3654⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6124,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),(R Z7255 u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2465 48),Z5035⟩,⟨⟨Z1004,Z6436,Z1004,Z1004⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z7513 u25 25) u89 89),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R Z2838 u115 115),Z5422⟩,⟨⟨Z1178,Z6751,Z1178,Z1178⟩,Z2024,(R Z3208 u125 125),Z5657⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z5713,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u32 Z1210 32),(R (R Z6830 u25 25) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2065 112),Z3331⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5871,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1519,(R (R Z7096 u25 25) u89 89),Z1519,Z1519⟩,(R u105 Z2339 105),Z3764⟩,⟨⟨Z764,Z6212,Z764,Z764⟩,⟨Z1765,(R (R (R (R Z7351 u25 25) u75 75) u89 89) u123 123),Z1765,Z1765⟩,Z2648,Z5249⟩,⟨⟨Z1044,(R (R Z6504 u25 25) u89 89),Z1044,Z1044⟩,⟨Z1950,(R (R (R Z7585 u25 25) u89 89) u122 122),Z1950,Z1950⟩,Z2958,Z5473⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5765,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1247 96),(R (R Z6906 u25 25) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2159 u41 41),Z3437⟩,⟨⟨(R Z508 u73 73),Z6000,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1560 96),Z7189,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2386 112),Z3880⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R Z6288 u75 75) u123 123),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1822,(R (R Z7434 u25 25) u89 89),Z1822,Z1822⟩,Z2750,Z5362⟩,⟨⟨Z1108,Z6584,Z1108,Z1108⟩,⟨Z1976,(R (R Z7689 u25 25) u89 89),Z1976,Z1976⟩,Z3052,Z5547⟩⟩,⟨⟨⟨Z300,Z5792,Z300,Z300⟩,⟨Z1380,(R (R Z6960 u25 25) u89 89),Z1380,Z1380⟩,(R u105 Z2226 105),Z3533⟩,⟨⟨(R Z614 u75 75),Z6062,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1605 96),(R (R Z7238 u25 25) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2431 112),Z4902⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6384,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1854,Z7479,Z1854,Z1854⟩,Z2797,Z5394⟩,⟨⟨Z1146,(R Z6692 u122 122),Z1146,Z1146⟩,⟨Z2007,(R (R (R Z7710 u25 25) u89 89) u123 123),Z2007,Z2007⟩,(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),Z5624⟩⟩,⟨⟨⟨Z356,Z5837,Z356,Z356⟩,⟨(R u96 Z1445 96),Z7004,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2279 112),Z3672⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6132,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),(R Z7297 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2473 112),Z5060⟩,⟨⟨Z1016,Z6456,Z1016,Z1016⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7518 u25 25) u89 89),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2847,Z5430⟩,⟨⟨Z1186,(R Z6764 u75 75),Z1186,Z1186⟩,Z2028,(R u61 Z3224 61),Z5671⟩⟩⟩,⟨⟨⟨⟨Z160,Z5728,Z160,Z160⟩,⟨(R u32 Z1218 32),(R (R Z6835 u25 25) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2073 112),Z3339⟩,⟨⟨(R u9 Z466 9),Z5934,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1531 32),(R (R Z7120 u25 25) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2350 48),Z3829⟩,⟨⟨Z774,(R Z6228 u123 123),Z774,Z774⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7399,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5309⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R Z6521 u25 25) u89 89) u122 122),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1956,(R (R Z7635 u25 25) u89 89),Z1956,Z1956⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5484⟩⟩,⟨⟨⟨Z263,Z5775,Z263,Z263⟩,⟨(R Z1330 u25 25),(R Z6919 u75 75),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u105 Z2167 105),Z3455⟩,⟨⟨Z519,(R Z6020 u122 122),Z519,Z519⟩,⟨(R u32 Z1574 32),Z7197,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2390 112),Z4750⟩,⟨⟨(R u66 Z921 66),(R (R Z6308 u25 25) u89 89),(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1834,(R (R Z7439 u25 25) u89 89),Z1834,Z1834⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5370⟩,⟨⟨Z1122,Z6608,Z1122,Z1122⟩,⟨Z1984,(R (R (R Z7694 u25 25) u89 89) u122 122),Z1984,Z1984⟩,Z3067,Z5563⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5814,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R (R Z1410 u75 75) u89 89) u123 123),(R (R Z6971 u25 25) u89 89),(R (R (R Z1410 u75 75) u89 89) u123 123),(R (R (R Z1410 u75 75) u89 89) u123 123)⟩,(R u48 Z2247 48),Z3614⟩,⟨⟨Z621,Z6080,Z621,Z621⟩,⟨(R u32 Z1636 32),(R (R Z7243 u25 25) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2435 112),Z4953⟩,⟨⟨Z991,Z6402,Z991,Z991⟩,⟨Z1865,(R (R Z7490 u25 25) u89 89),Z1865,Z1865⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5410⟩,⟨⟨Z1160,Z6718,Z1160,Z1160⟩,⟨Z2015,(R (R (R Z7721 u25 25) u89 89) u123 123),Z2015,Z2015⟩,Z3158,Z5630⟩⟩,⟨⟨⟨Z377,Z5857,Z377,Z377⟩,⟨(R u96 Z1457 96),Z7043,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2286 112),Z3680⟩,⟨⟨Z695,Z6152,Z695,Z695⟩,⟨(R u96 Z1658 96),(R (R (R Z7309 u25 25) u75 75) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2478 112),Z5124⟩,⟨⟨Z1022,Z6476,Z1022,Z1022⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z7534,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2865,Z5434⟩,⟨⟨Z1191,Z6783,Z1191,Z1191⟩,(R u48 Z2035 48),(R (R Z3259 u123 123) u125 125),Z5684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5699,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1197,(R (R Z6807 u25 25) u89 89),Z1197,Z1197⟩,(R u48 Z2045 48),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z400,Z5863,Z400,Z400⟩,⟨(R u61 Z1486 61),Z7073,(R u61 Z1486 61),(R u61 Z1486 61)⟩,(R u61 Z2315 61),Z3733⟩,⟨⟨Z720,Z6184,Z720,Z720⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R Z7343 u25 25) u75 75) u89 89),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2484 112),Z5192⟩,⟨⟨Z1031,(R (R Z6494 u25 25) u89 89),Z1031,Z1031⟩,⟨Z1930,Z7574,Z1930,Z1930⟩,Z2873,Z5439⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5750,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u96 Z1235 96),Z6886,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u121 (R u105 Z2121 105) 121),Z3399⟩,⟨⟨Z498,Z5964,Z498,Z498⟩,⟨(R u96 Z1546 96),(R (R (R Z7126 u25 25) u89 89) u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2362 48),Z3859⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6251 u25 25) u75 75) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7412 u25 25) u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R (R Z2676 u114 114) u115 115),Z5331⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z6548,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1969,(R (R (R Z7641 u25 25) u89 89) u123 123),Z1969,Z1969⟩,Z3006,Z5503⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5781,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R (R Z1358 u89 89) u122 122),(R (R Z6935 u25 25) u89 89),(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,Z2197,Z3463⟩,⟨⟨Z531,Z6046,Z531,Z531⟩,⟨(R u32 Z1582 32),Z7221,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2406 48),Z4835⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6352,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1845,Z7447,Z1845,Z1845⟩,(R (R Z2782 u114 114) u117 117),Z5376⟩,⟨⟨Z1130,Z6656,Z1130,Z1130⟩,⟨Z1992,(R (R Z7701 u25 25) u89 89),Z1992,Z1992⟩,(R (R Z3101 u122 122) u123 123),Z5585⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5825,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1420 32),(R (R Z6983 u25 25) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2259 48),Z3619⟩,⟨⟨(R u9 Z637 9),Z6104,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1645 96),Z7251,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2461 48),Z4993⟩,⟨⟨Z1001,Z6420,Z1001,Z1001⟩,⟨Z1870,(R (R Z7501 u25 25) u89 89),Z1870,Z1870⟩,(R (R Z2834 u115 115) u117 117),Z5416⟩,⟨⟨Z1173,(R (R Z6737 u25 25) u89 89),Z1173,Z1173⟩,⟨Z2020,(R (R (R Z7728 u25 25) u89 89) u123 123),Z2020,Z2020⟩,(R (R Z3205 u122 122) u125 125),Z5651⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5706,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u32 Z1203 32),Z6819,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2058 112),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z405,Z5867,Z405,Z405⟩,⟨(R (R Z1515 u89 89) u125 125),Z7078,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,Z2330,Z3761⟩,⟨⟨Z743,(R (R Z6190 u25 25) u89 89),Z743,Z743⟩,⟨(R u66 Z1753 66),(R (R (R Z7348 u25 25) u75 75) u89 89),(R u66 Z1753 66),(R u66 Z1753 66)⟩,Z2645,Z5223⟩,⟨⟨Z1040,(R (R Z6501 u25 25) u89 89),Z1040,Z1040⟩,⟨Z1943,(R (R Z7582 u25 25) u89 89),Z1943,Z1943⟩,Z2890,Z5453⟩⟩,⟨⟨⟨Z185,Z5759,Z185,Z185⟩,⟨(R u96 Z1242 96),Z6903,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2153,Z3433⟩,⟨⟨(R u66 Z503 66),(R (R Z5988 u25 25) u89 89),(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u96 Z1556 96),Z7158,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2376 112),Z3874⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6276 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1819,Z7428,Z1819,Z1819⟩,Z2734,Z5353⟩,⟨⟨Z1101,(R Z6564 u123 123),Z1101,Z1101⟩,⟨Z1973,(R Z7649 u122 122),Z1973,Z1973⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5526⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5786,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1370,(R (R Z6948 u25 25) u89 89),Z1370,Z1370⟩,Z2209,Z3514⟩,⟨⟨Z591,(R (R Z6057 u25 25) u89 89),Z591,Z591⟩,⟨(R u96 Z1602 96),Z7233,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2428 112),Z4882⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6368,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1850,(R Z7451 u123 123),Z1850,Z1850⟩,Z2787,Z5381⟩,⟨⟨Z1143,Z6676,Z1143,Z1143⟩,⟨Z2002,(R (R Z7707 u25 25) u89 89),Z2002,Z2002⟩,(R u61 Z3109 61),Z5608⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5834,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1432 32),(R (R Z6988 u25 25) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2273 112),Z3656⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z6125 u25 25) u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),(R Z7294 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2466 48),Z5053⟩,⟨⟨Z1005,(R Z6440 u122 122),Z1005,Z1005⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7514 u25 25) u89 89),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R (R Z2839 u115 115) u117 117),Z5423⟩,⟨⟨Z1180,(R (R Z6753 u25 25) u89 89),Z1180,Z1180⟩,Z2025,Z3211,Z5660⟩⟩⟩,⟨⟨⟨⟨Z141,Z5714,Z141,Z141⟩,⟨(R u32 Z1212 32),(R (R Z6831 u25 25) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2067 112),Z3333⟩,⟨⟨(R (R (R u9 Z429 9) u25 25) u41 41),Z5872,(R (R (R u9 Z429 9) u25 25) u41 41),(R (R (R u9 Z429 9) u25 25) u41 41)⟩,⟨(R u32 Z1521 32),(R (R Z7107 u25 25) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R Z2345 u125 125),Z3826⟩,⟨⟨Z765,Z6216,Z765,Z765⟩,⟨Z1770,(R Z7383 u75 75),Z1770,Z1770⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5257⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R Z6512 u25 25) u89 89),(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1951,(R (R (R Z7586 u25 25) u89 89) u123 123),Z1951,Z1951⟩,Z2959,Z5477⟩⟩,⟨⟨⟨Z247,Z5767,Z247,Z247⟩,⟨Z1307,Z6907,Z1307,Z1307⟩,Z2162,Z3451⟩,⟨⟨(R u9 Z513 9),Z6008,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1561 96),(R (R Z7191 u25 25) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2387 112),Z3881⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R Z6305 u25 25) u89 89),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1825,(R (R Z7435 u25 25) u89 89),Z1825,Z1825⟩,Z2754,Z5363⟩,⟨⟨Z1113,Z6588,Z1113,Z1113⟩,⟨Z1977,(R (R Z7691 u25 25) u89 89),Z1977,Z1977⟩,Z3054,Z5548⟩⟩,⟨⟨⟨Z308,Z5794,Z308,Z308⟩,⟨(R (R Z1407 u75 75) u89 89),Z6961,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R (R Z2240 u75 75) u123 123),Z3536⟩,⟨⟨(R Z616 u75 75),Z6063,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1606 96),(R (R Z7239 u25 25) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2432 112),Z4903⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6388,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1858,(R Z7481 u123 123),Z1858,Z1858⟩,Z2807,Z5404⟩,⟨⟨Z1147,(R Z6696 u123 123),Z1147,Z1147⟩,⟨Z2009,(R (R Z7718 u25 25) u89 89),Z2009,Z2009⟩,(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),Z5625⟩⟩,⟨⟨⟨Z365,Z5847,Z365,Z365⟩,⟨(R u96 Z1446 96),(R Z7013 u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2280 112),Z3675⟩,⟨⟨Z671,Z6136,Z671,Z671⟩,⟨(R u96 Z1654 96),(R Z7301 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2474 112),Z5089⟩,⟨⟨Z1017,Z6460,Z1017,Z1017⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z7519 u25 25) u89 89) u122 122),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2861,Z5431⟩,⟨⟨Z1187,(R (R (R Z6768 u25 25) u75 75) u89 89),Z1187,Z1187⟩,Z2029,(R u61 Z3225 61),Z5679⟩⟩⟩,⟨⟨⟨⟨Z161,Z5743,Z161,Z161⟩,⟨(R u32 Z1219 32),(R (R (R Z6836 u25 25) u89 89) u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2074 112),Z3393⟩,⟨⟨Z471,(R Z5942 u122 122),Z471,Z471⟩,⟨(R u32 Z1532 32),(R (R Z7122 u25 25) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2352 48),Z3830⟩,⟨⟨(R Z775 u75 75),(R Z6240 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z7400 u25 25) u89 89),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,Z2671,Z5312⟩,⟨⟨Z1070,(R (R (R Z6524 u25 25) u89 89) u122 122),Z1070,Z1070⟩,⟨Z1957,(R (R Z7637 u25 25) u89 89),Z1957,Z1957⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5486⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5776,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1333,(R (R (R Z6921 u25 25) u75 75) u89 89),Z1333,Z1333⟩,(R u105 Z2169 105),Z3456⟩,⟨⟨Z522,(R Z6024 u123 123),Z522,Z522⟩,⟨(R u32 Z1575 32),(R (R Z7204 u25 25) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2401,Z4800⟩,⟨⟨(R u66 Z923 66),Z6315,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1839,(R (R Z7440 u25 25) u89 89),Z1839,Z1839⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5371⟩,⟨⟨Z1125,Z6612,Z1125,Z1125⟩,⟨Z1988,(R (R (R Z7695 u25 25) u89 89) u123 123),Z1988,Z1988⟩,Z3077,Z5564⟩⟩,⟨⟨⟨Z334,Z5815,Z334,Z334⟩,⟨(R (R Z1411 u75 75) u123 123),Z6972,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,(R u48 Z2248 48),Z3615⟩,⟨⟨Z622,Z6084,Z622,Z622⟩,⟨(R u32 Z1640 32),(R (R Z7244 u25 25) u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2436 112),Z4959⟩,⟨⟨Z992,Z6404,Z992,Z992⟩,⟨Z1866,Z7491,Z1866,Z1866⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5411⟩,⟨⟨Z1161,Z6719,Z1161,Z1161⟩,⟨Z2016,(R (R Z7723 u25 25) u89 89),Z2016,Z2016⟩,(R u61 Z3163 61),Z5631⟩⟩,⟨⟨⟨Z378,Z5859,Z378,Z378⟩,⟨(R u96 Z1458 96),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2287 112),Z3708⟩,⟨⟨Z697,Z6156,Z697,Z697⟩,⟨Z1712,(R (R (R Z7321 u25 25) u75 75) u89 89),Z1712,Z1712⟩,(R u112 Z2479 112),Z5125⟩,⟨⟨Z1023,Z6480,Z1023,Z1023⟩,⟨Z1924,(R Z7536 u122 122),Z1924,Z1924⟩,Z2866,Z5435⟩,⟨⟨Z1192,Z6788,Z1192,Z1192⟩,(R u48 Z2038 48),(R (R Z3260 u123 123) u125 125),Z5685⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24331 ok24331)
