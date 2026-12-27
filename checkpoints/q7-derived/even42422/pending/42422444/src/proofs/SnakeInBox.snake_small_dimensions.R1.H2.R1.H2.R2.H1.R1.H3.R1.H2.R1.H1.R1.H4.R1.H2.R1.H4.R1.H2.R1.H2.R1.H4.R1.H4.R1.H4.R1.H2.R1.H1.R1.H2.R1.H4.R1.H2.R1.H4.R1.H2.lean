import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s25395 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 8043600154838469885976) (lf 106505) (lf 106505)) (node (lf 11879686289) (lf 738667307118723080) (lf 11879686289) (lf 11879686289)) (node (lf 185823505596499) (lf 7453250300183650320406) (lf 185823505596499) (lf 185823505596499)) (lf 16712114393)) (node (node (lf 5704687637) (lf 8043591150937750011934) (lf 5704687637) (lf 5704687637)) (node (lf 8120639529) (lf 1125990074983677960) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439131) (lf 9224173767756588924964) (lf 121510733439131) (lf 121510733439131)) (lf 3211535)) (node (node (lf 103914386137229) (lf 9372081009808703979598) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 9002749775282748817420) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 9224317890641246437426) (lf 1827037) (lf 1827037)) (lf 3162443)) (node (node (lf 129205167038635) (lf 765700457405693974) (lf 129205167038635) (lf 129205167038635)) (node (lf 119860593524939) (lf 9224317870850037137422) (lf 119860593524939) (lf 119860593524939)) (lf 17114685647) (lf 3539325))) (node (node (node (lf 4899282953) (lf 8855148809891132719132) (lf 4899282953) (lf 4899282953)) (node (lf 133053390700723) (lf 801718802353078280) (lf 133053390700723) (lf 133053390700723)) (node (lf 14295916693) (lf 7453223280784909303834) (lf 14295916693) (lf 14295916693)) (lf 9372081034555501134010)) (node (node (lf 14429659287) (lf 8043699237328807100446) (lf 14429659287) (lf 14429659287)) (node (lf 67624193450011) (lf 891810587452260360) (lf 67624193450011) (lf 67624193450011)) (node (lf 9224371956382669815962) (lf 7748398214159633039398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375389)) (node (node (lf 87421577519247) (lf 141298384551944) (lf 87421577519247) (lf 87421577519247)) (node (lf 516145) (lf 9224173754562449391628) (lf 516145) (lf 516145)) (lf 1982698) (lf 3391829)) (node (node (lf 97318390292645) (lf 945844442769276954) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 6125057704176870785044) (lf 130305886871693) (lf 130305886871693)) (lf 16846332147) (lf 6862891436130552741904))) (node (node (node (lf 1171471) (lf 8043591149838238384156) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 1062930883167813640) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384919) (lf 7305712378589747757082) (lf 14564384919) (lf 14564384919)) (lf 9445872513900345131196)) (node (node (lf 1269787) (lf 7600896323561772761134) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 1098993765584617480) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353237) (lf 8707773021182350671910) (lf 16980353237) (lf 16980353237)) (lf 3162411)) (node (node (lf 1319069) (lf 738667313360044044) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 7748308128972945932302) (lf 1515697) (lf 1515697)) (lf 1925323) (lf 3342701)) (node (node (lf 8707709976289488486564) (lf 1157522971909570598) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 7453250299084138692628) (lf 14027448519) (lf 14027448519)) (lf 136905641320629) (lf 6862999522521609830416))) (node (node (node (lf 82209907356971112272592904) (lf 8043708243428550230044) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11437260579666835947542) (lf 765696601867108360) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14564368585) (lf 6567788577942053109796) (lf 14564368585) (lf 14564368585)) (lf 1056895)) (node (node (lf 119859250970779) (lf 8043681238323460374586) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094009373) (lf 6124994649384040972300) (lf 4094009373) (lf 4094009373)) (node (lf 14967070879) (lf 9002902914162754109482) (lf 14967070879) (lf 14967070879)) (lf 3424565)) (node (node (lf 100067236446375) (lf 1125988427059118094) (lf 100067236446375) (lf 100067236446375)) (node (lf 117661570236615) (lf 6567788565847425204238) (lf 117661570236615) (lf 117661570236615)) (lf 139104127639725) (lf 3449251)) (node (node (lf 11745452175) (lf 1125997774183022642) (lf 11745452175) (lf 11745452175)) (node (lf 5436416017) (lf 7305604289999667413014) (lf 5436416017) (lf 5436416017)) (lf 17114800311) (lf 9298140877041540218896)))) (node (node (node (node (lf 303117) (lf 9372080980121890029592) (lf 303117) (lf 303117)) (node (lf 16174686353) (lf 891789696731021320) (lf 16174686353) (lf 16174686353)) (node (lf 133055269994707) (lf 7748524306153106620438) (lf 133055269994707) (lf 133055269994707)) (lf 69827377979451)) (node (node (lf 116558702772373) (lf 9297978755151535980574) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416639129) (lf 909818389160312840) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 9002902910864219226148) (lf 122610245066907) (lf 122610245066907)) (lf 3490065)) (node (node (lf 8117414157133615939724) (lf 88520216551438) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341855) (lf 7305658327697637818380) (lf 8523341855) (lf 8523341855)) (node (lf 1826977) (lf 9002920943954426413126) (lf 1826977) (lf 1826977)) (lf 3293515)) (node (node (lf 128655344107691) (lf 945844442500841494) (lf 128655344107691) (lf 128655344107691)) (node (lf 1679437) (lf 6272568606372032331796) (lf 1679437) (lf 1679437)) (lf 139654084772014) (lf 3473791))) (node (node (node (lf 1946296333) (lf 6862945485923151052828) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412517) (lf 1062927584632881160) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 6272640667264605274138) (lf 134704738771093) (lf 134704738771093)) (lf 9372076526007534436538)) (node (node (lf 963870386419859607) (lf 8043744273325080887326) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67623924883483) (lf 1098976173398310920) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241869853) (lf 7305712385186817523750) (lf 6241869853) (lf 6241869853)) (lf 3490077)) (node (node (lf 122606218076303) (lf 141300532297736) (lf 122606218076303) (lf 122606218076303)) (node (lf 1056825) (lf 9002902897670079692812) (lf 1056825) (lf 1056825)) (lf 16174882985) (lf 3391835)) (node (node (lf 95119232770189) (lf 1125988427864424474) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738445) (lf 7453223277486374420500) (lf 14832738445) (lf 14832738445)) (lf 1990867) (lf 6862900443329807499280))) (node (node (node (lf 43433863667727) (lf 7379535384781250838556) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460773) (lf 738672804676943880) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134423) (lf 7453376403172240179226) (lf 14430134423) (lf 14430134423)) (lf 2089087)) (node (node (lf 50031738740763) (lf 9297996778346138517550) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029098) (lf 1126034055449444360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087639) (lf 9002956955159259398182) (lf 6376087639) (lf 6376087639)) (lf 3309867)) (node (node (lf 3557138469) (lf 891801246301208588) (lf 3557138469) (lf 3557138469)) (node (lf 2105521) (lf 8707556835206096961550) (lf 2105521) (lf 2105521)) (lf 15772246187) (lf 3457393)) (node (node (lf 26941189349415) (lf 945847192018108454) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966972619) (lf 7453286327881157722132) (lf 14966972619) (lf 14966972619)) (lf 139104933028021) (lf 8043600150440423374864))) (node (node (node (lf 97316511015053) (lf 9150566931048665137180) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015642841255) (lf 945840589646282760) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 8707610890496253411364) (lf 14564270233) (lf 14564270233)) (lf 2105599)) (node (node (lf 51129237069845) (lf 8043708259921224646714) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107373) (lf 6125012663782550487052) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 9224281857446180896810) (lf 17114587343) (lf 17114587343)) (lf 3350935)) (node (node (lf 101716168335525) (lf 1157515274120101908) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270279) (lf 7305676343195658960910) (lf 14564270279) (lf 14564270279)) (lf 132507057627309) (lf 3187075)) (node (node (lf 7010555477762724118670) (lf 1157554859894734918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948559) (lf 9224065673668950442006) (lf 16174948559) (lf 16174948559)) (lf 17114521783) (lf 6641530511643681980440)))) (node (node (node (node (lf 1630351) (lf 6641539521041959993372) (lf 1630351) (lf 1630351)) (node (lf 168229171806259) (lf 1098955282677071880) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135158293) (lf 8707773012386257649686) (lf 64327135158293) (lf 64327135158293)) (lf 1702428837122097210)) (node (node (lf 1237015) (lf 7822257243650597011486) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 1125991174495322120) (lf 12416524441) (lf 12416524441)) (node (lf 120410684874907) (lf 9002920925262728740900) (lf 120410684874907) (lf 120410684874907)) (lf 3408153)) (node (node (lf 34636696870935) (lf 137449759055994) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325179) (lf 9002758782482003574796) (lf 17114325179) (lf 17114325179)) (node (lf 1810593) (lf 9224317901636362715206) (lf 1810593) (lf 1810593)) (lf 3359055)) (node (node (lf 24741897609229) (lf 738678859909857306) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432139) (lf 6125012668180596998164) (lf 14027432139) (lf 14027432139)) (lf 1974385) (lf 6346364587667236257808))) (node (node (node (lf 42334217805837) (lf 9297933718055750565916) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593222676) (lf 693635708220506120) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443416725) (lf 7748380193164053757978) (lf 16443416725) (lf 16443416725)) (lf 68727732019293)) (node (node (lf 84628054252200188107210760) (lf 9371927861033094037534) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399583387) (lf 1062958370958917640) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369933) (lf 9002812839971183280166) (lf 8389369933) (lf 8389369933)) (lf 3490079)) (node (node (lf 8191210140627843104910) (lf 134151224066056) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564857) (lf 5682263785514463297550) (lf 1564857) (lf 1564857)) (lf 16107765928) (lf 3408225)) (node (node (lf 97318390243469) (lf 891802894830452772) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523139599) (lf 6567788569145960087572) (lf 44535523139599) (lf 44535523139599)) (lf 16309182643) (lf 6641602564839673528336))) (node (node (node (lf 11745239183) (lf 7896044218846057807900) (lf 11745239183) (lf 11745239183)) (node (lf 9002839869819446395028) (lf 891795194289242120) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 9224263834251578359834) (lf 5973401685) (lf 5973401685)) (lf 1720445434923302974)) (node (node (lf 1270064576834289691) (lf 8043618184630142189620) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9224227823600260169882) (lf 7453124193896525578252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604055) (lf 7305712387385840779306) (lf 8523604055) (lf 8523604055)) (lf 3506477)) (node (node (lf 12080971941) (lf 1098966829160628236) (lf 12080971941) (lf 12080971941)) (node (lf 14228750536) (lf 6272631653468280750094) (lf 14228750536) (lf 14228750536)) (lf 62129722466349) (lf 3178869)) (node (node (lf 97318524510375) (lf 1157559255793827878) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439662223) (lf 7453376399873705295892) (lf 122609439662223) (lf 122609439662223)) (lf 1135043461982863540) (lf 8043618164838932889616))) (node (node (node (lf 936845490254913676) (lf 8043537107742221467678) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819292327) (lf 747687700647411720) (lf 12819292327) (lf 12819292327)) (node (lf 67626341195851) (lf 7305676355290286866468) (lf 67626341195851) (lf 67626341195851)) (lf 3187075)) (node (node (lf 85837127663781805736280084) (lf 9298122885732774887482) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058205) (lf 9224065668171392303116) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 7748524321546269409330) (lf 778333) (lf 778333)) (lf 3473729)) (node (node (lf 11879653541) (lf 801729254290505748) (lf 11879653541) (lf 11879653541)) (node (lf 1777865) (lf 7748434229762512535566) (lf 1777865) (lf 1777865)) (lf 1080994218401956012) (lf 3309947)) (node (node (lf 7583703085) (lf 1157559257941311558) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 7305649325995941199894) (lf 14027432081) (lf 14027432081)) (lf 139654621479094) (lf 6641539518842936737816)))) (node (node (node (node (lf 108862792450190) (lf 7600770212876601507868) (lf 108862792450190) (lf 108862792450190)) (node (lf 102266796671155) (lf 693632409685573640) (lf 102266796671155) (lf 102266796671155)) (node (lf 119311307530389) (lf 9224434968838395494422) (lf 119311307530389) (lf 119311307530389)) (lf 140204578791611)) (node (node (lf 47832447049751) (lf 9150422816960100646942) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624059232283) (lf 945849385739436040) (lf 67624059232283) (lf 67624059232283)) (node (lf 8191345281055680184474) (lf 9224434976534976888868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522841)) (node (node (lf 52231030431771) (lf 88520752545800) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325167) (lf 9224137725765430362124) (lf 17114325167) (lf 17114325167)) (node (lf 2105553) (lf 9224434997425697816650) (lf 2105553) (lf 2105553)) (lf 3227987)) (node (node (lf 59926403915789) (lf 801729254693158938) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480331) (lf 7453178241490100633620) (lf 15906480331) (lf 15906480331)) (lf 1974509) (lf 9297843639466133225488))) (node (node (node (lf 112160656195725) (lf 8043564128240474112028) (lf 112160656195725) (lf 112160656195725)) (node (lf 103915996995733) (lf 801722100888010760) (lf 103915996995733) (lf 103915996995733)) (node (lf 12617996333166656897046) (lf 7453250302382673575962) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 114852675792889672121417788)) (node (node (lf 828750302635278484) (lf 8043618178033072422952) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015911211163) (lf 1062960569982205960) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 8707755006783841157158) (lf 14832853197) (lf 14832853197)) (lf 3424553)) (node (node (lf 270365) (lf 725162012774154252) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 7305577264003856629774) (lf 1548473) (lf 1548473)) (lf 16846266603) (lf 3514795)) (node (node (lf 130304812884133) (lf 1125990077601628196) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322848423588720590862) (lf 8707610881700160389140) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 68727329169461) (lf 8043555114444149587984))) (node (node (node (lf 13892968591) (lf 9297996768450533867548) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 1098960780235292680) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 9002956948562189631514) (lf 8120901657) (lf 8120901657)) (lf 2089151)) (node (node (lf 102265185861787) (lf 9297996782744185028662) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107771) (lf 6272559594774731063308) (lf 8389107771) (lf 8389107771)) (node (lf 8523603999) (lf 9224173771055123808298) (lf 8523603999) (lf 8523603999)) (lf 3227955)) (node (node (lf 1324087980348211239) (lf 747686058359308302) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1630279) (lf 7748371179367729233934) (lf 1630279) (lf 1630279)) (lf 1639371844329504812) (lf 3252619)) (node (node (lf 11879702671) (lf 1098971778372239402) (lf 11879702671) (lf 11879702671)) (node (lf 7583965263) (lf 9224263830953043476500) (lf 7583965263) (lf 7583965263)) (lf 17114800371) (lf 9371864802941729341456))) (node (node (node (lf 46731190542357) (lf 8043564129339985739806) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 909817289648668680) (lf 3825655861) (lf 3825655861)) (node (lf 67626072694811) (lf 9224137738959569895460) (lf 67626072694811) (lf 67626072694811)) (lf 3449251)) (node (node (lf 103914386186389) (lf 9371927876426256826426) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228341815) (lf 7305649320498383061004) (lf 4228341815) (lf 4228341815)) (node (lf 761937) (lf 7748542335944778924082) (lf 761937) (lf 761937)) (lf 3211591)) (node (node (lf 163830319906859) (lf 725164212468531222) (lf 163830319906859) (lf 163830319906859)) (node (lf 181425459003467) (lf 9002902898769591320590) (lf 181425459003467) (lf 181425459003467)) (lf 16175161519) (lf 3416479)) (node (node (lf 11879702697) (lf 639588113840177160) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 9002749780780306956310) (lf 50033618231379) (lf 50033618231379)) (lf 1693423836756377656) (lf 9297870665461944008728))))) (node (node (node (node (node (lf 172041) (lf 8043618169236979400728) (lf 172041) (lf 172041)) (node (lf 16174686381) (lf 747674506507681800) (lf 16174686381) (lf 16174686381)) (node (lf 133605361361107) (lf 7748398205363540017174) (lf 133605361361107) (lf 133605361361107)) (lf 16712114361)) (node (node (lf 117110136316053) (lf 9297969747952281223198) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639513) (lf 765703198936973320) (lf 8120639513) (lf 8120639513)) (node (lf 121510733373595) (lf 7453376408669798318116) (lf 121510733373595) (lf 121510733373595)) (lf 3375377)) (node (node (lf 121506572181645) (lf 9372081014206750490710) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341879) (lf 9224110704167666089996) (lf 8523341879) (lf 8523341879)) (node (lf 1827033) (lf 9224434984231558283314) (lf 1827033) (lf 1827033)) (lf 3195211)) (node (node (lf 102266259734699) (lf 1157533965952270358) (lf 102266259734699) (lf 102266259734699)) (node (lf 128656686547147) (lf 9224434964440348983310) (lf 128656686547147) (lf 128656686547147)) (lf 17114685615) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 9150296715071022415900) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 891790796242665480) (lf 1482805) (lf 1482805)) (node (lf 134704470319253) (lf 7748371185964799000602) (lf 134704470319253) (lf 134704470319253)) (lf 9372081034555501002938)) (node (node (lf 14429708439) (lf 8043708244528061857822) (lf 14429708439) (lf 14429708439)) (node (lf 32439015923739) (lf 909824986230177800) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869909) (lf 8707628905994274553894) (lf 6241869909) (lf 6241869909)) (lf 3391773)) (node (node (lf 105014032031895) (lf 93469293232136) (lf 105014032031895) (lf 105014032031895)) (node (lf 499769) (lf 7453376395475658784780) (lf 499769) (lf 499769)) (lf 581671) (lf 3359063)) (node (node (lf 97318390292621) (lf 1157540563290570778) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906513101) (lf 6272631656766815633428) (lf 15906513101) (lf 15906513101)) (lf 16443662547) (lf 8043483056850111528976))) (node (node (node (lf 25840603766799) (lf 6863008536317934354460) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 1098959680723648520) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038163) (lf 7453286331179692605466) (lf 14967038163) (lf 14967038163)) (lf 9445872513900345000124)) (node (node (lf 32437673631771) (lf 8043618181331607306286) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001260109979) (lf 1126015363751493640) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832803997) (lf 9002920926362240368678) (lf 14832803997) (lf 14832803997)) (lf 3195179)) (node (node (lf 1319065) (lf 747686058225090572) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 6051225688587089690638) (lf 1515681) (lf 1515681)) (lf 1925291) (lf 3285391)) (node (node (lf 8707709976289488486540) (lf 1157533967026012198) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 7748398204264028389396) (lf 114912858267791) (lf 114912858267791)) (lf 139104664576213) (lf 9297969740255699828752))) (node (node (node (lf 82209907429036952849072140) (lf 8043735265026314502172) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107957911) (lf 801725399422943240) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885013) (lf 7305658340891777351716) (lf 16711885013) (lf 16711885013)) (lf 1056893)) (node (node (lf 1286173) (lf 8043699252721969889338) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 7305586270103599759372) (lf 8389107757) (lf 8389107757)) (node (lf 14967038159) (lf 9224263843047671382058) (lf 14967038159) (lf 14967038159)) (lf 3359031)) (node (node (lf 1384489) (lf 725162013311025172) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 7453232281387094294542) (lf 1646665) (lf 1646665)) (lf 130307900154029) (lf 3473785)) (node (node (lf 12819226791) (lf 1157536168196784198) (lf 12819226791) (lf 12819226791)) (node (lf 7583965201) (lf 7453178242589612261398) (lf 7583965201) (lf 7583965201)) (lf 16711868599) (lf 9371927853336512643088)))) (node (node (node (node (lf 303125) (lf 6198817663272125448220) (lf 303125) (lf 303125)) (node (lf 1466419) (lf 909804095508938760) (lf 1466419) (lf 1466419)) (node (lf 133055538430163) (lf 8707754997987748134934) (lf 133055538430163) (lf 133055538430163)) (lf 68727731871803)) (node (node (lf 116560313385109) (lf 7379535385880762466334) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416622761) (lf 945847186716147720) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356811) (lf 9224263839749136498724) (lf 138003676356811) (lf 138003676356811)) (lf 3522833)) (node (node (lf 8117414157133615890572) (lf 88521021857818) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325111) (lf 7453232280287582666764) (lf 12819325111) (lf 12819325111)) (node (lf 1810649) (lf 9224281872839343685702) (lf 1810649) (lf 1810649)) (lf 3342667)) (node (node (lf 128655344124075) (lf 1062938032812687382) (lf 128655344124075) (lf 128655344124075)) (node (lf 59928551710733) (lf 7305586274501646270484) (lf 59928551710733) (lf 59928551710733)) (lf 131957100495022) (lf 3506559))) (node (node (node (lf 24740957921293) (lf 8043537106642709839900) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412501) (lf 1098956382188716040) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443482325) (lf 6567788572444494970906) (lf 16443482325) (lf 16443482325)) (lf 2072701)) (node (node (lf 13745439023113) (lf 8855419026968287068190) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665770) (lf 1125997771565187080) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 7453286337776762372134) (lf 6241820749) (lf 6241820749)) (lf 3522845)) (node (node (lf 7010483411371519295630) (lf 111061479538696) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1056817) (lf 9224263826554996965388) (lf 1056817) (lf 1056817)) (lf 16711753897) (lf 3539291)) (node (node (lf 130303739125925) (lf 1157516374705487908) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906480269) (lf 7748371182666264117268) (lf 15906480269) (lf 15906480269)) (lf 1990835) (lf 7895918111459421437968))) (node (node (node (lf 1216014783430656015) (lf 7527109337371195686940) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 134702322458773) (lf 747680004065902600) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038151) (lf 7748524308352129875994) (lf 14967038151) (lf 14967038151)) (lf 1720445434923532350)) (node (node (lf 1270046982769180699) (lf 9371783754641110941742) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9224227824150620029082) (lf 6051171644292049518604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087631) (lf 9224317884044176670758) (lf 6376087631) (lf 6376087631)) (lf 3326251)) (node (node (lf 1315079681447624741) (lf 1157533965281181708) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 9002704740385986658318) (lf 2105505) (lf 2105505)) (lf 1941613) (lf 3482023)) (node (node (lf 26941189349391) (lf 1157540564095877158) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439694991) (lf 7748434233061047418900) (lf 122609439694991) (lf 122609439694991)) (lf 136905641074869) (lf 7527109330774125920272))) (node (node (node (lf 114908697059469) (lf 9298140883638609985564) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819292339) (lf 1062934181702746120) (lf 12819292339) (lf 12819292339)) (node (lf 1794139) (lf 9002758795676143108132) (lf 1794139) (lf 1794139)) (lf 2105597)) (node (node (lf 33537051025421) (lf 8043735281518988918842) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107357) (lf 6567734521552385032204) (lf 12685107357) (lf 12685107357)) (node (lf 14966972575) (lf 8707809052178392956970) (lf 14966972575) (lf 14966972575)) (lf 3375425)) (node (node (lf 11342766245) (lf 747686058761961492) (lf 11342766245) (lf 11342766245)) (node (lf 1646791) (lf 7453250295785603809294) (lf 1646791) (lf 1646791)) (lf 139104127393965) (lf 3219847)) (node (node (lf 1450033) (lf 1098987168514752545) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 6125057705276382412822) (lf 14027448465) (lf 14027448465)) (lf 139654621708502) (lf 6862891440528599253016)))) (node (node (node (node (lf 1368215) (lf 6862900449926877265948) (lf 1368215) (lf 1368215)) (node (lf 102816619602099) (lf 1125976880843948040) (lf 102816619602099) (lf 102816619602099)) (node (lf 12544308438262711230484) (lf 9002920917566147346454) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1702429936633724986)) (node (node (lf 30238650343447) (lf 7896044219945569435678) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 801734195516096520) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855771) (lf 9224281854147646013476) (lf 138003407855771) (lf 138003407855771)) (lf 3424537)) (node (node (lf 52228882915351) (lf 88520081375240) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292335) (lf 9224119711366920847372) (lf 12819292335) (lf 12819292335)) (node (lf 1777873) (lf 9003074066341757288518) (lf 1777873) (lf 1777873)) (lf 3457359)) (node (node (lf 59926403964965) (lf 747686059164614682) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323595) (lf 6272586620770541846548) (lf 130306155323595) (lf 130306155323595)) (lf 13577380161132188794928) (lf 6862873421732043227152))) (node (node (node (lf 112711552868493) (lf 9371720694350722990108) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 738671705165299720) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 9002758790178584969242) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727732019261)) (node (node (lf 84628054252200188107194376) (lf 9298239963929923944478) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393243) (lf 1098987168514752520) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241755165) (lf 9224173768856100552742) (lf 6241755165) (lf 6241755165)) (lf 3178789)) (node (node (lf 8191210140627843072142) (lf 137449758998536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564849) (lf 6051198666989325418510) (lf 1564849) (lf 1564849)) (lf 16644636840) (lf 3440993)) (node (node (lf 130304007577765) (lf 1157533966891794468) (lf 130304007577765) (lf 130304007577765)) (node (lf 43435743043599) (lf 7305658332095684329492) (lf 43435743043599) (lf 43435743043599)) (lf 2007157) (lf 6862963493724590800912))) (node (node (node (lf 13892722831) (lf 8043618171436002656284) (lf 13892722831) (lf 13892722831)) (node (lf 9002857884217955877012) (lf 909809593067159560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401625) (lf 7748542322750639390746) (lf 5973401625) (lf 5973401625)) (lf 2089211)) (node (node (lf 102815008792731) (lf 9298086853637220974644) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124085) (lf 9224011624975863758860) (lf 4094124085) (lf 4094124085)) (node (lf 6376054815) (lf 7453286339975785627690) (lf 6376054815) (lf 6376054815)) (lf 3522861)) (node (node (lf 12081004709) (lf 1125988426924900364) (lf 12081004709) (lf 12081004709)) (node (lf 1671368) (lf 6567779558648170446862) (lf 1671368) (lf 1671368)) (lf 68726792233005) (lf 3228021)) (node (node (lf 97318524510351) (lf 1157562554328760358) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966972559) (lf 7748524305053594992660) (lf 14966972559) (lf 14966972559)) (lf 1117027414004367540) (lf 8855274904083629555728))) (node (node (node (lf 1220629) (lf 6862963501421172195358) (lf 1220629) (lf 1220629)) (node (lf 12819292311) (lf 765702099425329160) (lf 12819292311) (lf 12819292311)) (node (lf 67626341195803) (lf 7453250307880231714852) (lf 67626341195803) (lf 67626341195803)) (lf 3285391)) (node (node (lf 85837127663781805736280076) (lf 8855419042361449857082) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 6125057699778824273932) (lf 16980091061) (lf 16980091061)) (node (lf 778329) (lf 8707755013380910923826) (lf 778329) (lf 778329)) (lf 3506497)) (node (node (lf 12416524453) (lf 891801246838079508) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 7453376396575170412558) (lf 1663051) (lf 1663051)) (lf 1135037413930401964) (lf 3342715)) (node (node (lf 3288670225) (lf 1157562556476244038) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 7453223278585886048278) (lf 14027399313) (lf 14027399313)) (lf 139654218825910) (lf 6862900447727854010392)))) (node (node (node (node (lf 1677860873) (lf 7822131141761518780444) (lf 1677860873) (lf 1677860873)) (node (lf 1089973376620331187) (lf 738668406630367240) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14832804051) (lf 6125057707475405668378) (lf 14832804051) (lf 14832804051)) (lf 138005018534075)) (node (node (lf 1252047979033067543) (lf 9297996769550045495326) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67624193450035) (lf 1062942977795899400) (lf 67624193450035) (lf 67624193450035)) (node (lf 9224371956933029675162) (lf 6567806593440074252326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244315)) (node (node (lf 86441664369572614550798358) (lf 88521021014024) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 7305712370893166362636) (lf 17114325151) (lf 17114325151)) (node (lf 1712289) (lf 9224435001823744327762) (lf 1712289) (lf 1712289)) (lf 3277139)) (node (node (lf 59927477723149) (lf 891801247240732698) (lf 59927477723149) (lf 59927477723149)) (node (lf 13758980237) (lf 8707556838504631844884) (lf 13758980237) (lf 13758980237)) (lf 1974481) (lf 5829873768000938803216))) (node (node (node (lf 112161729937549) (lf 6862999529118679597084) (lf 112161729937549) (lf 112161729937549)) (node (lf 99517816152213) (lf 891794094777597960) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384979) (lf 7748398207562563272730) (lf 14564384979) (lf 14564384979)) (lf 114852675792886373586534460)) (node (node (lf 972865490711134356) (lf 9372080988917983051816) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 138001528610987) (lf 1098989367538040840) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353243) (lf 9002902911963730853926) (lf 16980353243) (lf 16980353243)) (lf 3457321)) (node (node (lf 270361) (lf 725164211797442572) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 7453151216593801478158) (lf 1548465) (lf 1548465)) (lf 15906726091) (lf 3539297)) (node (node (lf 130303739076749) (lf 765703206922960934) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300615) (lf 9002758786880050085908) (lf 114912858300615) (lf 114912858300615)) (lf 1675405039931916340) (lf 9297933711458680799248))) (node (node (node (lf 927837191354318991) (lf 9371783744745506291740) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339772796951) (lf 1125982378402168840) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384981) (lf 9224434971037418749978) (lf 14564384981) (lf 14564384981)) (lf 17114587327)) (node (node (lf 119857371906203) (lf 8043708257722201391158) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094074925) (lf 6567707499954620760076) (lf 4094074925) (lf 4094074925)) (node (lf 14967070935) (lf 7453376411968333201450) (lf 14967070935) (lf 14967070935)) (lf 3277107)) (node (node (lf 100617059377319) (lf 1157516373229092878) (lf 100617059377319) (lf 100617059377319)) (node (lf 5839118407) (lf 8707601871202370748430) (lf 5839118407) (lf 5839118407)) (lf 1639378441399271468) (lf 3375481)) (node (node (lf 11745452199) (lf 1125993376136511530) (lf 11745452199) (lf 11745452199)) (node (lf 5436465169) (lf 9224281845351552991252) (lf 5436465169) (lf 5436465169)) (lf 16712098007) (lf 8043708236831480463376))) (node (node (node (lf 46732801155093) (lf 9297942726354516951070) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655833) (lf 945846087204503560) (lf 3825655833) (lf 3825655833)) (node (lf 67626072629275) (lf 7305712384087305895972) (lf 67626072629275) (lf 67626072629275)) (lf 3482023)) (node (node (lf 121506572230805) (lf 9298140910026889052236) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341807) (lf 7453223273088327909388) (lf 4228341807) (lf 4228341807)) (node (lf 1056857) (lf 8707773027779420438578) (lf 1056857) (lf 1056857)) (lf 3260743)) (node (node (lf 163831125213227) (lf 738672804677034006) (lf 163831125213227) (lf 163831125213227)) (node (lf 181425459019851) (lf 9224263827654508593166) (lf 181425459019851) (lf 181425459019851)) (lf 17114734799) (lf 3441021)) (node (node (lf 11879702673) (lf 666609712007053320) (lf 11879702673) (lf 11879702673)) (node (lf 1522266157846528083) (lf 9224110709665224228886) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2040053) (lf 6862972505321892069400))))) (node (node (node (node (node (lf 303113) (lf 9297996766251510611992) (lf 303113) (lf 303113)) (node (lf 11879653521) (lf 765688905285599240) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970954121427) (lf 9224137731262988501014) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 2056315)) (node (node (lf 117110136348821) (lf 6863008537417445982238) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 801731996492808200) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139035) (lf 7748524313849688014884) (lf 138003542139035) (lf 138003542139035)) (lf 3440913)) (node (node (lf 8117288054694580748428) (lf 9372081032898448162936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228243487) (lf 6272640659568023879692) (lf 4228243487) (lf 4228243487)) (node (lf 1827025) (lf 7748542346939895201862) (lf 1827025) (lf 1827025)) (lf 3244363)) (node (node (lf 1053944579064430763) (lf 909809593067249686) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128657491853515) (lf 6051207677487115059220) (lf 128657491853515) (lf 128657491853515)) (lf 17114456239) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 9297870667660967264284) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299827) (lf 909805195020582920) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443449557) (lf 8707601877799440515098) (lf 16443449557) (lf 16443449557)) (lf 9372081034554964132026)) (node (node (lf 118209782210711) (lf 9298086841542593069086) (lf 118209782210711) (lf 118209782210711)) (node (lf 67623924949035) (lf 945853783786012680) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869901) (lf 9002776811174164250662) (lf 6241869901) (lf 6241869901)) (lf 3440925)) (node (node (lf 122606218076311) (lf 97867339808776) (lf 122606218076311) (lf 122606218076311)) (node (lf 499761) (lf 7748524300655548481548) (lf 499761) (lf 499761)) (lf 16712081609) (lf 3424599)) (node (node (lf 130304007577771) (lf 1062938033081122842) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027432077) (lf 6567779561946705330196) (lf 14027432077) (lf 14027432077)) (lf 16443662515) (lf 9297861653864642740240))) (node (node (node (lf 43432789811215) (lf 7896026204447548293148) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025301) (lf 1125981278890524680) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631447) (lf 7748434236359582302234) (lf 122609976631447) (lf 122609976631447)) (lf 9445872513899808129212)) (node (node (lf 50029859676187) (lf 8855274920576303972398) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001260044443) (lf 1099008059235991560) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353229) (lf 9224281855247157641254) (lf 16980353229) (lf 16980353229)) (lf 3244331)) (node (node (lf 1319057) (lf 1157516373094875148) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 7305604285601620901902) (lf 2105529) (lf 2105529)) (lf 16846250187) (lf 3375473)) (node (node (lf 8707709976289488437388) (lf 909818394999078950) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439695047) (lf 9224137730163476873236) (lf 122609439695047) (lf 122609439695047)) (lf 139104664576181) (lf 6863008529720864587792))) (node (node (node (lf 82209907429036952849072136) (lf 8043744272225569259548) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639155) (lf 891797393312530440) (lf 12416639155) (lf 12416639155)) (node (lf 14564368537) (lf 7453232293481722200100) (lf 14564368537) (lf 14564368537)) (lf 1056889)) (node (node (lf 15944730714125) (lf 9371864826031473524794) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107741) (lf 7748308127873434304524) (lf 8389107741) (lf 8389107741)) (node (lf 17114587351) (lf 7748542331546732412970) (lf 17114587351) (lf 17114587351)) (lf 3359035)) (node (node (lf 10920724719606218129416) (lf 725164212334313492) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1477229061658451976) (lf 7748380186566983991310) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 139104396091597) (lf 3506553)) (node (node (lf 11745419407) (lf 945864784204152902) (lf 11745419407) (lf 11745419407)) (node (lf 14027448525) (lf 8707556839604143472662) (lf 14027448525) (lf 14027448525)) (lf 17114751191) (lf 9372080975723843518480)))) (node (node (node (node (lf 1237135) (lf 6346391615862070296604) (lf 1237135) (lf 1237135)) (node (lf 168228903354419) (lf 945832893064773640) (lf 168228903354419) (lf 168228903354419)) (node (lf 133055538446547) (lf 9224263832052555104278) (lf 133055538446547) (lf 133055538446547)) (lf 69827243499579)) (node (node (lf 116560313417877) (lf 7527109338470707314718) (lf 116560313417877) (lf 116560313417877)) (node (lf 12416622745) (lf 1062940778772611080) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 7748542328248197529636) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 1302559) (lf 141300532297761) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 7748380185467472363532) (lf 12819325103) (lf 12819325103)) (node (lf 1810641) (lf 8707809067571555745862) (lf 1810641) (lf 1810641)) (lf 3457357)) (node (node (lf 1417261) (lf 1098966829831716886) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 7453160227091591118868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139654084542638) (lf 3539327))) (node (node (node (lf 42333143965709) (lf 6862963500321660567580) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661720085) (lf 1125977980355592200) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832803989) (lf 7305658335394219212826) (lf 14832803989) (lf 14832803989)) (lf 68727732084845)) (node (node (lf 84626873552489231146975240) (lf 9150566932148176764958) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 909835981346619400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 7748434242956652068902) (lf 8389369941) (lf 8389369941)) (lf 3359007)) (node (node (lf 8191075032088930599054) (lf 141300800765960) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96718788214909369626001440) (lf 9224317869750525509644) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16644964552) (lf 3318163)) (node (node (lf 103915460059277) (lf 891802890870751265) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 9224110708565712601108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846315731) (lf 8043492064049366286352))) (node (node (node (lf 1216014783430770703) (lf 7600896313666168111132) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9002857885867424759972) (lf 765694402843820040) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 8707755000186771390490) (lf 14967038103) (lf 14967038103)) (lf 14093889002893577273406)) (node (node (lf 1270064574955225115) (lf 8043708253324154880046) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 9224227824150619963546) (lf 6124958620587021942796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523604059) (lf 9003074048749571244070) (lf 8523604059) (lf 8523604059)) (lf 3391789)) (node (node (lf 99517413531813) (lf 945844441829752844) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 9224065669270903930894) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68727060930637) (lf 3506545)) (node (node (lf 25841409253391) (lf 1157554857747251238) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197967) (lf 8707664924895688933396) (lf 13893197967) (lf 13893197967)) (lf 139104664330421) (lf 7822257235954015617040))) (node (node (node (lf 936836693155233932) (lf 9371927859933582409756) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12282388647) (lf 1098962979258581000) (lf 12282388647) (lf 12282388647)) (node (lf 67626206978075) (lf 9224119724561060380708) (lf 67626206978075) (lf 67626206978075)) (lf 2105593)) (node (node (lf 51129237069837) (lf 8043744288718243676218) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091067) (lf 7305604284502109274124) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 9224434979833511772202) (lf 17114587295) (lf 17114587295)) (lf 3408193)) (node (node (lf 11879653543) (lf 1157516373631746068) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 7748398200965493506062) (lf 14027399367) (lf 14027399367)) (lf 1135039063399416012) (lf 3244411)) (node (node (lf 3288719377) (lf 1098987171535028294) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 6272631657866327261206) (lf 14027432137) (lf 14027432137)) (lf 139654621708470) (lf 7895909108658213191704)))) (node (node (node (node (lf 1630359) (lf 7379409283991684235292) (lf 1630359) (lf 1630359)) (node (lf 133602945179827) (lf 666610811518697480) (lf 133602945179827) (lf 133602945179827)) (node (lf 14564368595) (lf 9224281846451064619030) (lf 14564368595) (lf 14564368595)) (lf 140204713140467)) (node (node (lf 47830836387863) (lf 8043618172535514284062) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 891806189405683720) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 8707809048879858073636) (lf 138003407790235) (lf 138003407790235)) (lf 3473689)) (node (node (lf 34636696870927) (lf 141296773742600) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 7305676342096147333132) (lf 12819292319) (lf 12819292319)) (node (lf 2105561) (lf 9224434995226674561094) (lf 2105561) (lf 2105561)) (lf 3162451)) (node (node (lf 59927477723179) (lf 1157516374034399258) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912724082829) (lf 6567734525950431543316) (lf 114912724082829) (lf 114912724082829)) (lf 1657395039200477232) (lf 7895891089861657165840))) (node (node (node (lf 112711552966797) (lf 6715398554930970476572) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740181) (lf 747678904554258440) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 9224119719063502241818) (lf 1761367) (lf 1761367)) (lf 68727329366077)) (node (node (lf 101715094462613) (lf 9298275992726942973982) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911276715) (lf 1126008766681628680) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369885) (lf 7453376409769309945894) (lf 8389369885) (lf 8389369885)) (lf 3195173)) (node (node (lf 1318945) (lf 725157614727577612) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 6124985643284297842702) (lf 1564833) (lf 1564833)) (lf 136355549610152) (lf 3473761)) (node (node (lf 130304007577741) (lf 1157536165915082788) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104534031) (lf 7453232284685629177876) (lf 52232104534031) (lf 52232104534031)) (lf 68727597867093) (lf 7527046280379342618640))) (node (node (node (lf 11745353871) (lf 8855274910680699322396) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 945838390622994440) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385241) (lf 9002920919765170602010) (lf 5973385241) (lf 5973385241)) (lf 17114816735)) (node (node (lf 120409073885339) (lf 9298140896832749518900) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124077) (lf 6051198665889813790732) (lf 4094124077) (lf 4094124077)) (node (lf 8523604047) (lf 7748434245155675324458) (lf 8523604047) (lf 8523604047)) (lf 3162419)) (node (node (lf 1368103) (lf 725162012908371982) (lf 1368103) (lf 1368103)) (node (lf 1736904) (lf 7305649321597894688782) (lf 1736904) (lf 1736904)) (lf 1639378441600868428) (lf 3309941)) (node (node (lf 11879702699) (lf 1157533967294447658) (lf 11879702699) (lf 11879702699)) (node (lf 8191291231262545068174) (lf 8707754996888236507156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1135041812513849524) (lf 9297996761853464100880))) (node (node (node (lf 1946361877) (lf 8043555122140730982430) (lf 1946361877) (lf 1946361877)) (node (lf 12282290327) (lf 801730896981164040) (lf 12282290327) (lf 12282290327)) (node (lf 67626072694859) (lf 7748398213060121411620) (lf 67626072694859) (lf 67626072694859)) (lf 3318163)) (node (node (lf 85837127663781805736230924) (lf 9150566947541339553850) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12684992669) (lf 6272631652368769122316) (lf 12684992669) (lf 12684992669)) (node (lf 778321) (lf 9002902918560800620594) (lf 778321) (lf 778321)) (lf 3522881)) (node (node (lf 828759099802173604) (lf 1157533965818052628) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 50033081294923) (lf 7748524301755060109326) (lf 50033081294923) (lf 50033081294923)) (lf 17114734827) (lf 3375485)) (node (node (lf 7583703057) (lf 1099008062255956076) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 7748371183765775745046) (lf 16174948497) (lf 16174948497)) (lf 2039929) (lf 7895918115857467949080)))) (node (node (node (node (lf 4899086345) (lf 7895918118056491204636) (lf 4899086345) (lf 4899086345)) (node (lf 133053122248883) (lf 747675606019325960) (lf 133053122248883) (lf 133053122248883)) (node (lf 121510330785941) (lf 6567779565245240213530) (lf 121510330785941) (lf 121510330785941)) (lf 138004481663163)) (node (node (lf 10671562903) (lf 9371783745845017919518) (lf 10671562903) (lf 10671562903)) (node (lf 34638576050203) (lf 1098971775351734280) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 7305676356389798494246) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277083)) (node (node (lf 86441664369572614550798350) (lf 90170758299656) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516157) (lf 7453286323483111211020) (lf 516157) (lf 516157)) (lf 9445732885817342951584) (lf 3293523)) (node (node (lf 90673421238059478307651596) (lf 1157533966220705818) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629963) (lf 9002704743684521541652) (lf 130306960629963) (lf 130306960629963)) (lf 1974449) (lf 6346382602065745772560))) (node (node (node (lf 112161730035853) (lf 7379508363183486566428) (lf 112161730035853) (lf 112161730035853)) (node (lf 134702322573477) (lf 909808493555515400) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748119) (lf 8707628899397204787226) (lf 119311441748119) (lf 119311441748119)) (lf 139105067245805)) (node (node (lf 972878685320454294) (lf 8043618180232095678508) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 138001528610971) (lf 1126010965704917000) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853149) (lf 9224263840848648126502) (lf 14832853149) (lf 14832853149)) (lf 3506473)) (node (node (lf 270353) (lf 738667307118895116) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 5682272792713718054926) (lf 1548449) (lf 1548449)) (lf 15906726059) (lf 3178861)) (node (node (lf 130304812884109) (lf 1157518573862993958) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448523) (lf 9224119715764967358484) (lf 14027448523) (lf 14027448523)) (lf 1675407238955171892) (lf 9371720687753653223440))) (node (node (node (lf 9346855575561) (lf 8043681221830785957916) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307680295) (lf 738675003700232200) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384969) (lf 9224470999834437779482) (lf 14564384969) (lf 14564384969)) (lf 17114587327)) (node (node (lf 981886983952629915) (lf 9298140897932261146678) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074909) (lf 7305577262904345001996) (lf 4094074909) (lf 4094074909)) (node (lf 14967070927) (lf 7748524317148222898218) (lf 14967070927) (lf 14967070927)) (lf 3309875)) (node (node (lf 11745435815) (lf 1157533965415399438) (lf 11745435815) (lf 11745435815)) (node (lf 1468220762757857351) (lf 9224110705267177717774) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 132507057873069) (lf 3408249)) (node (node (lf 105015105904783) (lf 891810593559330866) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965261) (lf 6051225692985136201750) (lf 7583965261) (lf 7583965261)) (lf 16712097975) (lf 8043735258429244735504))) (node (node (node (lf 5704491029) (lf 6862999530218191224862) (lf 5704491029) (lf 5704491029)) (node (lf 3825639449) (lf 1062939679260966920) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357895706) (lf 7453286336677250744356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3514795)) (node (node (lf 103914386186381) (lf 9371927886321861476428) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341791) (lf 7748371178268217606156) (lf 4228341791) (lf 4228341791)) (node (lf 1056849) (lf 9224281861844227407922) (lf 1056849) (lf 1056849)) (lf 3424585)) (node (node (lf 163831125229611) (lf 738678859641421846) (lf 163831125229611) (lf 163831125229611)) (node (lf 120410416455883) (lf 8707809036785230168078) (lf 120410416455883) (lf 120410416455883)) (lf 17114734767) (lf 3473789)) (node (node (lf 16174686383) (lf 675616911396012040) (lf 16174686383) (lf 16174686383)) (node (lf 185823237144659) (lf 7453232285785140805654) (lf 185823237144659) (lf 185823237144659)) (lf 2040025) (lf 8043591147639215128600))))) (node (node (node (node (node (lf 172045) (lf 7896134288639582126104) (lf 172045) (lf 172045)) (node (lf 16174686377) (lf 801717702841434120) (lf 16174686377) (lf 16174686377)) (node (lf 119861130461395) (lf 7453376400973216923670) (lf 119861130461395) (lf 119861130461395)) (lf 69827377979483)) (node (node (lf 98966516727957) (lf 8043600158137004769310) (lf 98966516727957) (lf 98966516727957)) (node (lf 12416639145) (lf 891803990382395400) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066955) (lf 8707755005684329529380) (lf 122610245066955) (lf 122610245066955)) (lf 3457297)) (node (node (lf 8117414157133615939732) (lf 88520082333708) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523341871) (lf 6567788564747913576460) (lf 8523341871) (lf 8523341871)) (node (lf 2105567) (lf 8707773038774536716358) (lf 2105567) (lf 2105567)) (lf 3260747)) (node (node (lf 128654538801323) (lf 909815645481811990) (lf 128654538801323) (lf 128654538801323)) (node (lf 128657491869899) (lf 6124994653782087483412) (lf 128657491869899) (lf 128657491869899)) (lf 139654084772046) (lf 3441023))) (node (node (node (lf 1155085) (lf 9371657643955939688476) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 945833992576417800) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368533) (lf 9224110711864247484442) (lf 14564368533) (lf 14564368533)) (lf 9298289549712696230074)) (node (node (lf 14429905047) (lf 8043735266125826129950) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949019) (lf 1062947375842476040) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369947) (lf 9224137740059081523238) (lf 8389369947) (lf 8389369947)) (lf 3473693)) (node (node (lf 105014032031887) (lf 108862456250376) (lf 105014032031887) (lf 105014032031887)) (node (lf 466993) (lf 8707754992490189996044) (lf 466993) (lf 466993)) (lf 16712081577) (lf 3539287)) (node (node (lf 103915460059301) (lf 1098966830100152346) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906611405) (lf 7305649324896429572116) (lf 15906611405) (lf 15906611405)) (lf 2056435) (lf 9371648630159615164432))) (node (node (node (lf 43433863553039) (lf 8043600157037493141532) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996881045) (lf 693636807732150280) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134471) (lf 8707664928194223816730) (lf 14430134471) (lf 14430134471)) (lf 9445872510601273245884)) (node (node (lf 50031738724379) (lf 9150422825756193669166) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010609527555859234970) (lf 1126029657402867720) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832738461) (lf 8707809049979369701414) (lf 14832738461) (lf 14832738461)) (lf 3260715)) (node (node (lf 1351717) (lf 801729253753634828) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 7453178238191565750286) (lf 1450145) (lf 1450145)) (lf 16846250155) (lf 3408241)) (node (node (lf 1433647) (lf 1157536166049300518) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 7305712375291212873748) (lf 13893198023) (lf 13893198023)) (lf 139104933028053) (lf 7896026197850478526480))) (node (node (node (lf 82209907429036952849055752) (lf 8855419025868775440412) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639143) (lf 909811792090447880) (lf 12416639143) (lf 12416639143)) (node (lf 16711885001) (lf 7748380198661611896868) (lf 16711885001) (lf 16711885001)) (lf 1056881)) (node (node (lf 33537051025429) (lf 7896134307331279798330) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107381) (lf 9224047653772882788364) (lf 12685107381) (lf 12685107381)) (node (lf 14967038111) (lf 8707773023381373927466) (lf 14967038111) (lf 14967038111)) (lf 3522875)) (node (node (lf 97318121824421) (lf 738678859507204116) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399367) (lf 9224119712466432475150) (lf 14027399367) (lf 14027399367)) (lf 139104396091565) (lf 3539321)) (node (node (lf 12819226767) (lf 1157540566243360838) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 9002704744784033169430) (lf 14027448521) (lf 14027448521)) (lf 17114751159) (lf 5829873772398985314328)))) (node (node (node (node (lf 1368207) (lf 6420178592157042720796) (lf 1368207) (lf 1368207)) (node (lf 168229171789875) (lf 1062926485121237000) (lf 168229171789875) (lf 168229171789875)) (node (lf 1744981) (lf 7748542320551616135190) (lf 1744981) (lf 1744981)) (lf 1702429936701104186)) (node (node (lf 954862087519273109) (lf 7600896314765679738910) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622837) (lf 1098969576328445960) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356763) (lf 8707773020082839044132) (lf 138003676356763) (lf 138003676356763)) (lf 3375385)) (node (node (lf 17044242358287) (lf 134151224172660) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 8707610877302113878028) (lf 12819325087) (lf 12819325087)) (node (lf 2105565) (lf 9002956972751445442630) (lf 2105565) (lf 2105565)) (lf 3490125)) (node (node (lf 59926672416811) (lf 1125988427595989014) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285802504204) (lf 6051225691885624573972) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 139653681889454) (lf 6198790635077291409424))) (node (node (node (lf 42334217707533) (lf 8043555121041219354652) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 675621309442588680) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 7453232287984164061210) (lf 134705007206549) (lf 134705007206549)) (lf 68727732084829)) (node (node (lf 84628054252200188107210772) (lf 9298140884738121613342) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399648923) (lf 945864778902454280) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820701) (lf 8707664934791293583398) (lf 6241820701) (lf 6241820701)) (lf 3408159)) (node (node (lf 8191210140627843104918) (lf 115459526115336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564861) (lf 9224434963340837355532) (lf 1564861) (lf 1564861)) (lf 16644964520) (lf 3375457)) (node (node (lf 130303739125901) (lf 891802896977936420) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 6272640663966070390804) (lf 1695823) (lf 1695823)) (lf 16846315699) (lf 9297870661063897497616))) (node (node (node (lf 10671497359) (lf 7822257242551085383708) (lf 10671497359) (lf 10671497359)) (node (lf 9002857885867424759956) (lf 801723200399654920) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 9002902905366661087258) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14093889002893577273406)) (node (node (lf 1270064576834273307) (lf 9298140893534214635566) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 9224218816401005428890) (lf 7305550241306580729868) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087583) (lf 9224471006431507546150) (lf 6376087583) (lf 6376087583)) (lf 3457325)) (node (node (lf 11544101029) (lf 1157540562351046668) (lf 11544101029) (lf 11544101029)) (node (lf 14295867593) (lf 6125057700878335901710) (lf 14295867593) (lf 14295867593)) (lf 68727060930605) (lf 3539313)) (node (node (lf 34637770743823) (lf 1098969579348983846) (lf 34637770743823) (lf 34637770743823)) (node (lf 14966972615) (lf 9224173758960495902740) (lf 14966972615) (lf 14966972615)) (lf 1135043461982863572) (lf 7896044212248988041232))) (node (node (node (lf 936845490254913678) (lf 6862945487022662680606) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12282388631) (lf 1125984577425457160) (lf 12282388631) (lf 12282388631)) (node (lf 67626341195859) (lf 6567806592340562624548) (lf 67626341195859) (lf 67626341195859)) (lf 2105585)) (node (node (lf 85837127537679366701088780) (lf 8855401027962940342330) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685058221) (lf 7453178237092054122508) (lf 12685058221) (lf 12685058221)) (node (lf 9371950412022486253726) (lf 7453376416366379712562) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3440961)) (node (node (lf 12416524455) (lf 765700457271476244) (lf 12416524455) (lf 12416524455)) (node (lf 1712329) (lf 7305712371992677990414) (lf 1712329) (lf 1712329)) (lf 1135039063399415980) (lf 3277179)) (node (node (lf 3288702993) (lf 1098987169387544646) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 6567779563046216957974) (lf 16174948557) (lf 16174948557)) (lf 136355683942582) (lf 8043483061248158040088)))) (node (node (node (node (lf 1630375) (lf 7526983236581629083676) (lf 1630375) (lf 1630375)) (node (lf 133603213615283) (lf 675618010907656200) (lf 133603213615283) (lf 133603213615283)) (node (lf 134704738771155) (lf 8707809041183276679190) (lf 134704738771155) (lf 134704738771155)) (lf 140204713140459)) (node (node (lf 47832447000599) (lf 8855274911780210950174) (lf 47832447000599) (lf 47832447000599)) (node (lf 33539064487963) (lf 909820588183601160) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956933029675210) (lf 9224317882944665042980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490073)) (node (node (lf 52228882915343) (lf 88520618311688) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 7748398199865981878284) (lf 12819226783) (lf 12819226783)) (node (lf 1777825) (lf 9224317903835385970762) (lf 1777825) (lf 1777825)) (lf 3195219)) (node (node (lf 59926403964941) (lf 765700457674129434) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832738507) (lf 7305604288900155785236) (lf 14832738507) (lf 14832738507)) (lf 13577380161132188794928) (lf 8043465042451602014224))) (node (node (node (lf 94568470151309) (lf 6862972507520915324956) (lf 94568470151309) (lf 94568470151309)) (node (lf 103915996995749) (lf 765693303332175880) (lf 103915996995749) (lf 103915996995749)) (node (lf 47834326425623) (lf 7305676349792728727578) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672658288700)) (node (node (lf 119307280507029) (lf 9372080983420424912926) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911276699) (lf 945866977925742600) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 7748524314949199642662) (lf 14832853205) (lf 14832853205)) (lf 3211559)) (node (node (lf 270367) (lf 725160913262510092) (lf 270367) (lf 270367)) (node (lf 2105535) (lf 6272559595874242691086) (lf 2105535) (lf 2105535)) (lf 1941739) (lf 3490145)) (node (node (lf 103915460010125) (lf 945846092506480676) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322848423588720623686) (lf 7748380189865518874644) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 68727597867061) (lf 7822194185559232315408))) (node (node (node (lf 13892837519) (lf 9150422815860589019164) (lf 13892837519) (lf 13892837519)) (node (lf 1499191) (lf 1062931982679457800) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 9224281848650087874586) (lf 5973286937) (lf 5973286937)) (lf 2089183)) (node (node (lf 120409073901723) (lf 8043618185729653817398) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124061) (lf 6124985642184786214924) (lf 4094124061) (lf 4094124061)) (node (lf 6375989279) (lf 8707664936990316838954) (lf 6375989279) (lf 6375989279)) (lf 3195187)) (node (node (lf 3691372583) (lf 725164211931660302) (lf 3691372583) (lf 3691372583)) (node (lf 1736908) (lf 7453223274187839537166) (lf 1736908) (lf 1736908)) (lf 1639378441600868396) (lf 3342709)) (node (node (lf 11879702695) (lf 1062942981353209898) (lf 11879702695) (lf 11879702695)) (node (lf 5436465229) (lf 9002902902068126203924) (lf 5436465229) (lf 5436465229)) (lf 1135043461982617780) (lf 9371783738148436525072))) (node (node (node (lf 29139004497941) (lf 6862972508620426952734) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 891802890870751240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 8707628904894762926116) (lf 50033349713947) (lf 50033349713947)) (lf 3350935)) (node (node (lf 86322065875085) (lf 9298140900131284402234) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091053) (lf 6567779557548658819084) (lf 16980091053) (lf 16980091053)) (node (lf 761945) (lf 9224263847445717893170) (lf 761945) (lf 761945)) (lf 3547567)) (node (node (lf 1400875) (lf 909815645347594260) (lf 1400875) (lf 1400875)) (node (lf 181424653697099) (lf 8707754993589701623822) (lf 181424653697099) (lf 181424653697099)) (lf 16175161551) (lf 3391869)) (node (node (lf 11879702701) (lf 1126029660020228204) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 8707601875600417259542) (lf 1728595) (lf 1728595)) (lf 13872528070710125068344) (lf 8043492068447412797464)))) (node (node (node (node (lf 4899151881) (lf 8043492070646436053020) (lf 4899151881) (lf 4899151881)) (node (lf 133053390684339) (lf 765690004797243400) (lf 133053390684339) (lf 133053390684339)) (node (lf 16443416787) (lf 7305649328194964455450) (lf 16443416787) (lf 16443416787)) (lf 9372081034555501134042)) (node (node (lf 12282175639) (lf 8043681222930297585694) (lf 12282175639) (lf 12282175639)) (node (lf 67624193450027) (lf 1125993373518610440) (lf 67624193450027) (lf 67624193450027)) (node (lf 9224362949183415074970) (lf 7453250308979743342630) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293467)) (node (node (lf 86441664369572614550765582) (lf 91270269943816) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516153) (lf 7748434228663000907788) (lf 516153) (lf 516153)) (lf 1990891) (lf 3342675)) (node (node (lf 90673421238059478307602444) (lf 909815645750247450) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849485) (lf 9224065672569438814228) (lf 121509793849485) (lf 121509793849485)) (lf 2007283) (lf 6641530507245635469328))) (node (node (node (lf 918828892453732493) (lf 7822230220953321111580) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702322573461) (lf 945837291111350280) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564384967) (lf 9224137733462011756570) (lf 14564384967) (lf 14564384967)) (lf 9445872513900345131228)) (node (node (lf 972878685320454292) (lf 9297969756748374245422) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 102816351084699) (lf 1062964968028782600) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 7748542329347709157414) (lf 14832804045) (lf 14832804045)) (lf 3522857)) (node (node (lf 1319071) (lf 738678858970333196) (lf 1319071) (lf 1319071)) (node (lf 2105533) (lf 6051207674188580175886) (lf 2105533) (lf 2105533)) (lf 2056427) (lf 3244397)) (node (node (lf 6936768500368374268044) (lf 801732003941990438) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 7305676346494193844244) (lf 114912858300559) (lf 114912858300559)) (lf 139104933028083) (lf 8043564121643404345360))) (node (node (node (lf 44533509398537) (lf 8043699236229295472668) (lf 44533509398537) (lf 44533509398537)) (node (lf 30239992635415) (lf 747682203089190920) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384921) (lf 6272640672762163413028) (lf 14564384921) (lf 14564384921)) (lf 2105473)) (node (node (lf 119859250954395) (lf 9372080996614564446262) (lf 119859250954395) (lf 119859250954395)) (node (lf 8389107765) (lf 6051207673089068548108) (lf 8389107765) (lf 8389107765)) (node (lf 17114587355) (lf 8707755008982864412714) (lf 17114587355) (lf 17114587355)) (lf 3326259)) (node (node (lf 12282355879) (lf 1098966829294845966) (lf 12282355879) (lf 12282355879)) (node (lf 13893181639) (lf 6272640660667535507470) (lf 13893181639) (lf 13893181639)) (lf 139104127639757) (lf 3424633)) (node (node (lf 12819226795) (lf 1157533967831318578) (lf 12819226795) (lf 12819226795)) (node (lf 5436448785) (lf 6567734527049943171094) (lf 5436448785) (lf 5436448785)) (lf 17114800343) (lf 9298113855443775946768))) (node (node (node (lf 46732801187861) (lf 7822230222052832739358) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 1098968476816801800) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439179) (lf 7748434241857140441124) (lf 121510733439179) (lf 121510733439179)) (lf 3547567)) (node (node (lf 121506572230797) (lf 9372081008709192351820) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341883) (lf 8707601870102859120652) (lf 8523341883) (lf 8523341883)) (node (lf 106390194915959185433296928) (lf 8707809056576439468082) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490121)) (node (node (lf 102816082665643) (lf 1157516373765963798) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314784459) (lf 9002956941965119864846) (lf 129207314784459) (lf 129207314784459)) (lf 16174932143) (lf 3506557)) (node (node (lf 11879686313) (lf 693631310173929480) (lf 11879686313) (lf 11879686313)) (node (lf 185823505580115) (lf 7305676347593705472022) (lf 185823505580115) (lf 185823505580115)) (lf 2039993) (lf 9297969744653746339864))))))
set_option maxRecDepth 524288 in
private def p25395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8240374dc387ca370a6ffc3ed097214722cac6670b29374e2e684c10c85042e0a0810a9b9f16ac206498385ca18e24bfc5010a0a0eb24b6c45d09c60f9c28e495d8a6e163a482c56b06ad240e09e802d096603d2404c13905c200ac07a46978cc612b42dc863a8d0f0a0c22c84ff0d0e02ba33ec67d0cd219ac1a583450d2e003428a80bd1012003c48a8903120a148c4bf80ab124124164c180ab1251240e4b6852312e919f61a583450d2e003428a80bd001e2454337866d0a0e0d24039867d0b5614bc7078175089e08ec46fc421011519f6334866b06960d1434b800d0a2a02f4404800f122a19b44828507066e09dc46f867d012e240c697844e8cfb1164141813b0cbe19f405749158cde19b4480c36b0a590a06140816491770e6c01c47218b5617aa34bcdff0cde19ac33485190a0e384c3f2869706be0f543908e130cde19b41a48345066e14bc0ae817503d222ec48089150a46248402e8944922b24a402e894a920306a41cd803a91772574291895a8d2f19a433786971176373c6e948bb8cd219bc2c646978cd619a44808e130fca19bc1a585150a0e0d1419b80bd0266202445b8045122a008c2c6869711751a2639c86889c270d2c28c834900dd38460fa83e300c5383e33686690bd5383624883849c1710c41aa4e098cde19b428c850707aa0d7c29648f9896a37c431d877f0d531ce4354486d8b3e148242dc5a50a41209e47c886d10b6032441348f99c12227406288f89c13031c06188b09a670a9c6994833855205ea3dec66f0cd2161a3d3c8330f4e00c43de4833805a00bc419461f8b4e187a703c2130595381609d84b500ee37c235dc74b0d7537ae09d8dea8ddf0cb405886ef0d271d843494e038dde0cb2700c66f0cd21464390858c9bff19bc336852c9bfb163434bc66f0cd20d2419b815d1b9e07a233ec6970cfa1d942fc4dfb827602cc0338df98d261d843424df78a820e12371c7850dc537d639c86969be714dc2c34df185ca03d26f2c5b71bc937be27f86878d261d84399467b8cf61a1a356c7850d5937b604e8d829bd702cc35180f49bd30ff4698cd310419379e337866d06920d140ba852e8d1710c41ab467f8cfe1a2a68ec5431a3923f6337866d02d614ba351c6a30ef21a423a4c67b0e912396472860b11f91afe33f86be8b2f07d41f185969bcb0b7c31d47778ef21dda6f1c5b10a411a6633f86989bc300346c14ddf8b6208826eec33f066e18841654ddb8b5e0b0c1104dd9858603626ebc6c50e3137561a48337002e00440f44dd386920cdc009800d03d1374623a83fe9b9f150c2c34dbb8cd213a428e483183fe05340ba42e385c60b6416a883085c720b417188589b6b36d407a47218a0e19a46dd441389fe1c84209464d89fe19346d2872e9b9b0504175830b0699372e0fb81c29b6707e401b80d9061a36ca6e4c461086536f61f384dd1b8a36f428e837d1b8f11841ab4dc5896e12e41ab496992d2259c1a64dc386fa0f52376c6ed065937060db81529b7b0f9c6de851c9b7f19346d3cda7065936f61b483d49b770f542a085889b7309dc6dbc5ab043d36ae15282108ebf19fc39d415b82b609da181c3031b5519e633c875e9b6b13fc35187790e611b363bc86cc9b6705fc0ae81e89b630504263803502111c8639887790e411cde33e873709fd36be23d86729b5b0b8c2588553033e0e3c368870f8e721c3a6d5c2791b530cb46b08da78dd636963c287828d1b1dac3464da3992e11dc6494da187fe367e06887190d371d6434d4d9d8a7215ca15dc2bb03151b863b086e09b37169c2904d998b4235da6cbc14d1b2b0bbc12649bd8a72148205cc143017125ae4b5896d069926ee4dd89bd0699364e120816902a136360438d8d0119364634e8d8f8e861b1a6c6c4651b05362e11d80869b130ddc693cd2702f5361e2d785209b0b050c23480bc9b07050c05e412b827e0c3c0954d8186f235fe38287189afb0344308869f1af71cb43b84d798896353a6bbc5470a4135d62d38d669ae715242904d5f85ca357a6b8c5430a4135be2a483868dcb1e143724d6d8a820e1a6b5c5430582062a6b4c5ab1acf14fc2904d658ca617ca6b1c6530a7e161a6b0c6610ca1357e33184b5065a03d43768d5d8ef21a8a6adc6670b2a356619687490e961bc26abc421081535562d4840c8ce7034434e86731aa71c1c1bd4d518e321db63ac876c9a9f0dac1b04d4d835200da6a5c18d006d35262d585208eab08fc3a2c5ab04391c8e3c287228e231d143c287108e3b0ffc33ac71d0b7a19d43aa4d478b56088239ec7690e7919c60bc86c10ce21cf42ad4d418496054a697c5a91a5d18860aa866f0cd619a41a483370a7e35042d786210582161c2c4805903d11b2e0e6817c8cef19dc3654d4586f6350e693817c9a8314fc0aa866f0cda19ac334850f0a0e169c30f86211a5e161c2f585ed08d60a5424c843504ae0f1c6a08d330a46279a6a0c52313bd34fe3b586809a7b16b429047058eb21c1269dc39b06ad34e62db85b51a6f083c69883fe9a6b1cb438e471b8e861c6a699c401042234c638e872d0db934be3368669068a0cdc2f585ed089209da359c7690d6534b6114820e9a5710840464d298e861b6a693c6c91a4b1cb43844d238ed61be2362c7590d8934862f5826f089d347e3b586b69a3b19bc33481db0b11) (q (ReplayFast.packedGroup 6 0x1462733c2570bd9399623b83fe9cc719e43974d279a4e0de2730c0f7007934ce23c8d329cbf224c44280970fe53976303889c9cb70e6c1c14d438352053a4f1cd4306ed187e1c48d9683e319bc3358349067e245402585370ade15b41d581bf11fa07c4291861e938f278c29189c69cb314dc4364e578a6e14826cbcd9706ed391672285929cab19bc3348349066e07a41e685869ca71dbc3634e518a7a06bc0c34e4f8eee1bca726c4750801392e162818a86fb0df424b4e49857e062a723c4751b0139163a487889c8714ec1d083829c830a943404e3f8a760e0a09ec13d0e621cbc33d869300ca0c9c0594105820a0424178808a9c7b12dc24e4e3b85ea070a71cc46108b60d8271bc4251c6b0da41aa4e338b5a124c2054e31829e05440c682231c2d268e3bb86ec934306340a982230712154c1ab840f0b79253e17781f7069925364a7894d06991c464d189a106990ee61dc87110b2938be2d085cd0c4d38b60c6817a9c571c141bc499d82a6087c0c6899c848705cc12181509c5334e4713c6c90dba239a711c38906ad365e6cb870a9c330bcc3234e1782f60d2c1074e1386d60d4a708c41f06ad383e2d68d669be3107c2044de580d200da6c0cd810801377616187589ba70dec6e1cd7f07fd36d606d814101fe14724a5c477129536c66bf837a9b2f19dc0bc4625850619f2311c6250a3e188a6c7c3e506a535ee358832c9abf11ac1bd43fb86aa0d4c22d84bf0a390dd61c4837506ae103c1fd4d399a6a3494697c47706f20ffc68ec38913e3103c1ab49e98e9216524e0c2b31381277e115820c93ab0fc403749c1857a0d324d9c24702a5185630a8520935719542c3499d852a05ea3aec75d0eee18da4cac7330da9260e1d4835692b70c54099494b86f635fc3a5494585ee191a486c1c702f123e6151868091cf0a8c418c20f02f61e161118783831a054a3bcc53f0ebd1dae39b878a8ed3065c1c5855a8ec311dc6c0874a8ebf1684290475981ee037a3abc6df0e151d4614a82208e9711dc200474381ee02323a0c5930e921cc209cc1391b691a1e1f08e16827704ec343473f827223e239dc1391abd143e697850e8e73115470c40bd852202f2396c66313051bfe3328de48def04e46f8415b850e056a2fcc6650bf103ce09c80f281e304e407840ef827203ba07ac13901e9193e330864e8c9719843254061827a01822fbc6650bed019e09e806680c704f403140b3827602ca057c13b015d02b609d80ac816304ec05846378cc618da31dc6630c7518e633186388b27199c2c946e78dee1b9a369c6f70da51aae37b86aa8dd31ce437f46b18e721ac236fc6e90dbd1a7e396869e8e271d2c389470d8e961c32367c74b0d9d1c963b087248dfb1d8437e47298ef21ca234ec7430d391cd63ac873e8e671da43a844ff8e7613fa398c73509fd1cbe39984fe8de71cc427f46f18e5e13fa196c6f3065904de378832c823704dc08d411d826e0472032c13d00c9047e09b811e8e1313746e146978cd6374a16fc2df0d2d1be609e8e108b2f199c2cb46f5851620c2375c28b1b2d01c60a2807080db0514036406f828a01ba083c141020d04160a08104821305040844133827e04ca097c13f025d02fe0a180be8177050c05d46478cd6191a096c13f025904c609f81308c8b19ac32246438cd6190a320c66b0c8118fe335863e8db7051470746b985ea36c235bc04b13a91ad63b086b88d0308441a5817a8cfb0cb427f875f0de9197e375832c8ca30cb437b86f48a330844283c17d0697363c36d42598c2635ec384419b8a7a06bc0c440a79126239c02287ce809719bc33686690a32141c1a483451a3a150c2c38589075e071c0f083d5014e0d2c690886d0336256c4e089d10a5e09640c486510ed61a040ba89210352251402e804a8ca306340b186b51c4a26ac0d4861f924200044a242598cda3474334866f0a8616240f085190b0e141c1ea80a7069634840cd852d06c6272c4e089c310da274430f89d3075e19ac14a817f0ade273431686510ed61be41ae84350be2095c10886df0dd21d5c3b9861107f216f412c8de68ca31b5c696820f135609661118152833719bc2a1819b03123474291866d0a5e09641a4834502e909660d481f1925200044a5419b9a3a19a433785430b12078428c85870a0e0f54053834b038e148c4f38d2113be21b44f8861f13e62434336866b0cbe0a540bf852f0ade058c4f4862d0cfa265436b86df0ed61ba435b87410ee60564308825904ba11ac23783850ca20e243c1855b0aaa1e140f8839b0dd6252c0cd832c932b083c696822302a626ca310c46b07090d2e1a583371a5e16a424882bf044209bc709461f8cd619a424a861e8a1f19b433485150a0e0d1419b8277089e17c2053c5430a0e3474336866b0a1e0cfc19b8e231a5e21b431089c1132a272c4e880a70b4e0b2c4e9849b1a71029e3368669068a0cdc2f685eb014e09da310c66d0cd6143c28386211bba126c29189f313be26744f889e71a730a9c23c88f51a7223da712c2290295388e2a18de31a4319b433485150a0e16ac69085ec9c4312441c3476f8e861dba70fc47b06f51efe3098d510801012670e87ad00921efa70ec045008e21e270dc23b0119386609c807904fe02ca70bc02503de00ac6fd4e158b861482709c0e1081a139c0994e0f87ea) (ReplayFast.packedGroup 6 0x3b2c1d585711c0215ca77bc5a30a41399e15f823b0432087c28f8e49031205440fb8313034e399a77ac6d90e32083c1ff8223081e0232779c2bf1ce13bc6710849103bb147c20641d383ba074c1294eef843e0a141104eed87360e02775c05100753a5e29e8e969ceb0c2c0a98e7502a110f620a83548833106421e84069dd311d46a8c3ff1aa21842773c9f309ba0e12725c54703c2392a772c36b0a613b8e0ed858a939f148c4e74ee1867a0d1c0e08ed89dbf18b438e4edd828204fc19e83351ca1272629189c89db70f3402d4ed9828a050401b4ed7828a050401c4ed593263b4e291899a8d5b16a429046a181e2046c35686a09da31a4c70146a3863a0c7c35180f49d9f0b9431b4ecd8046244a765c1bb02a53b2611d81509bf311e420045c18a5e0a3c2e085ab049d1e563d580930f2913b60fa83e30b2904c61418459016237e4032412b89da04ca052c5b1014a0884095830f0262111476440a58b620c5405281311d9313842064ec788f20ffa762c4bd093506ce0dc81b304a53b0e0d881b704a53b0617986969d7f15146cd4905920a175a75ec541079a0e0a75dc43707f93ae620780888db705ac36d806d07e614c275bc16b029e1b6c0d885311d6b0fcc0374eb38352062274ac1a11d293ac60b5828f02a13a560d3816b02fe05841858151050a094a4ddc1a9030e06244dd8e949d5f152418cc3190622062a233c46708c60d52756c54906260c2c0c54eab8c4618a42d086469d3315247478153029e06241738e9885db0bb40c44ea98a923a8e75183829d4f136c167845d08b60d52752c51d09c60d5422d82ce9d470d5c1c2835308c2137425b83e7059d19a626d86689d2b06a46a18e8d1d2a054a750c62d0b79374e23a8dd29d3f393c31b4e978312061c0a781531d1e0b9c74b4e9585ce3a5274ec543030d3a6e16280de9d33152473881871d2f0c3474ac1f904a53a4e263810a9d23130c0854e8f82a60a2c0a74e8d8352350c14581529d17053c17781509d1305ac0a74e8785e2054a742c3eb00dd3a0e23a8e789d03062c17481869cff074410181869cfb150c0c44e7b8a86163a334c45d0cd139e61bd8d7f080139de2a381db1c950da61cb8369059d39d61438e6e814b0c540528e7389ce04ca6f3c54303b639cc6f3830f002604ca6f3c5431bcd39ce27584ed0b1d39c62a481889cdf07fc17482529ccf0a1c1294e55827e050415f80d89b1705040a18d8a9ca30b2406c49bf8a4626fa71fc14102860222403c145027e050c4038795008a1fd2704c5b10811380617985650d2e0d5a6ffc56f0ae20bcc6fec4c50c85379e0ed818a825b139c0964dd58ca617aa6e6c30f09c2035c097421b847a086a6dec2f5020d36d62ee89bc9a4311242d4840881e712d43bb8d5d0d9a18e407982a9033927ce1cc8e3e93cf0bdc2b5864493a715e429049d18c8a14fc3af8646939b040404346a38d4602ba4e5c5c505e6148429f8644938f0dc429949c383b639424e0c3ab06a526ee0c3830d031126d62cc899d0632161a4cec5990b1525d6286850b0a02003c00b844f0b5225b44a784bd0986102a4b6c4b9097e102a4a7c03d0072080403741038a16040c20ec41d125b0234044828d1b0523f62cc85708097012c4a743fb80960fea337c04b1b6919b602589c08cd3012c6ff451d809625b21a6c04b1b790b460258dcc859f012c28e425380960d32128c2cf065e0b420d2c2530672094202cc1a5030d012e02c88fd0a3e012c33786690b12395433689b4922b34a4696462187121882025c915009524a673588ae9243031442c48fd80b2232e2a08520919323244658607118523560cb817890eb1364184864c90e70c2432747ed903a024c3f6480d8b5a35da3dec5a71aed1ade6d2864e8cd7217c45080c311c5124e24980da8a2b203443a80c710e5143e11488d486eb01140218d9686bf151c1628188869312d407a43458b62087a19fc76d0d8a05ec2a98610866f0aa40be40598cde19b41a48345067e0cdc02c835f06ea012c4dd800f1c010dd6337866d0a5e004433786691c1237f21afc66f0cda19a4297852d06ea00441af8dfc86eb016429186b683e3097c106405980b200440bb8dd51cdd016647e8de7031a24b4337866d0cd2271c006850f038e01640bc87bd0a7e1b0c28f8d1f03e2270c29781631cce05620f8c929031a05e4360873d0d9234d428a83451b0605dc19f834903e20704337866d0cd60cdc297814d0ba2148c4e6892113a62744001862d12d6156c045835b08420dd44e54929831a05e43648d97133a0e24692837b125227cc001847512ea279c46fc42106ad143e4e38515068a00346c188fd02ee0cfc1a481f11bce0704337866d0cd239c42c4851f133a24a4297814d0a1e348400188df12e92676337866d0a5a0d8c0bb833f069207c40e0866f0cda19a4297814d0a1e17ac4ce84350d86348c1ae4e718cde19a41d7858c91fb05dc19f834903e2379c47e81c09bcf39c400b8de70cde19b4700c52f02ba3802738c1771bce0d2419b81e91cdf19bc3348e6e9bcf003c008800d1bce054c287823b1ce2148c494800312e939c61a48345067e0cdc490800312d539be704858c938f05dc337866d06920cdc70081e9136b0574297492d938e24b447e80051369271e48a89c69cdb151c7254e6b91ee030c4354e69854a))) (q (ReplayFast.packedGroup 6 0x1ad447087671172008c39c88eb0e46191c7358525096a1cb40b288f3028e0f8c2a78067117a009c0e24767812e1dac32582ab0ecd1dae09f889502820c2418088270bc2235a325c141012e214c09f8895067a144416e82e511a2192c73547678286200c0a08853028a1f4409a832d0ec614ac47047639bea1a2422b87268e4716cc2e38e6b096a18da155c1450fa207cc0fa88b90a4e23ca04bc05f028a04fc09a81410fee025c06182d70f5a0aac27984fb08a6115c22c88a9113e22b435d85df104e1b94378865103e607d4438852911551bc609f827f0a5621c2372c78d0c9d1aee09f814105f20bfc44386338bc2209a155c13f012e030c0a287ad05ae1fdc02f8343026a050419e82ab10e2008c0f9827f0dca209c37888ab0cce0f8c31982f9110e178445686bb1bf6019c03980770d0a220433c86b50bee0a042d9814704a91aee13f81f3004604fc0a0833d068e009c01580e50a2a02cc0e28695028e1aec140463384fe07cc011832d0c661a2439146f1828a04fc3d681350af615f4451805b10f20f6c70e82fb121235ea372c7f704fe051409f80c30f5a07cc01182d7026a198417f86330ca20cb4072878d0d12019c27a864e855704fc04b80c3028a1eb43fb805f026a050419e85110de20aac18f827b050609f444388ad1102149c45583e30bc2209c2f188a909a2193c3c587371b52192e2e486468557025c061813f02820aac17d82f905fe21e444388270b0617362f3852089ab11b432342ab812e030c3788145027e1eb402f813502820cf428882ab03da07d443c88ab0af214a42bf857d113e228c4138eab07c21354322864f1b521daa155c09701861bc40a2813f0f5a0b5c3fb81351c060cb434986890e4e227c155852b11590aae04b80c3027e192c44087f7028a1eb409a86f105ae380c349832d0d121c9c44f85291156197c37286510f020cf428882ab0c8e17343ad88a68c9704d404b80c30de20b5c70186930fee01dc32580b28eb701e400d80b28557025c16b80c300be04fc0a0833d068e36a4457872d0c6e16dc2a785b311021454375814d041607040bb82aa8e4f00941f0872581661c8e07280668de304fc33386651156149c456464b812e04fc06187f7028a006c3d64633804607cc76880b2812f050404b886b0bf3144419e89d088db185c4364097827e050440f82fd0fee0b6404b8869050611643318141028a1e8c02f813f026a17e43ad87671b4a19440f681f51072219c2be864b104d10e611085e91b9d025e31587f7012e188c02f8141028a1e8c499802500462174295882a827b008c4994097827e050440f87f700be050c2f085df108e018605480930ca6263a02fc13f0282050c030813d0bb217842ef80a900be10e415487f7012e030c4328847013211b204bc13f028602a444388a9012e11b66b88980887304fc0a180a90a220cf43028645112a23dc47688d70132262c31685fb1319017e3028511067a191409f8135028611b423c84730c621b8c3f5866300be03143b18e5f1126114c39787250871017e331813f028602a40a281350282204c3d0884310a2024c13d830108a610e44c587270e4618cc34c865f0de2017c0584631827e0504490413d80c2144419e86050c8a04fc0a0813d0c62248606480c70c162092318c145028220d43188763018a1e841f183db10aa15ec42646318c621b8a464c145027e1ea40fa8896906b04fc0a08899018a215a3f5c13f028224823b1c145027e1ea41f183db112e15ec44746e3827e05040a187eb018a1fca318c47308da04d446442998df203940574261828a04d40a0814310a621ac43487a30fde219c14c82a10cc60a0c22c81f507c619443b3874f0bee18b42c9413d8c0a0184288833d0c8a04fc0a0813d054e0a64150863104c2134e43480c3115909863fb8145026a0504332828308b217e43ad87630ece1b8c3a4865113ae23244fa80c309ae134c08987a310c2219413081ed0b0a17a441a49f5828a04fc3d684ed03da22ac2be887893af051409f89d701861eb427683db115615ec45149d7828a05043d184ed07b6219c2bd88608c630aa4288833d0c0a191409f81411b5221ac317863113ea275c731c54310d936a606184b5115d1fde09f814102861fdc06187ee9193199414184591cc617e209ec145027e04d40a08143112a1f4447b8853100623d433184b5050611642fc87630eca1d2427688f30af623a426b83db0e6d0186288833d0c0a19140a2813f026a05040a188270cc23c5c78a88950fa223dc429880309b212d46d481f503e607b447988b91192149c294857f11ea23844748459004a0f840228731027a19ec07280609b5305044298511067a181432288f7096a0b9409f889509b20c2433081351b5204fc44a84d90286200c0a287d10cc204d413f8283117223d429388f307c614ac2ca88e10e9a115c39b4d7b80ca19ec09b411f812609ec6bd811e9e2f04fc0a0860d0c1224a278ac13f0282181c490c92111353c4e0a28141067a0d1c01c81c49e23267c49d838b13493c3e1368d469e1b12f46de4f0b855e087a784c28d0106119405f438f80120e3a783c54907053c1601a8e929e0708040384425884a10ac1674f0187320e1277fc54303c2062a77ec2f71df707dc0df46298b4e14e43144d9f9bf211e46cf4ef9870a0f941c34e018376) (q (ReplayFast.packedGroup 6 0xcf4322853f0c8e050409f81430fce272c70a88111036023c03d896480c304fc0a0881f1026037402f862b0c160aac4d4405f828a04fc0a0805f012e018406480c70f36039c41081f507c60a041a4882705fe18d21a4c2810282025c03080c9028a04fc063879b01ce20841f18667026a0cf4288834909da1d3439b84a70946209440d86450c8e185c70a4349828204fc0a187e708a6116440e85df10450a060a0809700c2031c064813f067a144414082d905a6209440889cb0c8d0a0603080970192031c09f8141099a209c26588190b0a203c17d81430fce132440e85df10460a0c0a2879b01ce2084076c3e303ea04d46ad40e7812e018406380c9027e050407384cd0996209c2bd881881cf025c03080c9018e03b4073813f028217e441282d9094e198c0a2879b02861f9c02f81350e6e13fc3bf86bd0d3218dc1408815004a24cc155c6530c450a062d980ed027e05042fc8825028a1e6c0a187e706860cf429285291046202c14185b7004607cc14088110166051c039825481db04fc0a181410fce115c22c88150a4a208a073c061027e025c06480c7028217e441282d90cc605143cd81430fce017c09a84f507b60f8440c88150af615fc2928827101e208c17f81ed050636fa030c09700be051409f813502820cf428886e300c2204c3d484d501ce20d414180ed09ea0f8c1ed8897111e15ec2bf89d1104e21dc3f5830703da0b946df40ed812e1b8c073883508b20a0c26a813f0282018440984a9028a1ea402f81350556209c266873709fe1e2c33f869901da193c19087270a9a222c011852910dd0aae26a80970dc6039c41a8459027e05040308813095204d41a484ff0d3219fc39b8765050605143d482ab111e153c2be85f910ee17dc3f581ed008e16d4393806311221bdc445454f827e018426a80970dc6039c41a84590282204c254813506921cdc3a68897119216522a6c6990cfe1c921a4c061027e025c265888f055715ec076c061119204fc44b80970dc6039c41a84590506050440984a9028a1ea402f85f909da1fac3a6874705ca1a24354877701da1cb42d985b50b6e15342a7889110fa22341a4851481cf135409f8061012e050435a82ab01ce132426688930bbe209a26ac13f00c2017c0a0833d0a2219843318911104e135444d42ab827e018404b86e308aa115c448888b0dee1494464813f112e1ad40a287a90a5621bc01180670d120aaa37bc13f028a1ea40a08813005a0d3c44646b5827e05143d4813d87c60f8444b85251115039e04b813f0282018440984a9028a1ea437181350e6e1bcc27f877f0d7a357433f869901ce225c293852510de222c0f9827f0e4d039e04b813f0282018440984a9028a1ea4371805f067a14442c881f501ce16cc32387eb0e5a15342a7888d0a2a04f4448834910fa09f4393834f11150d2609f814110260b940a287a906860cf435a80270692019c039802304aa053443746b5867a0d1c0e2814d069e14c209ec13f028a1ea40a08813067a0d1c03c85b90dee21f401381c5028e0534437802304fe0592073c13f028a1ea40a08813067a1444767889b0c8e171c2e4889110fa09f43ad4061828a050404b80c50f4204f442a83e303ea04fc030882701ce133c02f86358c9e27a43c44301867a144429f8eaa827b04fc0a08061104e19840738145012e03143d084cf0dc6017c2fc864f0fd6188c3c3878b0f1a129c4fb8679060220d4293813d10510c060a281410f4204d414184590bee1cdc31a83db0ca221340f6857f106d01860a28141012e03143d0805f027e018442a857d0af620dc02d80430ca62582030c141012e0314371805f027e050c18088350bc2177c0308842860305140a080c50f420f8c0fa8667099e1b8c09a84590602050419e8511094e2164322861702820cf428884a7094621644278e150c8d0c0639b82ab8e9a1652073c1450282025c06287a10dc604fc1908309022a04441828301104e20dc421857d0bc2215441a83e3003604c204bc13f0282025c44a80e711e60aac236c309060a209c2be88c28557050404b8853027e225407388f30bf239ac17284b50286200c15588f508b20a0c35a81450fa2017c09a846d104e1364327878b0f1a1cdc32883db03da192e474857f118511b60a287d1027e225409a857d0af6230c47481ed09ae0f6c33e429989b221ca076c75d0bed039e0a1809710060aac47a845905061ad40a08853028a1f4409f8895026a0cf4288834703ea0f8c09d8e6b0c8a191c2d080ed01d20b7417080e701d6234445e8dfb004622e40a68d77038103b609f889502820c24236882681d30a641f181f50cfa0cb407480ed0d1237d437c810f015d0a660fa8298827707d422c828305ca04ec14cc119022e044c19686891bea0a6209dc2e5096a0f8c0fa8459050619f427f8115022219fc37c80e502750aae35a80970286200c0a08853028a1f4409f889500be04d419e85110c960aac13f827b04fa22e446b88d10a4e1784479882707c6136439186470a5639ac47084b508ae21d2391c14310060504429813f112a04d42d985cb0b9223ac73584af08aa3a7a35ac097027e225402f8141067a144433086631222209c26a8e6a8557025c3b5864b0556050c401814110a605143e8813f112a017c09a833d0a220d1c19686ed1c061a246fa87630eee) (ReplayFast.packedGroup 6 0x14dc0a2814301ce00c41408999054a1ea429085e50bce02a43e787c5013225e2073c0a7027e050406e89a900be0d0c0a2833d068e0cd42028439023a255c02d83cd01ce267c2d48300823b242c2a58e570b5617644cc82a5027e04d40a0814310ee1fec41b84cf008a12a4460857b023910e609f814101ba039c1a1813f067a0d1c19a81430b5216ac2f285e70e2226640548475054a25e44cf8e5f0a9a010c4ab440580be0dd629b83498b32162216ec1f507c6356410d42ad8b32017a14dc3cd1ad9029e053828180be07962d58e56814f04fc0a080dd1352266415280a701da00c402f813f028203744cc81c702ee0d1c19a81e5132607a4283821104be00344bc41e59332269c0e381e512ae05f43638d29041e34b411189911d9624ec02e891a814f04fc0a080dd135205dc1a18145067a0d1c19a81430b061614140895703d23c3c4cc82a50a4216a42f285e70e22005c05480a7133610dc4bc4281827e050406e81e50691086e0fa8592823b2314463845901e307d41f1874081df116431240ed8b3e039e72b805e80c314ec1d08384806304fc0a080dd1352051419e851101ce0ab4018864300c217142d280ed1331018609f814101ba26a4073803100c203b410f899881db051409f814102860a943d487930f421f5c3e084cf09520c2403b82dd0d42024c3404061867a144409f814101ba26a40a280e7055a190c01881771216017c09a834702861a5c0308999054a1ea43d987930f421f34267856b0ace12a422a807901da1f4c4b283dd04961bcc0df8d5d004e03ba030c05f067a04fc0a080dd1352051407382ad06860d1c19a80610e2211d44cf853b0a41039e09f814101ba26a40a2833d0a22050c3d187970fa21f8c152860913321f8432185a5043e1a5c11f80e70fb9018610f8697081500c619e8511027e050406e89a9028a0ab4321818d1db224ec03080ed00621e9c30687a081db1f2c30687d880c304fc0a080dd028a0ab402f855f00c20e644cf4061827e050406e8343067a0d1c19a84751dee1c4202fc14100c205146a5829b067a0d1c07881c101da017c09f814101ba051428882810c8a26a408e821b055b0ab430586070fad0ab63ea860d0fc9086e08e805f027e050406e89a90a220cf432280ed0536265c4d2821b028a16ac2cf8999134e0a9431687d4843703b402f813f0282037414d8997134a145c0a285110286086c4d3862d0f4a1f543cc82a51332362c21c8965086601e43ef421b86860cf41a383350a4215044cf84750e22107c2e785df0809047602f813f028203744d48511067a1914076829b132e26940a287d10fc20a94304862d13321f8c4d385a5047a086c2f085d081e303b402f813f028203740a287b30f720a0408e406181da017c09f814101ba0a6c4cb89a5028a0cf428d8511068e24ec0e1819700c20eb478887b480c304fc0a080dd00be03b414d8347067a070c4d289971276065c0a287b30f720474302879d05ae12a403084cf05fa050c3c8834306e6151423e872b0dce1aac15680f1041601cc03b80790f621edc717824e823b051419e85110c8a26a430587ba81db017c09f814101ba03b408e899f071237da08ec389028a05041b980391e2103b609f814101ba017c4d2829b132e0514076805f027e050406e829b00c204744cf899706ea132208ec1410536051419e8347023a22ec0e1411d827e050406e805f1db224ec276811d005220b2276ced912760504014882e823b018426782fd06e604fc0a080dd00be269414d899709da255c08e86af0e52143c338854d828a04fc0e38eda8a1f129c305847c89db017c09f814101ba0a6c4cb8061134a010c0bc86c10e7a156c30584ed0a8a26a2276c13f028203744d4862b09ab169c31344c992ae003c1a4c99300223b4a180c4750e210be617c88fb0c1a23fa17cc8e50c0e182447142ab8bf614b214fc5fb0a5d0a6e6b8813f0282037402f829f0536267c4d28343028a0cf428d8511068e0cd42d3859f0b5616a432289a9134e2664388862d08ea23ec1d68d4d13220934287429f8a92062c6b7813f0282037402f83c703b63b5214dc14502820e24788803f1a9a3c4a076c18d032e00dc49d406181da194c03040ed8602018204bc0970c16182445840979cba2252030c13f0282037402f89a9134a018431689a7012e0a6c44a88770c0e03b444e429b827e182c3048879116203b62c1886c812f04fc0a080dd00be26a44d280610c5a269c0a280ed0c1618243d688b1008e025c45140ed827e050406e805f13522694030862d134e051444a87a90c0e011c44e888f012f16044364061827e050406e805f1352144419e8645012e01841a18347066a22bc44d860d05ae22dc15580ed05f60be414d829f10f622244cc89970b0a17a46e78d6f0e2211d44cf40ed827e051407687ae8557050c09f87f904f60a0c44485e11169011e0e38145027e0ebc023409780be04fc0a080dd028a0cf428882810c8a26a41558349115e226c3d7860d116e15f42bd8097008e21ea1a4c13f0a220cf4140864500be050406e89a90556269431689a70992225430383491139132609f860b0c1222c41a4c57510d90aae44b88ab0c1622ca140c6530601039e03c8964812f04fc2bd85f91149011e02d804680c3050409f805f01ba018404b8824808f011c4ab40978a22)))) (q (q (ReplayFast.packedGroup 6 0x1fdc09a8141067a144407484f308a6115422c84571152229c140889f0bbe1bc441386510dca181478b85c70c8503a609f803100ee030c3fb805f0a960504074827b050609f444382811102178441380f3060236a478b872d0efe046426885e3115104660a2813f006201dc06187ad026a1cdc1f182ad080903ce02f833d0a221724075c6290c8503a60a2813f006201dc06187ad05ae017c2a58135028204dc32886ed0d9e1c343a4878101d203ac079867d1b5212cc335856505ba1012079c03100ee030c09f81450f5a0b5c02f854b09e2164c20280f3060218e404b857b0afa387445140f3828a04fc018807701861eb416b805f0a9605042b385650a2a2284015838f033d03ae09a807705ae1bb407481370e9219ec0a2813f0062030c3d6805f0a960504031802b005a1454335856904361012074c145027e00c403b80c30f5a0b5c02f854b02820f7c1f1866b080a15942b483010a2a00ac079407780be39640a1880302720a0422c8665023203ac0a287d1027e2254018805f026a050419e851100ee23cc09d80e911ee0c24321832981ba209a03bc13f112a00c40a0846d00ed03d62d389bc80ef04e41408665023203d407581450fa2017c2a58135028201dc328847d0f0222f40158951007e159418084b50c7501de0a1880302720a0422c866501ea03ac0a287d1027e2254018805f0a9604d40a081ef03da22f446180770ad215f418088e3104e12d431d83df09b2393a09cc11901ea03ac0a287d10286200c018805f0a9604d43b580ed121e0b7447985271172008c498411981ea03ac0a287d10286200c09f88950062017c2a5813502820ca413d828304fa029c14088d10bc2209c26c81190b92172c18088eb096a115403c863b0e7e1dfc015802d0e6e22f433583e30ad223ca08cc14310060a0c140827b014e09fc45c832700be0cf428885271b6a23cc3218349060103d60a1880300be0cf428885b3023223dc32180f504f60a0c0538db5050103d602f833d0a2216cc08c88f70c8614e40a188030a2e03d4039807911d634f421940f5828a1f4407a88bd03de03ac0a18803006204d409c84fb09ee116440482810d521dac1964139828a1f4407a88bd0286200c018813f02821a1c4708139096612bc335834f11d504e60a287d10286200c07a88bd0d0e238401581ef01d604fc44a8031026a20246f586a50d52008c34988b9015e14ac08882810cca0cb208cc1450fa203d445e802b03de050c401813f112a00c425a813905021164141811900e61cec08886a2823304e414085b511d616dc468814310060a0c08c81450fa203d445e802b03de16cc075803100be152c1a1833d04aa051c1a7819f11c21d8c3684139828a1f4407a88bd03de0d24479866301d6050c4018031026a1dac29385251172238413f8763065904660a287d101ea22f40f7834911e600ac0a188030282238c01f81190502149c76688b8823305143e883df01ea22f401581ef0b6603ac0a18803027e22540188343067a16dc22c828311a204640398255028e36b208cc4b50cc61cec08c813881eb16cc07581450fa2050c401813f112a00c402f8343067a01dc1808663096a11f419381f303ea22e447985270ad20a0447185b708b20f7c01688d1029a095403980f502721a940898693015d11f603b8301028a1f4409f889500be0d24479856911c60f7c016847d0cf6018c02180450c9511f60a287d100be01dc180834911e615a4471802d0aba03ac0a188030a2e0d0c19e85110d4e240c702807300f2234412788eb1bc610ca1a4c4b50cc603ac0a287d10286200c09f88950062017c2a58135028204ec1f182810ed6165c3a6874f0e921a24328834904f622e4053852b0bc22384413845709b21cc203bc0eb028a1f440a1880300be0cf428885670ac215ac32188f311c600b4259847d0d4e03d403984c900ee2342264c343067a361c127447d828a1f441f181f500be152c21cc7490b2503ae018805f064a0b8407582e5117a23dc2b388f3087205143e883e300be152c03386890e9a164a21cc1450fa2050c00d8802811f05040a287a310a600c402f81ef03ea20bc2b3840480f7050c0a087ef0b4a170c2e288631082023c03d8970880b04fc0a08867018622aa1a4c02304fe019c0758650850300c414088f4860300c409f814112510a0609f814109a5029e018813f0282235c44280c5108500c602f80a700610476114867507f9039e2cc852c81bb14e430a40a78ca618a2018c05f027e050406e8031132e26a405381db1326039c08e899f1ade0f1c769411d86860cf41a3833508ea0a042d4871081cf04fc0a080dd0062265c05381db03c2255c02f819b127614f419e851101ce21b432182810b560c040d5856f0afe005408e430180122642140c53d0a4104764bc89930686051409f8335133209dc12f87c911b6011444340e7827e050406e8031132e039c4cf80a703c2255c02f819b127614240a2851b13360f541d987db00522182073c05f0a7a3c02053c13f0282037402f8031132e14f40c54047828a04fc45187db00862332018c13f0282037401889a9014e017c29b80e7069204fc0a080dd028a19241408999054a225430987d100861dc402389571a4a23a41e6837b133d039e09f814101ba017c29b88c3054a35244cc4031827e050406e89a900be) (q (ReplayFast.packedGroup 6 0x18c0638143027e03143f981450f52008c0f9889900be152c0a0813d00ee019c015802d0a2a22342b585630a421fac2ec85dd0bb6169c04b8e5f0152263a03bc13f028a1ea409e81430fe6008c0f986850d121bf43a68593112e1494047888a80c70114018805f0a9605140a0807701da018c03d86e30f4202b407483e307c22154292884881d305140a087a11052008c0f980e900c902b60a281410f4220a401181f304fe04fc40983430a9604d419e810f022a166442a86670b2e0b743a6874f1bea1afc056816500e6051c1168255107503a60a281410f4220a401181f30d0a1a2437e874d0b2621542928849011f115c1b2407b808a00c402f813f02820324405807b0b32208203dc13f02860504018804501921f9c0a2879b004607cc13f805f0a960f8c2cb874d0e9e1a2435f806700120592031c031008a01dc02f854b00c614ac047814502821b8c3d0885500f62122047c0450062017c2a58145027e05040a180c90f361f9c410881500f70f8c2cb8457004a1d34374836480ef04fc0a088350192208a031c14100c6149c42b4063808a00c409f81410192149c4114045806205140a0806310a61e8c02281f303ea20ac20280e900be018c02280310282214c0a287a303ea101403d808f060207bc417856910be12c41ef855d03e620ac0f68839064e0cac09f881f02861fbc2a58135066a116403b80b10122024c08988470e6e056c3bf86ff0262210203bc063008a023c1808141028a1e8c0f7882f00be00c442981f5080a15a442f84b107be0c94195813f103e152c09a86910d261ddc397863909ae01dc43040af821e045c6f780b080f705040a287a303e620ac0a187ef004a14a442e4045827e0504031881f02861fbc0a287a310a600c402f8343067a03bc08c810f0086011441c88610b0a047c19182d5052e0b4c41788410ac203cc1408459026e02c4057802300e620ac0a6825500f6148209bc14100c6046409f881f028a1e8c0218839008a21842c288530062209c09c811705fa1adc347411f827e0504018806301de046440f81450f46010c41c804510c2161441386610272045c087885305fa050c3f78135026e04ec140811f1b7d04ee22c82830ddd04de09c814100c604fc40f81450f460464018811701de214c17e81430fde017c09a8023004a20ac42e852b05021994141865f1c06369433c81370a72193c30a8826827303bc19e851102710466077833d0a22046409cc60501da190a08cc14100c6050c3f781450f46006c08c41378286050403187ef1056217429582810506116419e85110c8616cc2fb4131842a148208cc141028a018c3d1811900ca1a0c6d2868910a604fc40f82fd02861fbc0188137050204c404980950226211c432864f0bd2209a09bc0ef0282018c429813f103e0bf402f8135023e04dc19682d505a620bc4208561027603ca09bc1410062017c09f86610652244208fc1430282018c3f7827b04fa211c42085e101e503be08c814100c6214c018813f103e0bf40a287a301de13c409c811f104e04dc0cf80650d6e1a0a0cfc14302821fbc0a2801b0f4504de0318141027e207c0a287a3008a218402188390062047c41380ef02720464429805f0a9615fc14c8e450809047e0a0813f00c6207c0a287a3026e218408f80430b0a20e208fc06302820c0407784ad10c604fc01884b10cd613c442982d90cc6046440f82fd02861fbc0a287a3026a047a09bc14100c60c0407784ad10c604fc01884b10cd613c442982d90cc6046440f82fd02861fbc0a287a3026a011408fc11f108e17841408283026e19ec0328025069e217209cc301027e0504031881f028a1e8c429803100be0aa4317807710c2011429b886d12be27640f0805a81df0504031885306020b643318119027e207c17e81430fde05143d18031026a04e4304882700ee218402284d7023e03bc42385e1050101de09f814100620c0403188530c12209c03b858104c204ee2ec852082730504031885305b2198c09f881f05fa050c3f7803100be152c09a86390eea1e046d2865104f60a0c42382810bc2209c26c864e823305040318853027e207c17e81430fde05143d1803100be152c09a84fd09f20f7c1f183db0cd6101443085690aca0c0417180770c721e04328827f050620ac074c527050101de018813f0282182403ac57b104d018e018805f0a9604fc03b87f70186046409c80e9063e0a8435d828108b2018c1808da90e5a1dec349813b00ea02ca09dc03100ee030c09f81450f5a1fdc08c813901d20c7c02f854b0542018c6d483010e5a1dfc3b1889f0efa1d2401188710a52165c2024063806201dc3fb80c3023204e407486bb0502116409f814105fe209c17d8879053a05143d682d700be152c09a857d080a0f8c09d85150ad6228401684b3033e1d34344870f0e6e018c1c683b50b0a228a0cfc145027e165c3d6413b87c600ac0ce86cd0e8e164a09cc145027e00c403b80c30f5a017c0a086670cc6101445785650ace228401f802d120d04660a2813f006201dc06187ad03da07d443c84050afa051409f803100ee030c3d681f5080a017c0a081ef0a2a15a4450802d0ace36a4180855d05ae1fdc2a58343067a188c04b872d12a61dfc0cd81bb0d52276c4818e0505461484039888113c2169412a40e9827e00c403b80c305ae) (ReplayFast.packedGroup 6 0xbbc037803685ab05bc0b042d3850a0b9c12642ad84da0582150c4751dbd0a76316861085330c4c02542978a462dd2141c52316a90a0608081ad006d09f62fe85ff1b0509ee01e83f1006d04c61ca813084c336f401d422d862e04ca10dc1430282021a10ac43b059d07d625d863e83e7036424e41f183b63a020dac1bd036a094a0f7c9950b7907b623b82a31a6d067e23b8378833b0a54696416584da08720adc465010d04f631682a70c2102b61b6859b015a360c1498534827711dc1bd4139877a0e541c14137845207c209ac2bf043d04c61cf82ce8257126c011411f8452046615384791a6d045e0d181d5030d0456330830282270a5417c41119d6e1b6a079c36706d1018e1f2806281e3168c6f840ef87323b9a076c01312e903ae29d8f0081d3150c77140dd86e210f2064c1ab1d2d031e29b899c817b14dc4da40b38b4e3592058c5a71ba902be0ed8e7a815b050c05e40a78626056a04bc5490709023e17a8f0480f70c6c0954077898a279a03ac5490315019e17b84c10c8901962cc852e80c70f9c1a9405f8942140424f40458b5609bc10e40318976190a017c1f703d100ae0dd814e804704fc0a0805f0a9600c40228023018e0324032882700c600ac27884f509962064017882505b218e43be87490282051409f879b0af6086c410402f827e05040188065104e017c06e833d0a2200ba031c33d0a221814318802f9cb2190a015c13f028200c403288270056011401180c7028603243f38459028a1e6c332805f0a9604d4033831d05f6203c03a802f104a18e43bf873707c615f4410402f80be00ac3328031008a008c06380c9027e050c0a087e708b2019c18e8065104e01d403d86d3053a0c840a2879b0a9604d403187310e92023c40b802f00ee1452017c02f0339023e031854b027e05040474075827e050419e8511094e12942518825102e206c2af80dd1c2a190a033c13f028200c401580450046031c0a180c90fce11640a2879b0cca017c2a580670e9e01d428a82d503de01ec27c84a7094a209440b808f8aca164c410407b8f02152c09f8135028213fc31c8063104901d60a08145027e1e6c09a807509fe0f7c1f188170ad2208203ac13f028201ea033c02b0062011401180c7027e050c0a080c90fce0a0c0a2879b0cca017c09a80750a2a019c03dc4a7094a20942b5881680cf00c40a0813f008a008c06481350056199406381450f36050c3f3828300ea145422c805f0a96019c41280778ace03c4410407585aa07bc3284067805600c40228023018e04fc0a1814101921f9c1418459028a1e6c332805f0a9604d416c86390ca21dfc0fa81ef0e6e208428a83df0ad2205a032c02b0062011401180c7027e050c0a080c90fce0a0c22c81450f36199402f854b026a183426682ff00ca209425382d90c721dfc3c087370ca20f7c1f181ef102e20842b4851480cb008c17f8045099a18340158031018e04fc0a1814101921f9c14181450f36199402f813500ca129440b85650ad6208428a81f505aa36fa032c05f0062011401180c70192018c17f84cd0c1a00ac09f814302821f9c22c8665026a1932031c141028a04fc3cd83df07c6205c2b288208047017c72c80450062018c06286e300ce017c018804500c603140a081450f42008c42a83e303ea00ac371828308b2152c032810f016210e434a40678282051400d87a080cb05140a087a107c607d403286890e9a165a011c145028201140188063018a1e84267802b0dc60a0c22c866500be04fc09a8097004620a403a84ff0e6e19fc34c877f00f620b40f780671096159403b87eb05c6181c33e8827060a15f441b407b812e05140a087a10dc60a0c22c854b06860cf42b387eb0dfe20ec0a6825500e601ec0594067828a05043d081ef005e019c03dc0250a52212203bc0970a9605042b4856505c618e43f54075808a00c403180c5028205143d0802b0dc60a0c332805f027e0f7c1ed884b109a15a4416857b03de209c184807700f5008e02f8031008a031404b814502821e84267802b0dc60a0c22c8665027e04d404783df07b6212c42685650fd6008c3038074804703140a081450f4204d437184cf012e023c1ef884b0aca1fac2b482e3004607cc2a5807b0c7204443bd86930161025e0a084a7094a1fac2b2884a811f008c0f980af09fe19fc032407b828a05043d0854b026a13e41ef884b0ad2159417187eb0ca21e0431c4063827e05143d4803100be050403188c903de07b428a88770ad222341ef857d00f5018e022813f0282204c25481450f5200ac01886e30506199402f854b026a018c413807700f60f7c1f183db111a225c44785690aca15fc28a87eb10ee0b8431c8307134501ee0188045027e05044138077099a204c254802b0dc61164332805f0a9604d419e85110e6e1dfc39680eb0fd501de19e85110c0a190c78a4063808a04fc0a08813095205143d4802b00621b8c22c866500be152c09a80630b3203c444b40638062011402f813f09ea152c03185930b32225a031c13f08e6050440984a90a960cf428887470eee1cb43f580dd0c8500ae022803100be152c0a2813f026a05040a18063018a12a406387a90fe62264015852b0a4e222c09e88971192115c33385970e9a1d8c39b827b099a18cc053402b808a00c403180c5027e031c4378031008a))) (q (q (ReplayFast.packedGroup 6 0x4fc0a0866b01b6082c28485110cde125c2a4886c8cd7082c072432788d6036a012c015004a25cc001892681cb19ac09540258282050c04484310ce2082c09f814102860094044821b081e088c00a892701ca10d40548257041a1b7469a83ff08d635d406d812a81cb14240a2813f028214441fe871f0dbe083c14a802301b2126445d80011291030e12b84351bd10096012801512e501e61b58354804b0094061867100f2031609f81410822036406d8295064d00960128015133500963388025018708ac03cc01513d90096105833d0686093c2888517086605140a08143018610444f6893100f21fa43cf802506d620f203cc509028a04fc0a08511028601e407287f112a2031445d84990ff9030e09f8141107e21fc06280c31a6d19c600a89e48cdf3b74095466b8ebe36642a284f6825714240954667889224ba332c003000e244a331c5ed0aeb15d4296466182d6058232fcd251abd194e1d989588a370e2469341bf8a3606fc328cd6903e5146e0df81f31c1e13da0f9c509067a144419a81f2837f19440df8d8b0b56146c4b780031245146e28d892b000625da28dc18d028a04fc0a0833d068e35d472b81c30072146c06c838908d60a546934651892635d4284833d0a220cd41648497004513de284833d0a220cd427b4493827e050419e8335092639420f9c2cd093a008a024c3350a1204fc0a0833d0a22125c01180db0599011e0a2813f0092011a0dfc347067a07040df81f31cad193e284813f0282144406d80d9058a125a27bc2c709ed186e29189268a37008c28b8509027e0cf428d83350c9d07ce3288509027e050419e8511066a194c30d85ad059207ca30dc509027e05042888499092e186c06c46538a2e142409f833d0a360cd4011866f058d194628b8509027e0cf428d8511066a16bc2d884970046193e33782cc8c9b02dc21480888c97191c4c18e35059d191e213842d059d18ee18882cc8c7312fc219463782d208cc0a8463582a239bc0a942d784da0b5c0b2463385520a9460e45078c6231242838d048c6318c4688847b189518c623b847518a107ee0fd858c84631dec37082308c5f06a40c1429983fe38ea0c4c28503120a646b544d78822135a132c265046a0872314c0870116130c08441df8b4a087a0ebc36f0a6105b60eb816d02c107560ef81d48c4f150c73f85888c4b18946138c2308ea3082312cda308f611e464644d989b2332c618847b197d136626c847908ea30ba26cc4d91869188e2a481868c2f08cc1328608808b3484224826f008a3c2405446158b5609b42f9460d81b20c54110460b834e08dc0a946098b620872303c5ab1ae108f62d2823d043a39d410f415f8b461794204415d8bf6167c0af815d0bda15f414f41fd862607f4129460382d60542300c3cf1355014e01c83eb00a6253a260c5990ae215b417b84c10c8517f625b845b09b60b3a2f2c5e506a917e612b8d308bef0b2418780da8bd319a41cb851d070d17961ab86690815178e042803c8bb30e6c1a945d5854a34da2e4c2231a6d171e125815089a303dc171411589a204521c0c3e7070102b628980ac83e3150c0f841658b5205920c4c547031103be29d80ee8273150409c415b81ee056c3a145c581ee03622e1c28d049914660e6851883ab075412945b783b601d22c2c0e30b0916d61d9831c8b2f174c30186011b06022a2cac2a3041e1b6436283248b2715143af4585844602322c1c3c91ad910e6153847908711606107856b863e18422b3c63d1b3915962a3847c887b151421e432b8a8a0caa2b1c5bf0add15862918c2e8abb150c64f454f8a8221b22a6c59f0bf6173a29cc59f08b334a43b7820f08b2184228ac5ab1ae5143e29b85728a0f11e468544ff847a054a27ec20500dd13ee0e3833689f316844de409b8156026a27bc4990045034608780d089eb11dc6e1819e89e70a9c67644f188ea0a946a244ed82fa055c108412b866a144419e82cb0255136623b8cc489af08ac08c44d39bfe054a267c2a90d9513364e28b0b1376327a265c4bf0986253a264c1a713650e06286850507da126c1c044c78a7e331225dc59f18d512d62cf85fb0ba512ce07f894e89633b1c236c71908da1c7a250c18d0ab511ce23984a0895f06a40a944ad8b3e17ec2f544a988f60de2033c5fb02a6174c03385d0894f16bc6bb44a582a23a2c12744a384563a82250c5431375127e087867288fb26ec239c1a91db111b636286df11cd1166315845888bf0a8c1538c7888b3088c2ea44578552354222ac2e7049d0f460c9817887870f441e182ce86d30da41084453831a243221ec495070910e60878da0880b0a9c67143f583260c921f1c41107fd04be187812e87c31d2c1ad837a87bf140c09943db886e1d2a1a5c19305460c941a58d2c873f0a940be438f8d8a23521c6c19702f50db62088eba86d3034434f86dc86cb064c66343498a463182196c52318cd0cae24a838686530a9c6cf432788d634da192c2a302f50c8e32480ae864334b414e831f8dbe1dca0c4c2c103110c7621b894a863709b42f7430983c2061a183c0370076131c083430389ba38f2180c0f701110bfe3168ee885fb143425f894e85f70c442c742f987ea14d2171c03713aa00f2170c2ef03810b76146845f1b050b6607180ce85af0b9c6ef427b85e20bbc13d833b05e2) (ReplayFast.packedGroup 6 0xdbc1a9449389c60d4c1f2814486071024181840c884b0d4c201c3a502890fee19c828b0c510f0e04380890446103c6f4438787663a0a11ec3870811006e00d823c870f006c2f241d5803607521b1c01b0c8d07f600d81fc86bb006c325415f8036057a0c4c01b03110d3600d85e8868f006c31a434380360f0a098c01b026106d600d81b4867b006c21243358036399a184c01b1d8506ce00d81b28193006c06441d38036074a167c01b0cd10b1e00d8e948583006c737425380363a9a10dc01b1d49085600d8e9883e7006c75440f3803603ca0dfc01b1d45012e00d804a828b006c1fd4143803619b20a0c01b0a3904fe00d834c8257006c6dd40e580360b3a04cc01b04a5024e00d85a9070e3be420683c90429012600d80930092353a049c391070501262fe8386808f09bc6a3403380663c0a014c3b306ed00961cc853b0ad9008e23a8378803b16a4465401b804a006c0238ed9003a05040a288bb0a120d0c19e8511028619bc01484990046060410d80890862093410b8520808f007400d8ed707563b82014c66f0c9d009600e8025123a002c48b4025803a0d0c19e8347066a00140018968803b006c0a0814511763534249401b8036007400480011239007600d893f000a244a00dc343027e050419e8347066a050c095866f1b1600a44a3894d0036382c27b82c7010d006e19a8343025619bc19e834700522534012836b129210dc00e85090a2e113c00d83631b16251c0a08143010e0224111840f1d76148c38b871f1286348c36f835d041a003c1d78093100e24d2014c12b0cde009400e85170a120004497804906d60394493844f008e10dc04c802880930d542078d8b0cde04fc0a0814309ee021c11180db01b211ac14a80488257199430e40e582860504044840f010e088c6c5866f004a00741a1833504ae09dc4978925041a1b7469a8ebb002e249a014c1450282211401487c6813300940a2813f0282050c04c87ed00521e52024c92f1a6e2492023c025003a145c2848359086e113c023401b866a0d0c19e8347129a009400e85170a12113c4a48437028a04fc0a187ab0fea006c4894047828a04fc0a087ab0052207201fc2230c5100960f9838906ae00fc012801d00922554160898d0806261c2848511081e107c4c4864f12f2126423b802302fe011c1d78dd3131e129c072403f804a0074160898d0806261c0f98389028a050401f89390716262c29e85731c2a186a024c01d0806261c0f98389028a050402481bf0256262c789838b093504ae20180490f7a14f400e82c1131a100c09541bf803a07cc1c48145028200fc49c838b131614f41844049803a0b044c6898703e60e240a28141037e00fc49c838b1316159c7088048864f0c9c1ff461b9c4607ce00e81f3130e100e2a0840289ff076c74e4403803a0b04436898c83e707cc00e82c10ef226320f9c373080604fc0a081f301b6100c1b981f3027e050423583790e1619dc06c801d058226340df8981067a0cd414a82c902f63b6449c819109fe25f224dcd4d1271100e00e82c1131a366400e8373058226342a1812b8a42216c2d1864f02550b0600e8343028a050419e85b30582100c49c80251a9a00e412682550712395471f8979081e19bc45d898909ea261a012c01d080624e40a28141004a3b62201c01d00022462163c0d901b60a5423586708583007410d8963000e24e4160800b12f90b060a081451176054c6a681be804b22ec0df40218356053a00fc2110dba34d423b874b06d20254400401d803e007400a861a803f0074009891e803b0b040128013058e0d0c0a2834702860004002801f00060074010878f0806362c0ba42c1804a0b04328849b1b16194a24dc0150cce0b0424d46678ca20b04163814502823534329c015000a26ba328c2c1002a249a24dc949000e25ca201c145028224dc6a68966858300941638e55027e050c13785ab0152088421a82c108061bec38d849b1236199c6fc8932893704fc0128045058e0d0c0a28141067a0d1c19a849b000200144a68d4d136d126e09f8025028609bc0548435058e16ac11082c108061bec38d849b058e009472a814502820004002893b1a9a264224dc145028237e4000800512a635344dc44038a12144416380251caa04fc022826f0b560884160849b028602a421a800d00260d7429183af1ade100a163c6790ca6008c09f8141067a0cd406d8651058d19e63298023027e050419e83350cf2036c16685af0a8a148233dc1c3029d19e63298023027e050419e833501b60b1a329c0250ca619d62d588ca8ca70094284813f0282144432984991bb2125a329c025027e0112012c025002a277400989be892706fc76c44038ca62712012c0250cea19e42018d71080614841058509092635d42a08e3c8cf30094105833d066a008c33c8493058d19e6011820b067a009419a8679101a0b2a33cc13f0282036a33acd210049187630e89168cdf05040a18421011119ae1cc83528c3b000449b40c58eda0a5414e4025818a009400989c8818b004c335861d004a0d0c09f8141067a0d1c19a866f01b2036c14a846b0ce2086c062852312d5031611580c48ce3082c1a18141067a050c111824f1d7234da337c20b09ef04ac3de8ebf09ed19ae30e80250026273a30ec66b027e05042cf80d901b619bc30e85208cdf)) (q (ReplayFast.packedGroup 6 0x101e210840688ab054c74784548b4b0e6c31385a48de30a9c1518ce288b7116c3784141828217623cbcc13182218b460a47958f2203923c9c3a506a51e4620d89828f1f0dac212478d8a1a144c219836706a918f6225863c8f0f0b6404642ab872e0aaa3c0c2a9066e3644068477f881e37423bec41104561c720c3c5a90a21040608081868ef7001c0048001146513ee23c82a91bf21efc38c86490d8a13ec2c743c7829e3a2c1e3477784420b9c10e447f982e346c5be8cc719fe1dd4675439d890e11fa1c9c39d072603923bac2a50dfd05a61b5816906a90f1e6e581c30406162a0b4c541078e01220b3c16702d20262379c24901310f9e1cc83e701d60d5c6e286f308651dce18f821083bf08fc0ef476b86aa18e41a9476783aa0b22357c2b501310b4e0a78151031a088c357428585a60a123b2c0851d210a4e11f82928ec708e4785475f84521cba3aec6a51b951d6e14586528bdf06b473e445d850e0a2c304406d87e201b20b7c51f002605bc2ff85ef09ca14cc227c45d089d1d3e0b785ff0a5e147c4e986aa8e9b14dc47e451b85363af41e68eff03c2373474e80338066016a097c0370072063428d40d380b6003409780d300711d2e03a8d6f052a11ac0684749879603923a3c00314e11606153862d08f616023a0c39b1d791cfe1e480e48e7300140048a068e6f1cdc680847b19f11cde23b847919f91cc61cd843c8e5f064c357472d85460342395c46b05351ca66d883e281733c2405c82411b0a0d5216ec2dd011911fe23f80e48e4f167429741ef854a18b40f746b7843e0b043a2466f84761b4476487450cde054a348c0f70d22036c2758d4e85cb0ccc35b407f85ca01fa18cc1a70631130629b84c08a1f143c0a9429388620a4a306c2b70c190df61be82de8c4f12441a646018a7e18020e8c1d10c4d19be143866e85bf12e416f41178a86045a392c00f1bcd173e2fd859f0b9e0bcc25a415d82ba0582272c5ef09ca17b202cc1d100b11c8e1f984fc8a1f0d5c760850e8e23026418485b88e1f152472d470d8676041a384c52317ad1bfe12f85188c7b10fc07245d18c7a1742025c30d009507be0f7820e8dfb10842d8823c8df716c42f940f981f20abc06c46f984e2099c04c42dd85ba10221f3c3991b8e19aa077c39913e603bc1f345e590660aa42f243e786ae0d4c1f383628a5b0ea40728467138d0f1607b803687770dac296846300f103ce1e283bb06c61a5407983568def16a472b455f862e39ca1bec5030a160df218ac3150131100e262855f0c890b3e16784db0805122e0038a0485570e4407242078a8a396c2ec8d3b07ce122a0bac5fb055614cc10381748de703bc19e83bf13e5021e07b80868de3106c07246ef84760b0410e46ed80723c3401d43ed86aa0fb41d646e986620ce411a82c88dcf0d5415583ef067911062cf85fb0bde110422680e489971434265414587de0512372c5ad0a211b8e24486648cff19fc1c146e1861e0d1a36dc39b07090f061e783c08da712fc07246d1847636da2eac4750ba91b3e375816087c311dc6928d3507c11b3613d824c8d7f043c6d746bd8026293a35ac60304821ad235dc30b062a036235bc653062e036235ace8902d61a6418481e302c1165e12584230b46165a357c2a51c2d1aae0b4826702c11aa60d48e888cd3063c08a45b982e2053a223c2330095098e131823504311036234846506a9016629e805885bf13741f280e484630fcc334407f8b720b7c03f82308633068418c809886870dac22385a906c201e41a1840c85830c2c0a98151050e0b02353c52319bd122e2a2833d069e122c1c246a5865e0cec0f446a38b52102c204847f087603921a6c4211aae147c1c2834d06a9174e08784371b3d139e27384eb1de1169607080db05d63a4a1a6c34f0816101c28f834c852716942e98e0b01160874149809f1b0901860308e4309ba0e84335806306ae11846e280e48d4307e40ba833103d10a1614280751ce23ab4025469984ce09c418446979d1e075474e469586a60d541f283628d27036c33380de8d2303dc3ac80110cce036a347c33b06820932344c4951d351a1e03580388d0b0e947304683884238ca082c10501110b7616e80888cff03dc02941898e120d5a049c3850b5225b404940a581ae029402241358b5e376c0c481348cfb0b9c1858e0687b3003413e43b987b20ee20c3c2cb04a20c340c342ed8c820bdc176467988360d5a338c56d1dfa15c2337c30b058108262d18423081107ee10481fa8cdb0dc41aa466986720cec6c2800d00dd199e187813280670fc401941998cd2199c66f8199162919a66438af9032e31c2333c19303222c9a332c5a908861032329c2e7061a0262328cd290e361dbc10783ff0b721842327c5991be5192e4f980eb027e19aa323c41501c918d61c1813f070918a62a0839b037d187620a861b88d20d520afc41f02bd17f6309817d0c92071c4ae45e9854e0a8c54f43c1878203922f2c6c90d3e033a2b3c56716420a8c578456785520a94575451d98aa316423a8c5c8a2f0cec1a0824e81730a3405c4511884208f21a1c4dd096e10541a180e5027e363a06bc0450892011c06b8dce8a13036c17582c889ef13842738dce894f0afc110449b94ce2ae454b8a7915760d2c551422f89362aa41178a38893708a41138a428933) (ReplayFast.packedGroup 6 0x1400489f88feb286c0008aca8fe7001450e47f19496000457047ef95221fb60008b128fd7297c0008ae88fd32c0c0008a808ecf11ec3c04765821e1d36153847b06d11ade046829982a20a640a945a5848205422b6c6dd0d920a9441841b98b3214dc3a6856d0372190a2bac5750bd5019e2cf806681f7142c07d4097812e0d4a133c30d0ecd00961cc802482df099c0b744c58b561ada172c33105c90fee14883fa82eb005c0ba4077898a01da06bc4910b49011606b804483bb12440ee46a387321a8a33cc3970cf111a62348dec8ae30e442b8475b85e21d92296c1f90eb509962d58264883b0e94296414586d605147094345868a12a207dc0fb08391f9e28080ff09021a4a3f2ca7b0fc7000457e47df800629d23eec2451b091f6e005800514791f660028a948faf001455647d58016004451d47d3891e04a406d47cf802233ba3e6c1d901311f2e2918bd08f830b143e08e6c8f93148c68247c7881e0c023e0c7590f8217123e2c3a5091e0d8a3e0c48f04591ebe2e2848f12b51eb62918cd08577075415d80988d13349409d443d86e217621afc523190900d621e8689006a0d7a3d5c545027d1e1e0008a768a37003428d4751800a288a386c77b1402000c56a46ff95ea001c5d14049809201e230cc86d15810fe620783f90f0d105e4a7870d00dd05260a4820e809303cc02443d1839a0f421f3c2a30dfd04fe1cd8e5b070a04fc1a9431b81de0f9a074c1e11d3903166ba831b0c3200fc3e087ad0ea2005c00781db0a86398c3e287af01d2105c06287ab070e10dc0028184818b2d3459e8b49169611d421b8e4d0e3203140c540e9801e03a23e2cc2718462f7460f87bb16851eb618d87ad0c0e001453147ad8c0e30723a8c7b3063518262d88d708637186401f87c10f8a35d43d6831b0c121d440028a468c13105c10585a90a22057c37b860886371eb43e38d750f8a1f0430c87c9007e0c6c3a8c00f0f5e10dc0028a6f070e286218dcbdf17d211d413685ab07ee148472b8be50636064c5f387510f711f263e287c9188a16a4288800b17291f263e28619088e105a3e3c7c5000a29823e2c7c10c3200fc5ee8d75184e1f142d4851114ba000c5c747c59846005c60f84371d06003c1d98b42888f09b42d584468f83004c30c47bb886e0e1a12cc25906f51eb600b86198c321eb460d47b982f61ede729829c8f5b001452f478f822e026224ec3ab06ad10262d484211aae348420482dd0886127230cc6190a4635d43c787ad0f5f001453247ad8c32148c01f8d750f1e12843d5c00514dd1e3e01f8c270942307a201c86d0d1610c42e784030a9918662918619082e308a30cc343030e307c0058b9682eb0dac0ba460980162e7c5ce8b9517261d7c5cd4447830e18246ef87770c3101162248044882f001453443458712384a01fc03f0f5e111c12b826d04e2310c20b81671aea315c1a28153031a069c3d643458f5e00fc2238271082e059c53382470689105e01f84470f5e299c0a78699082d111e01f87af02d600fc3d78151029e05846ba81db03c6315c61c844705a6310a331c1b309a512f629b8e00896b092c6a08431120903a62cc81db01d21ed403183d4863717ec2cf826d00260c6c272844f0cc5105e0008aee815b088c25a403f94ce0d1425e87af0cde310c61787ab17c6097c20b852306a60d5462484bf081e109c6ba80110782315c5a38d4f0eea10d4225863d187237a43c780ad099200fa3dac65706e91b46125843109690a1e37786d082eb167c2fd886d02ea14cc1438662882f30bc1b584168f571eac61746198a4218642fd85ff04a9158619c8d8c89ef16a4290818702d61d3c0a88e8b02be093a059c23b058101166e78e0904de011405984f6897b12f43da8c530ac216a43d7816b0a421d3c0c384a48f6b057c62947af8f5e30823d9c5a91ae11ec6330804b1d1112f662985b10a220d14533449d897a12722b0c7b10ac2312230cc5ed0c32150c31d47b18686314a3d7c00514cd1eb67208c388f57005420bc52318910d160018b988583182416083448817105c20546d387ca1b4a3d4c4df0be5142628480e086770ccc19d82c88f4f0b9c16447a38a4633ba3d0c52318f513ce2918bc688b311643d084f318791e8615282a318b5116666b8d030552311a0c2c523149606140078a16830b11d41d98dd306f6103c383876f06ae06146b88e57149a295c152829d08b229620c2c475030a167c52b8a59075619444fe82a5001229340648a48830b1e8c5258185149a1e8452883b30b52169c2cf8a5514b6296423a82a50f4b19446a947a38a4629443d0c5a90b4e295452d84a188ea0dac1a980790712103c1bc8d7f1ba1061628f801714a20ecc2d485a70b3e076c52a8a5b14b211d46e9862d06f6103c38087070e7a19441ab8295071212840c245818452160227bc4f71c791d260dd874c8e7f06ac28746a38a7615ca2b8c36706a5102e2d486a3090e102a0eec1dd1c190efe1de873e80630a9c10740258a76009407580310ae10bde1df874880630bdc018479f8a02140c219479d845607ba04bcf07027e025a323c4bf0c8d1e6e6e78e090912191a179c415073901de03b864505e6054a3cccbd9172e0a9c5e346f197aa2f643168bd6880b1bc46688405186d1bc63cc86f1055233da3cccc41054a31420e1c2ef0385))))) (q (q (q (ReplayFast.packedGroup 6 0x2262a181db09fe07c4044818a850b0014004832313f903460028285064a150c068432594aa294c0c28d7514b5034619181db09fe07c408b818b031a0a5469686d50d6603447124323905e16d44184285958229642da8aba81971524002800900c2032c09f89fe819715240028009002621b414280cb06450a162a4813f13f9032e2a4810f03b613fc0c5818d052a34b436e86d50d3e1acc3a580cb1c4a0ef41e480e302c60d8c046828502c10c8e2a4814b827e2842096c51f0a2102260098e0b08621de41ab82cb0d720cc46c28088820708a401840618026002c002870d1462150c0ed84ff03e2045c0c5818d052a01840af8a43045e34b436a86b3029603460b185b680c31fdc0058005145e043c029882d086e0ca46ba8a4480b30ecc70f405380c2005c5aa8d75191631ec53b805318e20a9402c801317e2000440c8af901ee07742598101190a320c21e835109a21b24716405980c235d400b8c8b18f6014c63882a514ee2d5460f825100262fc4087800110322be402c8c8502be10840818c89093a18fc643862d1afa226c235812d080d016608782a5135a11e421c83290f021cb41b4840f03961a6c34e869f093a1b643638771190e00c41928613032a0452029c061002e29dc0688053190a000440c81dd15f1014e030801718f635d45aa8a7700a6320c068801317e2322c23a800110322be41a8805901ee04043b88c8719120a7414a872501b103460308d75002e322c0298c8318f62d5460f82a708f6004c5f8810f01a219cc34f83af0ee20c8c309405380c2005c53b8d7500a516de37c816080a7014c40e430f81b60c3c410456b8602170c3a14061802e01840028aa089cf000458d44198a8204fa080c4311c161d0c3ee830080c3005c3a88101002e018441d8d750ba20e4e20481dd81ee057c36641498e4600ea080c017108a077400b80610202002c3eb85d1000a2a5451d82a5002629441a886c90dba05240bd435188ea1a7c6928d3508320de46e880c50712103c3a1830106a20a346c241dd9aea005c4254191854a0642080cd75002e212c08085d10a86270c0ed818b052a00145578ab108ea21b41908ab28203005c03087d680b314f402c81af0336134408082e280c3153c6ba801710860e4c2b5806103ba212a051c0a301ee036c273869283bb192c0a085b7189d05061cd849103ba1e440a08eec80c3005c6ba8843072615ac0304837887a13442b0c1c105c2158221ec3410d1e3632030c061109620dc2db84b3087a1dac69d836f068a37222dbcc370ebe31322b5c393002e192c41f88410fb10fae2b58d2c8727210c00b80d59aea014e2a4839b0e1e014c1c28e0d03120e4c1f582f280a715241cd870f109e0e1402980d50b6d213e2a4839b0e1e0e14426c05309ba3b12425c005156921261cc868a908f0aa406743f393820eac07b803907e6253a422c005155d210e00b85d090830d2c41b483f800a2ac2406c80d14f120f60058bbe9077002c41cc005147520de0028ab28f2b03743ca483580d20c1a418c009000a282a2e8c009000a2822122c2450ba120be0048005141920b60058005147d20ae0c9855a90530eac34548279d8e375c41948258012002c56c48238252125a410c2c905ce15822fec2a51b561b7436c8d250d8a1db41bd8379075e0cfc2fe8c8687070aac1c142d181c20b4406d481f800629ea322c0131491173e4c1854d0b9e191240ec00115f1206e5d4800314f120665d3800314ed0c7e18f8daa8d231a4454046cd88421b34695481780a20f1240ac6e301c91fee3fd8a488e8f1d1c5d048138b5208f420a845b1aaa1224408c795101f0e9424c445b8886116c2124393884219e41a68189090e1c3c1c9480d80022bea400c50b0a06125a3f1cf071ade12341554419854e0342051c49101ee106406d84e7014604c40ee445b86de116a224c4491aa91f161e2804f0b891b36180828d0d991e9623a87a48ecb1944383469180062eb230cc40f0f39168e2d185108947104425144b3873603dc45d894f08170fcc1a943e7886234ea1cec00d01490e4e78381050c3a0aaa049c5410272024c205839c85ef14ec17b839307050d161d484b28323064470b413787ce0d0c09b801517ea097c1a287bd192e0dcc53d800100060044709807915fa2eac5ac83a5097e1d9431e80c51a9e0df434843e78686200409bc3450a860f9c002834309da186400a822914aa04dc36a80090e66384c03c8a0d0756103c7508abe87cf00141a1801715150d161a183e714f61f8c1a183e714f6000c1a183e7002e319c1a2801517ea097c63a8bab00222d643ba8519192e0a543ac8e130f8a01e2405c005151520260008a8a87cf0f9c00b8015000a0d0c54584ed14aa1dd40088a26900f000458643e78686201a1a2c3730686031400b834518ce31d41a1801500222fd41f38b5889db35d4561434586860dcc0628017100e00141518343151635d456183450e0e1c2c694867709d9201e0028a988d6f092c35b4801802e319a3fec25f0ec919c63388dfd0add1d6e3ad82988f2700545f9436786ce1e4a3fdc00317091bb60028c6c87d70fac37647f98ff2000c0038a068ff328e40008ada8fbf1f7c51c800517491f7e00587de8ef72b5c0008a348e1b1c343bd8005001627ea3fbc7f71436002c50a47f7800a000c59947f58fea) (q (ReplayFast.packedGroup 6 0x2fcc6478ba9192202ac316822b0ffd042e04481870e19035e044805306b2150406b839b0272396c1c282f30311035e0098089022a150424886271c4238341e480d7072e1a4c099832f0215045604480530a820d6438684210cf20414210834d0312187424383828127383c044c043011235d40498c9714f6000c20c8bab022e31d41528013008629ec0018bab022e32345fa818500a60ecc0218114822f014c0218c8d0766076c2a1801303162fd41918295022b0314312849e8127004c0218d75022e02240a080530126000c0ca83b3038a2fec4bd8bed1d0611d415284f106f609640e587070e1634a433b8211041e05ec16d8114838b0ecc21b85b5070e39e4062869108d603dc1878758832b010c0298c9317e62ea463982a50ba603140c2c0f705aa0c920a0c0530086076c2a180130316024c14a800302820ecc436812d17f61e945fc412d8766004c21b8e830b6a04b434841418a86076c0c582950026324c5f98ba90ba604b619180c4822f10640444093950229e43dd8a488113014c02187e51aea0224406809300022c0c1c3843700262b7a049ca81070e10dc32240898e1a02241cc868b0259022602980430a82024c5818941127a2bfc0448af5054a21b4580862d00262b7c21b81170e321c7c362876d0dbe05ec0be829d0c1e36ac0c78195039e11bc6b0825b1b4d045e2a0840107fa11ac1184093808615040008a8114fa022453982a5032e0e3436086c70e7a21b453f862d0ca218842ad40898a82076c0f884ff038a07440ff85cd02c1016621b8df880870164002804314421fd43fb81dd0966004c08082d5145635d41918089143d010e002805900a6010c3ef8739096607740098aa3154a0ecc6ba8274808701640c280050016014c0af81410766024c0ee8013045e06943f38e0f0dee29145218a410c7e1d7c31688d3146e1c940ed8117110622fc0218e850f85024e0af800500121c3434186f701260a120a0c207028207743ed42078e1a189c41841858652081c02c8053030a004c16a8d7505b10ca61038053030a081c1b9805900a6004c6ba82d901ee0c8c192c101106d0c8e07b872503e2040406d856b096e125c26f84dd015d0b66002800b105a29143dd8a2e830b0014004882f1aea284c1c384370026061216ac3ab138220a407b843d1d6a00e2103c059040e192c41883f30fb5081e0028059040e35d416a88310fb62ae454b8abd002604043af8aba85ab0014005800900b215044368285096608bc5208a370e5e2912103c54303b607c427f818b0572076c1038543038a07442e6816c850b283c5098a050ebe2842140c3ab025909d65558a4f04c310dc74142319ada0e1420783c90cda0aaa103c117033b1be416a809882970dc434a413f840a0f12096c4c106ad047e1188280815b12342c1409383b63a740f881c503fe07440b085e71ae10226514875f1459016602980590fbe1ce40028a2114c602242d18431154a34ec0498aa2811301640028a6314421ce43ef8053155202b454980891546024c5528421093a2a9c0c98e0f155611ec068c2a90f7102261cd808901a2237c55240d18c962a9c09f85451556032e15484790f7102b65318a210fbe014c0688aa3076602b409686bd021e076c0c582950ce611ac23d8d570b5a2aaa056caa314422a94049c5b50d7902260c9864b154d01862a486ac80b3014c0308005011201643fa87f7143e024c51280ad145620a42d18a29144e0fd41f086c8815b0a8c1a58d2d14521b7424e83e10842289a049c2a30fea001400580090c9628a41a583f514561b1c049820702950226002800b001201840628a61146227fc325839b14d61eac537875f0d1629b202cc06100a60224065805902be0984002800b015a20a451e882d09f216d40098185148902b600280ad076609d4151819307ea362436483891a4a0d5c09d8431105902b600287db157210c40c980ad0b29016608f82a3000a002c004819d050a34b436e8d2505b20eac1ab8421147a01647078a4485b30014004870d10621b9402c8a12850b2844521842109390676002800b09360ecc2d4819d0a2229020cec34b07ea290c364865f1aad047e0028261033a0a8c1d58357081e03d408f8ac1156e2b0c696875700b1047e08f83b303da374c1148ac8823f2af408f8aba833b067424d8275957e16d40098a5684c3004c142419d8a960d2c1fa849b15821b241d9868881970224002800b00122a5c51b8a050196168c218898306ae2a641d285b5149a09d422040cb952e0ecc0658e0f0811032e54e8a97153204ec6ba87070bd22452044c0050016002404480cb033a024e2d1809313f506760658005001600240ce82610c9634ec2188a4084c31c344248a0e833b032c15183f50d8e164c0a5c14b073634ec2ec8381086210ac20b8261129d052e00280090e1a20bc509843108f214e2065c0050012032c15180050012192c2a0814a81971504065414b941e2b141cd8d2d02720e1436e894f08d61a7c16c40cb8696052a044c0050016002451b8a0501120f9c54e40898c962a6c3d585e9153e34b431686d907d61b1423c801d15320fd455f406180a6018400280cb0fea03445128089030e289a044c013142e28641ed871f0a86076c04486df0316067451540d18a9204fa065c0cb030e0182065c05301960314030801301a2) (ReplayFast.packedGroup 6 0x27ac049405382ee33d455081dd052a014c2024179839a01040aa828319ee38a46288019040e010455a8001165603dc156818d061205e409186c501b6036423581f0855b053c0b884d0850707341b580791c2600542078427085a0a0c142c36b07820d8421a863d07fa0e942cd87170e3214c468f86c502c6056446a825f15cd0a0e5558001078209d4590405386e601040008b1b04b6014a13ac36106ce18f2122c5a1048909861a1878c84b714341a24255904a1bfa118c0430d4108be103834684230744633420782e61692088c111008507460078042826700143ea40a580fa0f4400480050d921b046928d350e7a04cc05283891c260d5c3bf8aae82672ad41b58e1300f2284c25f8427074a02be1e0863d06c1029641583790c5a11d4560407d80fa010c5a780a516b20d0c14140a5808601f45a782831aea01f45ae816909422d5a03ec07d014a02bc40f8baa815f029403e87e5014a04cc03e81c5190901f6021807d015e1d1a0e7c00115e502be03e80430266318c0e8807d00860dcc0998c63015e29c400081cf15e502be03e80430266318c05781d182d23192057c133008601f463184a118d902ae15480ae80fb04cc03e8819026601f4055877900e60a4c63d8e6303a107c614a8ef483a3322c4d689b10b6631c40e682a50d961b246928d350126153c641409388ea13c41bc8dd11c9a0ed41d884ab08a2104a03ec07d1cc602aa03ec0ab0ef205a405580a503a2324c63981f1018a189426782a90d921b1c34f8d351a52033c763807d081e2ea4108809318f907c60b4880d03e2206a0e8c20703a108460ef8755047e0c2c166833905d600546c6420781560dac70541f1802a04020f4c2c31bb61ebc6ee40ab9aea02aa0e7c0151c2601e41c4840f039e1f0427a80c4839f384c1d48079084e0e94072840f0712010c29f83c10caa18046a7858f0b3a13d426d81e9018a0af43ac40ab8266073c53b8003174e207409981cf1912322c055847506e602941408c870c5a07c463885430c0e072c63d8c1f054e19446a88707081e07fe711837883e304cc02181dd052a0a9463d8047003107763db86ca839f02ac0e781d189421a420e7c0ab038a12843f441cb827235242b5840f085a354414a80538eb2014c2e241c59c2601e41d483a5084e06961e0819d8c7a353a0cdc3a7085a0d5a0b6c53d02d902ae09980ab032a05a463e8d49101a384c03c83a9074a18f46a78577079e0eec3694195990619d463d40ab826602ac0ca8c83192631cc3ba8792815704cc0ca8c830a8602ac0b6880c815700542a1820b05da203403c8e1307520e9431e8d4f079e0f041ae8465034a02aa0cac1690266106457c878702670294021832d02661de429181330086065463685b309760ecc72b84031742001c6e98af3081e173a0cac0430a4604cc2a78c648313158c0324139856217ba099cd75014a010c19681330272010c0c4852318be31b46358c65054a0ecc3d2413382660626021852308320616579816f800229c20a0c50307921f8a099c1390416010c0a08523026631b4632847507661ca41bd8dd317421c1c2078651052a0a9c5388c1b00022bcc2f7856a82db0eac0cd81af06ae00f42b984c305d6190a09cc043028205b42a0813882db0d240b68523026631b46328c6908ea0ecc316837b0e0e1dbc3088295008e09845f5416d9cae16ac1a44141814a010c19641398a46352463041338a4631aa096c391072e045e1b1866d01c902960af8e0f068604b4644804318c60fdc64580a5027205046388775054a045c36586f708921b1c0998c868283018405241398a820d0c6f18c7a814b04b41a18c8b1912010c63183f719061ecc63881cd0dee321c0528c7b0eea0a941cf81170d8e1124099c76f08d60a72052c343025a010c63185a9039a0fdc05281170ece307c2888ba7000e204c57c40258b320092096c523008604562d485110e8d043e2a382ba815f043c6be4043808602bc021826d022a111a057c017015d045608a8dde822f2fd41a18bf0822b0adc0af826d05ae05942d885210a2205b412a819d08ba17fc2bc852e8217103c11e40d782da026206ac1c70c3d02be2d5826d0a4205bc0b6874504421ddc3298099055a0c4430a85ed0a56149c249858c81131384099405389c2125a021c043011202bc06a805314ea1f7c000839315ed03567078052815f0074029c04301122d4c63f8053015e31f41d98d7519023a0c21b801317dd02be0448043015e31bc63f8b5300a60354640801317de29d43ef800115ee12cc60e86330ba50356021808914ea1eac0008af6815f02240218c7f14ea004c5f78b5300a6000457b80af18fa04b42da8e77183902be021808914ea000457b805306b20352044c08901ae02bc6ba87f507261fda057c0890086035c5ab805316b2004c59f8437015e2d446ba8b5d054a11d47268e831c8e1efc38c83af0c920cfc3278b5a815f014c021808916b2004c59f84370fee1fd406b8b5703b6150c0f8818b1aea2d741918e8305960ebc18880ae81af022406b87f50fee0e6c46f40d78a8202243fa87f71aea0e6c09c8e5b09660e144a783c91d89024e15180cf0b0a083a044c0130216022440981150086024c06b808900a6031422f81170766102434886bf0ff5045e53c800308122ea208ac5430d5a0222055ca791926))) (q (ReplayFast.packedGroup 6 0x237413b830b1dfd0b0e10384c905090aee046829703ba09760aa801883bb007c0cc808d02ee0054006852316e609745b7401f840e066404684c903ba0a5c2918c0d16f6342c67b825f1dfe0a1414a82cb0616017c628801f081a360a14bc207099203ce03c8427085a03ca0eec01505750666046818f899208ec0a981a1066a054425783fb01320ad410c8313043e147c0c5408d852e066404681dd05aa148c6828d0f19ba33c4604862d054a15b412f8d251b561a0436a86d9031e1cf4399876d134218441bb855508e20ee20eec2070a9608ec0a98d8d031a038c14c80f705aa148c66e8c4b0a0e1792046c297033219bc1618523011a2da46708cd119b62ffc316847504be077420287730c21077610681f0811b066414b866f0586148c04682d70a0e101416d8cef1a12077460342db85b638a45f081dd189d0b6e67a8c41053a34e43b842d7840e0b5c5568cef180e097c000820d16450b5e23a82d70ada0b666928d3506f234746e842d799ea2a840008b1b01ee363411180b90f8e0a82161c199052e19bc2918c0d16f6342c6718cf704be38a46288ab5033a083610380f71b1a088c12380b9041a1c4418086dd024e103c69a8326852f0b0c0cc800d052d0b562918d1085870664161866f0a460034046c15516e62da45bc8a2316de11d431682a51c5235440008b45081e0b4c56780f7055a1bd404642c383320aee006852316f506660cc8015002201e45b68b8116fe2d04207866f16e20a9412f81ef0f0a1a020eec25f063e0a720ccc01100f2109c216819900f210b421380110942289400083c115a2353c1b3844b06b90666516800115a60d9c0d2419580fa07740bc851b0a46152c03e800d032e0dcc6388bf1032a0a9412f874103321a020eec40302f20d7c0bc82bb0a4605e403e81dd001a065c23a8c8917e23bfc303829518f60a7412f877283bb100c0bc81dd032e0d7c15d84750a4631ec6388c89054a19442fe86c702ae0e7a0eec17903ba0aee2918c8283bb05e40cb826503ba03143128523190a31c464481ff855218b414e8d510ee2103c69281fe83bb01f40068523190a29dc64484750c5a000457c80f71b1a088c38e840f06aa361418041978a46322a0bcc01100f901b60ab8daa80bb2c8c0008aac809b05a46694041808201f4026817900ba01b40cb81dd057608943e442bb808201f42a584c9040e150c23981d5044a0a1401f8479054e1a5c0d080990cb2163c2c483e907aa25fc1a983570a52103c2e4815083bb013402e806d0a46336c54a862903b907c654a81dd80022c520cbc1970cde08943d141978cde1eb2036c05d0cde081c0268079015e109c216806d032e0772042c08505c507761038079084e00546c1842d081e02bc709854b19ca300412f83c11a9e10d431e8de907860e94111829880db081c0cb8cd280bb05e42a580530cde0104103804d06e6148c0ee81f104ba33746878aaf099218b42398641164a0e2c02e828500be141c3f0806d11f50a160ea854305071a5c0c581a10572026212ec5230cde152c0aa825d08e613241b982070a86075434b81a1013219642c4858f0b360ebc1ea8dd312fe27c212ec47506e6152c029820719c22a543168001162a097418481b70c820a0c02f840504a223da141c0f70032048c2e2829504eb0a743b68ef484bb054c156824700be1014128864111ed07c6026866f02f2152c29181dd040e01e4213842d032e01e421684270942005470983730082300c3fe83c11876353c31e844b074a125c3498085053107760ee8cd1154211cc27341dd840e01e4213842d0942065c66a4179809a05e40ee852303e1089610384c903aa150c0f98215025a0c641e4858e83e3342c6718ab503e60e6c0ce41dd840e01e40578427085a065c67441798a960134291817919c62ad4239819d80022caa0bcc079084e10b4709836b06e605e4239897f075a1a541f78d4f1202176c6b8417986d62a7c1e080011a9e05e458c4197899203ce2a181d507821a5c18c858e80a710c470585c70d16092c29580770bad013633786d100a603cc0ce81970a4601346828629155e05f60008b24809b0734152817d0d8e34a43ba820f1cd2088c12e8153031a01346848ab30c52046e0008b28809b07340be86c70ede1b0439e86c31a7e18b40ee860f0ab6155c23784791ac20f743c4878b0e261ac41db811b0099065e29181cd19de33d431686290a822c6c0cb88d50d821cf42ad8389037d0676079866f0da2014c0e6854b00f2384c00a80af081e109c2168389033a0a943ba817d130a1e5c6078c130d921b043638d350e7a1dbc0f78e6907fa156c30782250cd1067603c840f1c26073467c83c11a9e10d431e83fd074a1c641c78b1c81e7148c0e6805301e6342c3148b2b00022ad2079c66f00f2384c00a840f084e10b40578cfd050a345a057c079085a15c4079819c812711d415281dc80a7081c3378523039a1b440298093015e33c4687839f054a18b40ee86c10d8e11ac318873d1a521da41078b2504461d6407b86e101b502be0e6836b00f2384c00a8427085a0e2405782a50eea278c52a83af00020d84572817988961092057caa500020f0413a8b1e8127014c2918d1106d601e45618427085a00045968367015d014e33786d10a4607340398179094211d402982a50ada07746928d3513de) (q (ReplayFast.packedGroup 6 0x232c1608233046e08f40cc8ddf04d602640b881d90b3a1c9c0eb85e103c216320ccc2cd0c760c3419981990cf5078611e841b04360c0a0ccc415083607841a9897f0c8e1b4c0cc41e186de14a40f080e483070afc3058e8d094e18bc0c183130131082600f852303f32efc0fac003152907c62d881d384d6074a0f3c309106a02620f0c1e707a619742c641dd858208dc11985b1047a1c4422d826b0cb21bea0e9c2b70441072e592800717a507260038b228103001c011847501020ffa0e2c01f0e1106e60f387cc834b000c0008ad8833b14ec1cc81be83330fbc2c6408b8b2e108c12582090142022a0c1c1a1029e07e40c1419784820fec0a8419183aa0a0a026c04d19a10626235817d81ee17dc3ac4157848e3702011c475054a083c70b86dd0db23494362876d00460dec1cf861107ae07246d6414b8376052c765406d854a11d46e886510e3e1b1c36f806d073d052e29b81458b3237fa095c1270b89043e184814e809313241038049021d012e103830d045e14b4025814e803f35d400f40c7884e38d205ec49d075606ec2f18eca815f003407b87d3014e0d8c02e40a7874a1a1a052c3ab0e9102360ea858e80bb0c0405c874280a7237c0a986b91a55010625487570061007e0c380530082007c2648207009202640e98011001a150c77f869706320c2c2c7858907a61a5422780a6803f010402984c9040e012404c801f08e6150c6b8828503aa023432c83750b12163c2cd83d512fe138c1a985290a4a05442f8867d031501260d085b8803f010402981f3073615240648147003e01240a5405380ba010428d804100ba0294029816902ad02962a4839b0e1e0e14259884c80bb100c291805c80e304ac08b405d80ba01046b88053011a211202ec0411ae2014c046805d0a461f5a02ec523008235c4029808d00ba0554052807100310296303884b08ea097477f8295000a2a8455983211561023603c8427085a0f046a7844b0bb60514480405d80a6005402e82810ba1017602980410c0e017423a80150a8600145508ab3156218b41f582a7018a072c2e8405d802a212a020c0a50082152c046805c814f14942f840a5814a0104095819b022e14dc2cc83d30cae161a052c04102aa04ac0cd81170a6e395c2cc80a51052029c27483750d4a08c403285bf1df615ba053c5990a6e02f4063802f04620622052c5990a6e0a043da86a51df619c2031c12b0336045c28180a6808301040a3801f015d01060be8041014a018c2918629032905f605280630082148c0c88d15080618a433a8d13164e05f467941918806010403180a50cea148c0cb417d84520642052c17d014a018c0208523107e100c0cbc00515662a843af8ab4832b002458a40a5852602940bec04100c6148c3ec40a5814a018c02081578a461742052c52300c601040528845107e1f5c0c9800515662ad423a87b9052a0aa40ab80c4814b148c0318041107e148c02087d70082148c3a885230149055e3ac85c51b8a208a096c5df0b19018e03c842d084e004470981a500c60fbc6a789011dca177c118858c80bb148c02e412b8746126202ec05d097a07c202ec12b01e6148c02e412b8a760e6418d86350cd503ce70585c70a5612d202ec207033612f429b85990372198c1c4832f017a196432183af06ea15bc0e3818d1b2e0172057c0af011a148c079411b825a0d4c1ab836f06c503ce55880010c522c9a057c08d0d4e02bc337808d001a04ac08d85231562302c679825f041a000459340af8cde023435380af01e6148c5bb8c0b0eea33ca079c08d01e604ae2918d0c81e70234337812b01e6052e2918b2700022ac2095c66f011a046e2918d07189a38a467940f3840e0ab4184833301ee0ab412d8123031a171406d829508d6125c0bd85050d8a01bc77a812f19f502be2918d14811b05a400a815500f2384c213842d011a02bc3378079085a103c7098011040e11fc0e283ad12fe018c1f784971a9e240421a85df0b1a08b4352826701c212841fe8ce719f611b401f408d9c2601e42168427011a02be1d18363014f16641e086571be502360aa866f1c260e2403c840f002a004423f8c19170634646768d03158e13d412f8c5b0a32000414a8b2f0b8a0d9c3ac84e106b9014e0bc807d0082007c029807183c2066c063837507a6018c0a5812a808301f400f801100820c6c64c8c9518ee321c0068bf70536150475e83cd086e04b427d848d18490106038808d00fa004402087a10a4632146418c7117e211d412f85fc80e3007c0f28070811b003403e407180fa0044029c523190d010603e8011032d007e02081950a96014c00f82250a96014c00f808d0a96014c0088523023603cc103800d0a9602bc0ab801100a618b40be8bff04be0a6c3a085411d7a0f340fa83c7072204b40b88071091a138402d8251080a029c46c417d801a0044152817d04be36ac36c876d0e560a720beca5100021d04571415780222a843a084e68237148c0088ab50e820672079cab300021d0459440af8476363414c839b037e147c377821e811b152c029801f0a4602bc511862900022b3a00fc01f011a03cc0088523155e11cc0be40f3840e007c04684c90a4603cc5ba401f8332152c04684c90c82081c00f81dd052e0aec0e985230586017c283852302ae18b455984730235055e0aa88cf02ae) (ReplayFast.packedGroup 6 0x4c40694061802a1f7a015c02b003e148c099402b803e00542918818803708540d381f3072e0e442a482430632152404683c9077e0cf433640158036153c00a401b80c2005403680bb003601e440780f0803700ac00f801b0f95019e2fd859f01761de432c80670b9e12b42f68223081e030a00dc06d002a006c1b38138803701b400d802b0102005400f852317a61de400a801f02822f62040c01500da203c040406d813600ac00f806c8037006c00f802b002a167c0a483431ace07120a4c01b003e00ac279413980f202ec078c42b0b3e17ec32c863d0bd500ae03080f100560d9c00a8079067a10ac71b83c11af103c6015809b802a0dac709897f0dcd020609c80f0805700542cf80810056148c05d85fb0cb217b42f5825704e610d4603809b1aea342a04dc02b00360204677847319b636ac36b868d01362ab209cc4430f2902ee1218309021e054c0b886f2810302ec01584730a4600ac0528139002a057c0408ce302823372040c283028e15b469a800301022aba0a0c80f0b3e17ec03385cf0446103c19e8dd10bf2139209cc52300360a6205dc7790029018672c801580c205a400a8473046101860ac801f00c201b6291821e80c3005405d854908fa02ec0b485230292005405d80610a4601b400387bd01ce2cac26b8aec80db148c0364061803e148c0e5801500c202ea073c215034e07cc2a48191028205cc2ff89c7055502ee00a84730272148c00f80bb01ce072209cc13902b311cc00a4139827202ec00f80e70a4605260038b288273005406480150f7a052409c80bb003e039c291815900062ac20acc22b0822148c15080071655052600d801f0ff104e605d801f01ce148c00f81ca81771ecc00a404184460e240204095895e3a3409c824e8127147c23e406d8036001c58d4015802a05a42918015003e01b4314821e80db0054314802b8a46086a00ac015003e00ac0ff8bc08057148c00f8015005601b45df8bc31aea12845e2406d802a00ac00f8231014a006c291806d012601e4709836b0f3e0e2431c842506c2119c1dd83af0af617c412b83770e0e34a400189df1539024e2918cdf19c233746ba822b08220a84671406d99a233546ba84a119b100ae2918015003e0d0c0fc4023805606ec1d5814913810056011823100da024c6ba801b003e12f404a80bb17922cec5ed80150eea2e3205dc3670036007c0aa80791c2600541b5879f0c7210940ee841d08ce38e41dd817102e613f42bd85f104ae256c13b82d1065e00fc183818d11f2000c55140958a46006c00f80bb19dd024e291801b0686383c67781e116e501b60118231012a35d400d806d003e024c0e280791c2600541b5879f0c720e2421281dd083a119c71c83bb02c605c40b983af0af60ddc3818d251a3e389c2f8825712b6056416881cd166107165e584a1179d024e036801f012601e4709801506d61e7c31c8389084a077420e84671c720eec0b88173075e15ec1bb80031a4a15b471385f114de256c16840938036000c55284a1155501b6291801b003e01b45e381c517a62ce46ba80a517b2024c5ea406d9aea148c15a852303a60b34208806d0505025601185230462006c00f8343055a383c04a8b3903c3203c0f08794812b008c1188523055a0d0c00d880f0f2a02540f0c3430b52204c2218657080a17cc12b8518812b000c511402384620294291801b003e008c3e78095002202ee2918d071a122f446828d75045610440f78d0a812b148c00f834304ba2f42011c2310576025400882bb0a46009c00f814701762f5c5ea8bd31aea2f64152802308ea088c3c187b881770aec2918027028e02ec166822b004635d414140bb8a46078204ac00d0f220d0c291801b003e203c06e879501760b047078b8b1026110c5ec86f10c7e097c3cc8b9704a223c440280950e990b061a185230036007c16a822b059606340a98e8f049e0bc401e838905ae35d416042d786860104001881314c90b5629182cd80062aca165c3431c2e0a9470782c18a460a0a15dc52300220ad600d801f05350ab600d801f06860a6e14c8bc6846308c41a1801f01cd0a660018aa0852f069451b80030915006e6b4801a850b00e4391835283ab0754142401b8c0e006a142c60b0c4601d40d086ae840b182c0d4847d1d1a350c28f8183060e081404c82b50c5e0c4c1104267857e129c777831484c30afc06f42338a260dbc3b5422f9b72086210fc22f147508261a98dc906ad006e33a801a808b08cc0b981508037006c02241ff80062a5a022c0450412006c0ff421b8006001c50441ff83fe0116022801f0435039e130836b00f2384c3b584bf08ce039c1d641ff843e148c11881ff155a007c0018bd083ff12f400f826717b22f5c5ea8475033207fc5cb4267897a099c141c0031569099e23a800315662ac4208862d033235441548a6484bb000c55642318a46007c112c225000608be0008adc844b28240038a3a843f006c2918045003e078410dc36b00f21dac106ce39077615dc6a441e1803e2f4c0e9c003155d06662d584c5033208cc0e98710825b0a64178812c83bb371424b412d9d223a4c1ab40458b6235c402281dd03ca16c40cc82c1046607c404c823d083605c42ce814f0e4e075c6e5879b043604b20ccc2371e1501166b4860903ba05542d888cb0686011400c85b11cae)))) (q (q (ReplayFast.packedGroup 6 0x20c04080ef013d03e629d83a10cfd03be00f80ef00b1027e040809f065e0ce411c80f9055e273404e822e8143027407b83c5009e0b8c6c1833307bd027e041808103f203dc00f8059073606c2041c5ab013e020c04380f70ec6183410e82890131027e2d58083043a0d0404380f7013e3632041c37301ee08d411c80a1026a183404c8083024504d62d78217023d020e09a80830c3604d4041818901ee036c04e80f71259062623582df0312138426f85c5052a0dcc050810b026a020c040801f03f203dc496800d00fa07ec09781c9800a2a0a0c4c4b902ef0e9407240a1826a020c07b85b11c12028416e4135826a10841804135860210b41808373026a08e411a80f7084e029c07287d30252047c06d82b709ba02640348de503ee016a09ac37302160c04207823903f203dc09a83f302ee06240d8c03d024607020c4c0f7074a039409285c501b6084c16780a882ef07e403e801f010208fc020822303d2202c031800505422a420a5c2a1194d04d62138300824703dc01c82011cc1047e07b87590b8a138424b850b096e0c0404e892c821703dc09a82bf04c217142708497096e12e418087431cc20a3411c81a304ce026428f82e51c9103661ce8018810307e40e8406d80da0202069c0031505031e0008a828123001454340858ad609ec3a140778016318a031c0051519010604880630082204c6194063951e02145478d75199e33240208c3300ee31ac0318ca50c5201640998cb1000607e45dd40c38392360a020c04100b218a4048cb1100022a3a020c063194a0244666807718d6010466484771a72389c3648771196235a466782a91066184c308818d0c92154c0a784f51c8e103c21a83550a561c82020ce0f199e01045dd8003151d0106060801d00b201dc63580b311be014c0208cb0812301dc6358063194a35d4667802500b21bdc664813303ca32c2031c063151e00042398b10810b00045884077828e018e547800518d5016610f812300c6036466180a5198201dc65f880f010a081c063815719561c4408f840f130619b4072810b0122030c069805d193e148401f84c708da0162085c65b004e2ff4139844d0be6147c08584cc823f02946608077197e03646618085018e32ac6ba8473198a327c31682a5096235440ed803e810b036404280d9014a330403b8cc3197e2ed4208811f193e32ac3ce84c70215047e06c81770352081422a811e8187030c6b840d9829632ac0c487791cb232fc033840301b231920c4c077083e1274660414b9512031c0018bb4824707fc585410b82963194105817707ee0294290880f1aea33040698cc517fa042c111822b02a605445da818d036206dc0b9800d04420264037817d01ee196409181dd09ba36cc2c7410b998a0a94316820b02ee0fdc0f7820f08221b645da876d02ae18440c4810a829716cc29085a7198a0a043af8cc0823f327c2ae8eb2823b18b447b410b998a136414e40d39512086c061806380c632d2061c0c306b2042c21b8c650b3e169c06980091615034e6328cc304523314105828119821cbc3168c9f023a034c207803f06aa15ac08f830081870d64085859f0b4e3314661820b151208c4049814b193e330415282190e3211b43b680c2843310dc0488ebb1bf2103c02e803e821732d45da859f0b4e330c662822b06da1c5438f87330dbe128c1078cc1054a327c0648218818f0a4c042cd490aba131c0f282271981018e0858343197e01e41b58353097e0e24207801100c6031c2188cc10782330c6a7843507fa1c6439a8085031a15642ad85910c5a358c66240859512053c0b88085046300045854085810a054a113ccc30c5a181403b8cbf043e19bc5da8411044e00fc26c8456844f087c3378bb50332001c58542218c0a00fc26c80d0843f2a2410dc00518c908660058c6483ff000454441f981ee08ec0a8808702a60a4418482b70d760862061c03f03b60a7203bc0770b62030c143810b976a000c54440c398ca030c06cc00b1769030e37e80779aea331465585a900ee3194061872f1ae2327a03bc5a9195635d46628187176a01dc66185210aba042c3ce40778a9635d420f8e1100ee1532044c0df011203620f8c1cd008507860d5853d09a5073631b826d0b561d143d88220836701ec2af85f082c7364c0d98163029d072e0e58a1d0c5207820e5ca1d039607c45b08a1d039a001403e41cd96c600040e68acc83e319bc3f9807c839b07345b28d7508e62d9c0998b5e83c3000456640fb91be108407d83ec83b711ac0e9416582ca13da0ecc1e30cc1074e0ab817c839b0d0c00c8d21143a10840e5c0031669059631b826d02ca1ec46ef41c9851a0a440a841c580061dea0c5c1d109fe076c163818a8323074427f81db058e01d2046c0991d5e02320b3c01f1475058e0b381b3136505660e88c5e8293028c0058d75000a007c52241419966326c19b8c2a8273251470c8152826715b423a82d881e335d467140d3854e11e41f540c3844e08a45da85a3198502ee05d8005018600ac0b48d7515560d0c55284a11545030e01585ab0686005400f836b1a9205d403c876b08c610fc2ba40bb8056028e00a817881370f340ec858a81031244051402b8056148c00a807d003e20e400a800b00f901b613285a9092207c43b180f71b9e1d64332809901b610ec034805500ae) (q (ReplayFast.packedGroup 6 0x10c41804019805e00dc036815b003200d4180842900a900d602b85c5005e00d40ad4057803200e4017815b006601b404087a68033056c00c8051807200cc036875905ce05f200cc15b003201b401780391cc20f14019837d10020dfc3e2805105f61e9a01cc0570072123c0178685006e01b400683630f8a0404159856a80af00bc3428e61007212e424780e5006e01b41b18301010a02dc08040558d1e134201cc0f701b6010c3ac82b3005e00e401b802f1cc2010c0368431069e09341458082808700bc3428e61078a1d0c043815b097e0394094812500de0d046c14039860200d614680a0805f00cc036802f065e00d43ac82bd02f900d601b8033005e0cbc19981c1006a138426e84df0b8a0c3401c85690b1900e6017803509b6137c2818505006e03dc35d833100da00e402180871bc2253a021cd950b9617c201ac0350a16143425b84b9007303dc496800d129d00d601a8037006600bc19783330382015c15e85c5024e0fca01ac037006600bc197833301f20702017c03500da03dc017808905d200cc6ba82c8805f00d401c802f04f6016a017c037006a00cc021803703a2017401c8033006a00bc03680f7049a026432681230406049409880f700aa039417e809d0601015628683e500aa015e019801900da015a02ec03900b702740434057892e05f201cc033006e074401a802f00da03dc2e280db05d20b24242848f0072021c0ad80b501ca0264091820307ca015201cc5c505d200cc01a80370072010e1a083f3038100e601b806d0b8a0ba401982c901ee036c2478485049a02643268177024500d6006804305de00dc019806d01ee00d42e288210fa6029c08083630ad500d607b8039006a042a01cc12901ee00e405380e480ab14fc2c54039807200dc0e8806d00861bd417780f700aa06d427c828f0ad6118408585690a69015601b803300da03dc08080ee807304a400c803700da010c177803301ee05f424b804f00ae00e4721837f05c2080c04d4043806e00cc03680f70e86021c0ad8043085e00346c6827d06820ce40e082450592171403a812905ed010e0068037006601b407b80ef037a0eac3a1803300da03dc01c806b06c6013c3e982c90b8900de019806d01ee010c01b875901b6049c09080af104100de01b8043002a01b42358055091e13842e2829500b639846a0838902a6088c0078059008202f402e837880b7015427085c5052a123c281846b006e010c00a8033003201b407b818d037606dc1648331001e003402c892d1b1a103c111824b008201a40bd805b0d8d01a6650814b1945015602180f700aa142c25b800d12590176383805b9a521dbc02e405580aa3984021807b00d2016c01b8019092e03940ad8241028604ac184407b81ee00e402ac4b900a9016e02180f7014d00de02180f700b6123401b83950d0d00de02d8483006e0394123815a80b7010c019806d01ee036c0e98057065500de021848301ca3af4021815b092a0064120837d06fe00dc0348051009e026417d85c4806f03dc01b804304820c2409382e500b501761078160808703dc0ab804304b60154281848f0eb2036c15e81250186021c1208309013204fc087405581ee01541b180e5060202dc02e4055874a102c01c4043896601b40ab80330032047c164833302fa0774282829508d6005407b894f00de0e24021874300ba092c0098054808701b40ab80330032047c164833309a203dc0be81dd0a0a253c1c4806f052a11ac00a843100aa004c021405580b2010409783791942326c3b28ca68067006407b803300aa04d4216807b0b8a036c16284970a0a027c09a843100da006403d85c5058a03dc06d846b052a103c02a83f3003e00cc0e8807d00b201040a6838906f21c0438387050e661dbc0b082291dea16f4663862d19950586657829d1965053607b807b01b600cc09a842d0032171416284970a0a01544a7407b826a10c402a806d01ee01ec009809d024a021c1b18685074a06a40d186f51b2a00e475a828f05f101ee02a8033003203dc3e0811f0cce141403d809f9a9a13f46a1407b80aa00cc00c87c1023e199c27582b100f604d4218806d013e053412680a1010d053602a80f706820b8a04fc055003200cc3e0811f0302027a09ac3010e860a3409a846906a904d61808743051a171415882b90f1d0156019801901ee003402a814d01b604d4400842d12590536019801900aa047c158800d020203dc053806d0252013c1b18d4d0ad504d609a801900aa00cc08f80f701b6125c26e84df01d206042c741358066006402a811f02fe205a02ace6d058a01542e2410b809e00e203ac0190eb2171425b8822806b142c25f892c806712cc01a8549003203dc006867f02160df403a85c5006601440bf8036806700cc311407580aa373403a410b81b6015c6b740ef887a158204fc17f0b1d020e147853281030ccc268401988420062021c0430d5201b407b81b701020cc435d81e30d9e363200cc74306020a3407b8019078a398405083f101b61224240861d01c900663a18301051a0064007800d07b21bd46c2853280331d0c180828d01ee0064021814d06121aec172816080330d0c690801881030b24044406d84160204041806d01760162036c06d01ee027c15f8261021617142708ef300ea068c0d68055045a0c5c1318098813f) (ReplayFast.packedGroup 6 0x49405f82d1015100a60c3802100fa02343c8805d002a01ac00e8059006e021c4078e0f00f615b415282d31a4a13f4043806b004200540e58343050a04bc1c4847b005230b2046c02100fa00540464095854a0aa46154087830e01ac00a87b301a62eba010c021010e02ea010c021011b01ac0c38038804301ac0468015001a012401b8093102201ac046800d0092005401b84c5046e185c2d485110dc6008413581e6811b16a4035800d011a14443a3806b0065024e21d84151c11023602480ba811705ac290874f09490226747824e810f0034024c04900d705940e840698cc2114c744405d820e0bd4743405788f602aa024c01d00ae012402e8343150e0d0c0008b0880bb015c1a1804900ba318c03580a500d101ae02b834300920064035406980ae0d0c024806900d72ecc0018a8680d3015c0248343185a32e402e8c6300b201a43728cbc80bb012403580570686002c0048bb31612057c02e8019008232e41a58c2c8093015c013801500ae0d0c024809080d7015c3d98343193a03c400a8c71032a1ecc1a1801518e2336c2d4815f1cae338466f8581018a006441e40578f66015c0358523150501ae291806a80df061c5dc406b9c1e01ec0af804100ae16a40c386f7047a28d430c8a8c80af057c0358057002a1ecc0018187175d01ae0378057000600541058e0f00f60a942b682d31a4a01ac37b80870112204c01c4089803203ea043c187172101ae00a807b00821ecc0608e1f08f612a4128835b07120d4c1ab88df00721bdc294845b177223bc2a887b880af148c0028114809705ac169404987ee007c02b40278686001400581668043199422187a88037022c731801b0f66016c3d9801b08e6026200dc02700960104010854300fa306c77f80e9052a29c4024801b00b201ac04681ce80d711dc1f08d9b0ee20a7403d4021804e01040108087000211cc024801b00b22ba4587806b038a063c5834087835603d4043406b88ee0f846ba8771027a01ea010c473140602240248027003601640d5802101d2072c1d98a5f129604ec21a87070e36399420783550a5602c4035408988e6009c02487b30036016404481cb001a2a3404d87f1071610dc6c04089804e0104024801b00b20ecc23987b30fd600e4546809b0276063c6ba8707150a01ec3b7813c804f0224025816f004e0282044c04b0082006c02c809301122bcc0538b0f012a02be6ba807a812b104423a862d05421df411184c5160d02260208093082201cc025801b00b2029c044807d18d23bfc725829505fe01ea044c0890129029e06480f502da2bca049c04b1ae2024c57980a1858600e2049c09300322e82025c0050012002c02580a11405012e00280411aea01ec024801b028e031402c83e10dba040c3038a848093006c02c804b0092025e6ba84a100f5012602487b300b7202c108404988e61ecc04c84730072016c024807a80b7006c02c84a10097398c02580531611012e020805b00ba32e43d98cb7003601640d484af0aca088c03d82a108222ecc00c804a811b06a40d78c68808b14445d8401b803a006c0c88045161a0e6c0f940458002006c0c88a8a8037064428a801b008a02bc28d8097073600245834045842a069c046804503a902362a4847d00362c1c0008a848037029c10a81a1034e152423e819d037e006c02080e70fd61ae40598007000228d40cb811b07920232059ca03161e366c03d8003054e11e413a8ad6814f029c057c51b00f9029e004814703a218a404f40a1803228d204fc005140502763148b0c81371fac23b8099900e2a2a03dc07b0c521fba046c5430119024641d88188117150c0c540898126060a041c01500b101fe00781f080f7016403f807b177901fe0c3807f010a31b203fc083194e332c03f8a91186a00643f640878a6e05140a94085800a2a42041ca910fde11cc37640818f22205203fce290cde32ca03dc003152101d6208879c80df148c02c406d893a173a029c001150d012e6168053197201a465a8e710096188a029c0c9185a3274154806f1952389c7188d2500a6088c12586eb00621b643b680750c2218ac03686a3196901b603684a880a730b4029807588f21bdc65b4053993a30b41548153031a05ec363876f00de32a470b868104f2389c34f854b028e033c308807f0962014c65b406f816608ec65b815308f206342f2882701c6103c70d406d80d232e4302838900da1cfc64e406d871201a465c86050a1e237c1ab818d196e103c413406980da32ec0378295054e01a2037c06d1976022c65b8d390d9235040c6824b08f605ec64e84af16120e2c25484f51b021c1c34e83f880db11ec036829d0ee2349469a83790712237c6978cb680db0aa41538c9d031e32a2035c59903c101a60ef8ca880bb029402dc09118c5015e108834318c501560bc8c8480731dec0e2803880a30a5422a818d1c2d010e1548b908073001c5014037830e00d65d88003150900ce0058005146900be0018bb6803301b4019802f078a1a1401c8019006a021c02185c5067601bc01b83311bc100de01a802f078a03dc021868500da00cc01c85c5067601bc0068820806b006401c802f0d0a39841e2803300da014425c80e509c2171437487a7066600d46f0806e806b01b401c802f0032398402886850972039401984e10b8a00dc37482e7049a))) (q (q (ReplayFast.packedGroup 6 0x74010820b001a006c0078c9d001201045d9822b196e10442ea807b03da30b407a807700a2008c00e80df01fe03f4104808f0112054a007c009001e0044019807c801f00940a38d7500f6004c0074025803a002400d8baf176e05a401480588043007400d800d001200845d78bb7176600940b4877900b204cc03d40258012008451a800517410086016800d0042003c00e8cb70a9e016409980768043003c010814700250086001800b14e1004e00e816900b2004403e813300062a2a007c01b01a5003601085230012006c0078025003a148c0078021001200bc291800f002601640068009006600a43a3402d8ef201ea009c00f0042148c00d8009002600960018bae802715044368d9b0026009400780210a4600240018bb88027003c291800d00420024009801d00020272009c04100f6000403a862915ad00360108003003a003c291801b00122ebc5db8bb103ca35d433a8bb9177a016423a800d170e10dc7238e4d006600e43a387190332010c19f400d803a148c004800f0cea01645db8d75177a11d40f28bb90b5609bc0238295001a072c1d9837b04b21c1c324876f0bda0a742fd8040801f0074291801b03a20734016816b002600c40108009029e0544119800f1d1635d4045818d0a2e093c28f85c10df20cc43558eb10b2201a42be857f0be201940d986c1078e03b4129873d041214241c4855908b2000c7188bcc8063007401085230036002400181a500262f0c5c4800f0c5235d421b8b3717820e1c5e2402d83a205ac14f815d0b3a1be41248602804704b406f40218a46006c0108a830042148c0048039003a00842918009146a2a2c6ba807b0c52016423a8023001a072c1d98dd30e52103c03680408047007429180211516002451a8d7500f618a402c8475149610dc0058e471c9a1d1c38c8133014a2a145468199067e0aa452f402183a20734010401984d20062010c01d03a20084291801b00462a6402584ec8047003c0098523003600240118a1f149a0a5c6ba84370c522a7c1c38a96804707440b5815104463a240c680090042012c2ca8d75003a0744744818d001e29145378a2d000e284c31480230d32096c55e80670cc208241d980d4804300740048aa51aea003c0098aab1442293c21b87f90c520e1c551401983a219840f180d6801300240e8801902c6066c03881e30f69006600e800903a2006430182471d12007c00d8dcb0cc205ac00981c3040614bc2ee85f50bc2075c0f58333001e04440c680b90476088c00b802d00e6232c6ba858d0c821e9c1d783d509ba13ac280897f01c20d5c084840f004200c401b8ce919a62dac600803f0872339201bc0090026007c00d80451ba6301418e8c3e806300c401b87010e161ccc33b85bb02f6159c22c838b022600045644037803a0ddc1bd80370a3a16ec3a986c502f6159c1c58458806f00742ca8736806300fc2ca8b1d00022a8a016c01f003610c407986b680430074202850711c6225447b88b91186214c3e88803060a09fc016873a8013007c00c8021001200dc0c2866f0236081c75f840300f6006c01d8541004a02b432b83c9078e161c2c785290a4e071c35281fd0eba0d542f88153081e10d411183fd0e321c7c36286df028200c43f5403b803a007c00c8009006e061408d820700360c6c281800d1b060f2c2808541015a195c082858f0eb606e41238d8c806f00ec0048021003e00dc538866f150900de00f8059000200da01dc0210012007c02c80371aea01ec01d813302dd00ee00d80c6806f006400f801b160a2bcc3378b07005304cc05740098032007c004809e8043007400f8a8b100e006600e8057005201f40e8801f0032006c0398d750c5201ec20184d90502031402080210392018c0c980ca8043007400d8021198e01ac068402980ae00640148741018900a602b81d1003e00a43a080588053007400f805703a2016c1c4868b00820d5c207835306e601742808019003601cc6ba865707a601ec26c82810c7e00dc0c68eeb007a00ec2c6858f01c6013c292851f00be139421a825700d63b1c699871900921a6c423802880d7007400d802106ca084202dc01d00ae074400f805b06e6003402e8503003211dc27a8761033e103c21a8707125a1a7407180cd021a017e00e8d750cae0f4c02f84ee806f007402b81d1003e006c039840f0862010401b802101a2331a01bc01b104e00da02bc157040e1c4402b827103b1015e02e8501014a006400f86d1008204e46ba807b0cde015a02ec80f022e0d8c4c140578c52007400d825100b2017c26c804900ae30a465182a70239015e00e82a5026623dc3168cc68093007426c805f0036326c00d8251012a23dc3168cae808b011403980210d6a0742022c01d1532000458b402980fe00a4337801f006f07240ac402980422ebc5e08523177e009e2508148804300745e1801f1941007600e8523003a009c014401d80d600a43d9801d030e002c5d7401d803a01ac707807b02be01040148021006e01243af85a90089012603586f700dd00de0058028804300a400586fd00d601640af80411c1e01ec01480210396051c37b8bb9073a18b45c380090126015c56b80c5101e0202014c06b004200a41a180d88053008403e801500d6061c0438037009200a406e8e0f00f600e4169880f0f2a05cc0b884450912) (ReplayFast.packedGroup 4 0x335466c84a10099002e00e814703a200240068001003e384c03c83a900160834219400b828e00340ba80008013002c00480050069002e00e800b001e0034000800700320162011c00d0022000200cc4a11ad20212007c009176d000e0068001801e000c000801900262c6a00cc003002a000403f8b0880030054029807f00020092001c01500322a1c00a800300450066013816b1d1618dc00c810e804f004c004829a804b004c550402380122eca010c015003e0952009c013000a055400d800d004207d400281d1004235d4009800d00960a0a010c0170009004e0028017003a001c002815500360744006800917a62efc5e88d7502662f62003c169001a00243148224800b001c002802a801f00240484005803a001c00a800d001e04dc02a8169000a2ada007c00f000e00540bc816900121f6a007c027000f00740068009004201040078bb3196e08ac208801300b2008c2358025185a046403d8545000e1b6c5844025803a008c235801300b200340078cb7004201040048bb3003632740758cb900ea01ec39880071611008e00e801300b200340078cb7004201040048bb3082208ac00d8c9d0efa34dc3158295054a0a8c03d8c2d0a8a125426a4013803a00340078cb7004201040048bb3002611ac6e283e304121c641c48e2a8027)) (q (ReplayFast.packedGroup 3 0x40048003000a003c00080070106005404b400580060044002801d001e0054000800b161a003465680031c260e2403c880f000e020c265863d1a9e0ebc1bb8d250ada02ba006c01d001e00540008a8b0cde00ba005c01d0002003c00a8808800b002c00d8155000a002c00d801f001a0182007c02300f900362d58d7100170074007800b00263352005c01d001e002c63a801500fe3282000c00d002e0002007c00d000205a400c800b001e05640068001002e020a00cc00f003200340008013002e326c6b48ca6803300342508000801f003400080a30017051c0e88009004200740a381d11aea003400280010016) (ReplayFast.packedGroup 0 0x130176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25395 : (runProg 6 (evenMask 217) (s25395,get4 s25395 0) p25395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h68 h98 h116 h119 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u114 := (R u116 (R u113 (R u98 Z2551 98) 113) 116)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s25395 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4997,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u96 Z1241 96),(R Z6717 u68 68),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7335,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u116 Z3092 116)⟩,⟨⟨(R u2 Z479 2),Z5242,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1431 32),(R Z6805 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2328,Z7521,Z2328,Z2328⟩,Z3384⟩,⟨⟨Z714,Z5837,Z714,Z714⟩,⟨(R u32 Z1578 32),Z6956,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2472 112),Z7717,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3661⟩,⟨⟨Z1077,Z6246,Z1077,Z1077⟩,⟨(R (R Z1919 u69 69) u97 97),Z7157,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u119 Z2827 119),Z3879⟩⟩,⟨⟨⟨(R u2 Z157 2),Z5069,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z6737 u68 68),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u98 Z2171 98),Z7403,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3153⟩,⟨⟨(R u67 Z547 67),Z5280,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1482,(R Z6830 u68 68),Z1482,Z1482⟩,⟨Z2347,Z7571,Z2347,Z2347⟩,Z3451⟩,⟨⟨Z761,(R Z5980 u68 68),Z761,Z761⟩,⟨(R u32 Z1629 32),Z6991,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z3708⟩,⟨⟨Z1122,Z6322,Z1122,Z1122⟩,⟨Z1960,Z7202,Z1960,Z1960⟩,(R u113 Z2924 113),Z4757⟩⟩,⟨⟨⟨Z300,Z5122,Z300,Z300⟩,⟨Z1347,(R Z6759 u68 68),Z1347,Z1347⟩,⟨(R u123 Z2225 123),Z7435,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3206⟩,⟨⟨Z618,Z5534,Z618,Z618⟩,⟨Z1510,(R Z6866 u68 68),Z1510,Z1510⟩,⟨(R u112 Z2386 112),Z7607,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3517⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6047,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z7061,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u119 (R u113 Z2719 113) 119),Z3817⟩,⟨⟨Z1143,Z6408,Z1143,Z1143⟩,⟨(R u119 Z2009 119),Z7230,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2976,Z4827⟩⟩,⟨⟨⟨Z375,Z5167,Z375,Z375⟩,⟨(R Z1383 u59 59),(R Z6781 u68 68),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u112 Z2279 112),Z7490,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5712,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z6919,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2431 112),Z7657,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3566⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6166,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),Z7096,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2769,Z3861⟩,⟨⟨(R u119 Z1190 119),Z6530,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2048 48),Z7298,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u123 Z3032 123),Z4896⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5056,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u96 Z1247 96),(R Z6722 u68 68),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7363,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3109⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5256,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1445 96),(R Z6810 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2334,Z7536,Z2334,Z2334⟩,Z3397⟩,⟨⟨Z721,Z5883,Z721,Z721⟩,⟨(R u32 Z1582 32),Z6962,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2476 112),Z7773,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3668⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6266,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1924,Z7176,Z1924,Z1924⟩,(R u119 (R Z2835 u115 115) 119),Z3884⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5077,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1316,(R Z6743 u68 68),Z1316,Z1316⟩,⟨Z2178,Z7411,Z2178,Z2178⟩,Z3157⟩,⟨⟨(R Z561 u73 73),Z5298,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1486,(R Z6836 u68 68),Z1486,Z1486⟩,⟨(R u48 Z2352 48),Z7579,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3456⟩,⟨⟨Z765,(R Z5996 u68 68),Z765,Z765⟩,⟨(R u32 Z1638 32),Z7006,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u116 Z2673 116),Z3735⟩,⟨⟨Z1127,Z6346,Z1127,Z1127⟩,⟨(R u98 Z1968 98),Z7207,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u123 (R u113 Z2933 113) 123),Z4773⟩⟩,⟨⟨⟨Z320,Z5138,Z320,Z320⟩,⟨Z1351,(R Z6765 u68 68),Z1351,Z1351⟩,⟨(R u123 Z2231 123),Z7453,(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3211⟩,⟨⟨Z634,Z5540,Z634,Z634⟩,⟨Z1514,(R Z6882 u68 68),Z1514,Z1514⟩,⟨(R u48 Z2402 48),Z7615,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3524⟩,⟨⟨(R u2 Z900 2),Z6066,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u96 Z1656 96),Z7077,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2726 113),Z3829⟩,⟨⟨Z1149,Z6422,Z1149,Z1149⟩,⟨(R u119 Z2017 119),Z7240,(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2985,Z4844⟩⟩,⟨⟨⟨Z382,Z5184,Z382,Z382⟩,⟨Z1397,(R Z6786 u68 68),Z1397,Z1397⟩,⟨(R u112 Z2286 112),Z7496,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z678,Z5727,Z678,Z678⟩,⟨(R u96 Z1547 96),Z6933,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2435 112),Z7666,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3613⟩,⟨⟨Z1017,Z6180,Z1017,Z1017⟩,⟨(R u98 Z1846 98),Z7109,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2776,Z3866⟩,⟨⟨Z1195,Z6584,Z1195,Z1195⟩,⟨(R u112 Z2064 112),Z7306,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u123 Z3044 123),Z4908⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5060,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6728 u68 68),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2146,Z7372,Z2146,Z2146⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z512,Z5261,Z512,Z512⟩,⟨(R u96 Z1456 96),(R Z6817 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2339,Z7543,Z2339,Z2339⟩,Z3433⟩,⟨⟨Z736,Z5951,Z736,Z736⟩,⟨(R u96 Z1602 96),Z6968,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2480 112),Z7781,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3680⟩,⟨⟨Z1101,Z6294,Z1101,Z1101⟩,⟨(R u98 Z1951 98),Z7189,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2840,Z4736⟩⟩,⟨⟨⟨Z267,Z5100,Z267,Z267⟩,⟨Z1333,(R Z6749 u68 68),Z1333,Z1333⟩,⟨(R u98 Z2182 98),Z7416,(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z3166⟩,⟨⟨Z590,Z5306,Z590,Z590⟩,⟨Z1500,(R Z6851 u68 68),Z1500,Z1500⟩,⟨(R u48 Z2362 48),Z7585,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3465⟩,⟨⟨Z774,(R Z6018 u68 68),Z774,Z774⟩,⟨(R u96 Z1644 96),Z7038,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3759⟩,⟨⟨Z1133,Z6367,Z1133,Z1133⟩,⟨Z1981,Z7216,Z1981,Z1981⟩,(R u113 Z2939 113),Z4800⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5142,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1357,(R Z6770 u68 68),Z1357,Z1357⟩,⟨(R u48 Z2243 48),Z7460,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5603,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1518,Z6893,Z1518,Z1518⟩,⟨(R u48 Z2407 48),Z7634,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3533⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6090,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z7083,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,Z2750,Z3842⟩,⟨⟨Z1175,Z6440,Z1175,Z1175⟩,⟨Z2021,Z7257,Z2021,Z2021⟩,(R Z2994 u114 114),Z4854⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5203,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u123 Z1404 123),(R Z6793 u68 68),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2309,Z7503,Z2309,Z2309⟩,Z3318⟩,⟨⟨Z694,Z5741,Z694,Z694⟩,⟨(R u96 Z1557 96),Z6945,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2456 48),Z7698,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3617⟩,⟨⟨(R u116 Z1028 116),Z6190,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z7121,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,(R Z2783 u114 114),Z3871⟩,⟨⟨(R u32 Z1216 32),Z6592,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),Z7311,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u123 (R Z3050 u115 115) 123),Z4924⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z5065,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z6733 u68 68),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2166,Z7391,Z2166,Z2166⟩,Z3146⟩,⟨⟨Z531,Z5265,Z531,Z531⟩,⟨Z1476,(R Z6822 u68 68),Z1476,Z1476⟩,⟨Z2343,Z7560,Z2343,Z2343⟩,Z3439⟩,⟨⟨Z740,(R Z5966 u68 68),Z740,Z740⟩,⟨(R u96 Z1607 96),Z6981,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2484 112),Z7811,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3701⟩,⟨⟨Z1114,Z6306,Z1114,Z1114⟩,⟨(R u98 Z1956 98),Z7194,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u119 (R u116 Z2867 116) 119),Z4749⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5110,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1339,(R Z6753 u68 68),Z1339,Z1339⟩,⟨(R Z2212 u59 59),Z7426,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3182⟩,⟨⟨(R Z612 u68 68),Z5368,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1506,(R Z6858 u68 68),Z1506,Z1506⟩,⟨(R u112 Z2376 112),Z7600,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3510⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6038,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z7044,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2712 113),Z3763⟩,⟨⟨Z1139,Z6398,Z1139,Z1139⟩,⟨(R Z2002 u55 55),Z7222,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z2965,Z4808⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5146,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1362,(R Z6776 u68 68),Z1362,Z1362⟩,⟨(R u48 Z2261 48),Z7471,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u123 (R u119 Z3255 119) 123)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5661,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z6905,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2411 48),Z7642,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3557⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6118,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1765,Z7088,Z1765,Z1765⟩,(R (R Z2757 u50 50) u53 53),Z3854⟩,⟨⟨(R u119 Z1184 119),Z6482,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2038 48),Z7264,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u123 Z3026 123),Z4875⟩⟩,⟨⟨⟨Z472,Z5230,Z472,Z472⟩,⟨(R u32 Z1414 32),(R Z6798 u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2314,Z7511,Z2314,Z2314⟩,Z3333⟩,⟨⟨Z703,Z5746,Z703,Z703⟩,⟨(R u32 Z1573 32),Z6950,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2462 48),Z7705,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3644⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6234,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7142,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u119 Z2817 119),Z3875⟩,⟨⟨(R u96 Z1232 96),(R Z6713 u68 68),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,Z7317,Z2084,Z2084⟩,(R (R Z3077 u52 52) u59 59),Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5007,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u96 Z1242 96),(R Z6718 u68 68),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2115,Z7336,Z2115,Z2115⟩,(R u116 Z3093 116)⟩,⟨⟨Z501,Z5245,Z501,Z501⟩,⟨(R u32 Z1432 32),(R Z6806 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2330,Z7531,Z2330,Z2330⟩,Z3392⟩,⟨⟨Z715,Z5862,Z715,Z715⟩,⟨(R u32 Z1579 32),Z6958,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2473 112),Z7726,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3663⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6260,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),Z7166,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u119 Z2828 119),Z3880⟩⟩,⟨⟨⟨Z158,Z5070,Z158,Z158⟩,⟨Z1307,(R Z6739 u68 68),Z1307,Z1307⟩,⟨Z2172,Z7404,Z2172,Z2172⟩,Z3154⟩,⟨⟨(R u67 Z556 67),Z5287,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1483,(R Z6831 u68 68),Z1483,Z1483⟩,⟨(R u48 Z2349 48),Z7573,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3452⟩,⟨⟨Z762,(R Z5982 u68 68),Z762,Z762⟩,⟨(R u32 Z1632 32),Z7001,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u51 (R u49 Z2591 49) 51),Z3716⟩,⟨⟨Z1124,Z6324,Z1124,Z1124⟩,⟨(R u98 Z1962 98),Z7203,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u113 Z2927 113),Z4763⟩⟩,⟨⟨⟨Z308,Z5127,Z308,Z308⟩,⟨Z1348,(R Z6761 u68 68),Z1348,Z1348⟩,⟨(R u123 Z2227 123),Z7436,(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3207⟩,⟨⟨Z621,Z5537,Z621,Z621⟩,⟨Z1511,(R Z6868 u68 68),Z1511,Z1511⟩,⟨(R u112 Z2387 112),Z7609,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3519⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6050,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z7068,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u119 (R u113 Z2720 113) 119),Z3823⟩,⟨⟨Z1145,Z6416,Z1145,Z1145⟩,⟨Z2010,Z7231,Z2010,Z2010⟩,Z2978,Z4836⟩⟩,⟨⟨⟨Z377,Z5173,Z377,Z377⟩,⟨Z1389,(R Z6782 u68 68),Z1389,Z1389⟩,⟨(R u112 Z2280 112),Z7492,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z671,Z5720,Z671,Z671⟩,⟨(R u32 Z1534 32),Z6923,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2432 112),Z7659,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3572⟩,⟨⟨Z989,Z6170,Z989,Z989⟩,⟨Z1818,Z7099,Z1818,Z1818⟩,Z2770,Z3862⟩,⟨⟨(R u119 Z1192 119),Z6572,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2050 48),Z7299,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u123 Z3035 123),Z4897⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5057,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1254,(R Z6723 u68 68),Z1254,Z1254⟩,⟨(R (R Z2134 u73 73) u97 97),Z7365,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3115⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5258,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1450 96),(R Z6811 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2335,Z7538,Z2335,Z2335⟩,Z3399⟩,⟨⟨Z723,Z5895,Z723,Z723⟩,⟨(R u96 Z1599 96),Z6963,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2477 112),Z7775,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3670⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6274,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1934,Z7179,Z1934,Z1934⟩,(R u119 (R Z2836 u115 115) 119),Z3885⟩⟩,⟨⟨⟨Z261,Z5083,Z261,Z261⟩,⟨Z1317,(R Z6745 u68 68),Z1317,Z1317⟩,⟨(R u98 Z2179 98),Z7412,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3158⟩,⟨⟨Z567,Z5303,Z567,Z567⟩,⟨Z1488,(R Z6838 u68 68),Z1488,Z1488⟩,⟨(R u48 Z2359 48),Z7580,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3458⟩,⟨⟨Z771,(R Z5998 u68 68),Z771,Z771⟩,⟨(R u32 Z1640 32),Z7008,(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u116 Z2674 116),Z3741⟩,⟨⟨Z1128,Z6352,Z1128,Z1128⟩,⟨(R u98 Z1969 98),Z7208,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u123 (R u113 Z2934 113) 123),Z4778⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5139,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1353,(R Z6766 u68 68),Z1353,Z1353⟩,⟨(R u123 Z2232 123),Z7454,(R u123 Z2232 123),(R u123 Z2232 123)⟩,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5541,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1515,Z6887,Z1515,Z1515⟩,⟨(R u48 Z2403 48),Z7617,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3525⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6068,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z7079,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2734,Z3830⟩,⟨⟨Z1151,Z6424,Z1151,Z1151⟩,⟨Z2018,Z7241,Z2018,Z2018⟩,Z2988,Z4850⟩⟩,⟨⟨⟨Z383,Z5185,Z383,Z383⟩,⟨(R u123 Z1399 123),(R Z6788 u68 68),(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2295,Z7498,Z2295,Z2295⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z679,Z5733,Z679,Z679⟩,⟨(R u96 Z1548 96),Z6935,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2436 112),Z7668,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3614⟩,⟨⟨(R u116 Z1019 116),Z6182,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z7110,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,Z2780,Z3868⟩,⟨⟨Z1201,Z6589,Z1201,Z1201⟩,⟨(R u112 Z2065 112),Z7307,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u123 (R Z3046 u115 115) 123),Z4910⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5062,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1281,(R Z6730 u68 68),Z1281,Z1281⟩,⟨(R Z2162 u34 34),Z7374,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z518,Z5262,Z518,Z518⟩,⟨(R u96 Z1458 96),(R Z6818 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2340,Z7545,Z2340,Z2340⟩,Z3434⟩,⟨⟨Z737,(R Z5954 u68 68),Z737,Z737⟩,⟨(R u96 Z1603 96),Z6970,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2481 112),Z7788,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3684⟩,⟨⟨Z1102,Z6298,Z1102,Z1102⟩,⟨Z1953,Z7190,Z1953,Z1953⟩,(R Z2864 u55 55),Z4740⟩⟩,⟨⟨⟨Z289,Z5101,Z289,Z289⟩,⟨Z1335,(R Z6750 u68 68),Z1335,Z1335⟩,⟨Z2185,Z7420,Z2185,Z2185⟩,Z3167⟩,⟨⟨Z591,Z5308,Z591,Z591⟩,⟨Z1502,(R Z6853 u68 68),Z1502,Z1502⟩,⟨(R u48 Z2363 48),Z7587,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3488⟩,⟨⟨Z775,(R Z6026 u68 68),Z775,Z775⟩,⟨(R u96 Z1645 96),Z7039,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3760⟩,⟨⟨Z1134,Z6368,Z1134,Z1134⟩,⟨Z1990,Z7218,Z1990,Z1990⟩,Z2946,Z4802⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5143,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1358,(R Z6771 u68 68),Z1358,Z1358⟩,⟨(R u48 Z2249 48),Z7461,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u123 (R u119 Z3248 119) 123)⟩,⟨⟨Z647,Z5630,Z647,Z647⟩,⟨(R u32 Z1520 32),Z6900,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2408 48),Z7635,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3534⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6098,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7084,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,Z2754,Z3845⟩,⟨⟨Z1177,Z6448,Z1177,Z1177⟩,⟨(R u119 Z2023 119),Z7258,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z2996 u114 114),Z4855⟩⟩,⟨⟨⟨Z459,Z5211,Z459,Z459⟩,⟨(R u123 Z1405 123),(R Z6794 u68 68),(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2311,Z7504,Z2311,Z2311⟩,Z3324⟩,⟨⟨Z695,Z5743,Z695,Z695⟩,⟨(R u96 Z1558 96),Z6946,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2457 48),Z7700,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3618⟩,⟨⟨(R u116 Z1030 116),Z6198,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1871,Z7137,Z1871,Z1871⟩,(R Z2785 u114 114),Z3872⟩,⟨⟨(R u32 Z1218 32),Z6600,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),Z7312,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u123 (R Z3051 u115 115) 123),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z5066,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R Z1302 u81 81),(R Z6734 u68 68),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u98 Z2167 98),Z7398,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3150⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5266,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1479,(R Z6824 u68 68),Z1479,Z1479⟩,⟨Z2344,Z7567,Z2344,Z2344⟩,Z3445⟩,⟨⟨Z747,(R Z5970 u68 68),Z747,Z747⟩,⟨(R u96 Z1608 96),Z6983,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2485 112),Z7826,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3703⟩,⟨⟨Z1115,Z6314,Z1115,Z1115⟩,⟨(R u98 Z1957 98),Z7197,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u119 (R u116 Z2872 116) 119),Z4751⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5116,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1341,(R Z6755 u68 68),Z1341,Z1341⟩,⟨(R u123 Z2218 123),Z7427,(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3184⟩,⟨⟨(R Z613 u68 68),Z5417,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1507,(R Z6860 u68 68),Z1507,Z1507⟩,⟨(R u112 Z2377 112),Z7602,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3512⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6042,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z7045,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2713 113),Z3764⟩,⟨⟨Z1140,Z6402,Z1140,Z1140⟩,⟨Z2004,Z7224,Z2004,Z2004⟩,(R (R Z2970 u50 50) u57 57),Z4811⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5147,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1363,(R Z6778 u68 68),Z1363,Z1363⟩,⟨(R u112 Z2269 112),Z7482,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u123 Z3256 123)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5682,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),Z6906,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2428 112),Z7652,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3559⟩,⟨⟨Z967,Z6120,Z967,Z967⟩,⟨(R u51 Z1782 51),Z7090,(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R (R Z2759 u50 50) u53 53),Z3858⟩,⟨⟨(R u119 Z1187 119),Z6490,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2039 48),Z7271,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u123 Z3028 123),Z4878⟩⟩,⟨⟨⟨Z475,Z5233,Z475,Z475⟩,⟨(R u32 Z1419 32),(R Z6799 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2315,Z7513,Z2315,Z2315⟩,Z3335⟩,⟨⟨Z704,Z5809,Z704,Z704⟩,⟨(R u32 Z1574 32),Z6951,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2466 48),Z7707,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3647⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6237,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7144,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u119 Z2821 119),Z3876⟩,⟨⟨(R u96 Z1235 96),(R Z6714 u68 68),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7319,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u123 (R u116 Z3080 116) 123),Z4968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5010,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u96 Z1244 96),(R Z6719 u68 68),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2130 u97 97),Z7342,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3105⟩,⟨⟨Z504,Z5247,Z504,Z504⟩,⟨(R u96 Z1440 96),(R Z6807 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2331,Z7532,Z2331,Z2331⟩,Z3394⟩,⟨⟨Z719,Z5872,Z719,Z719⟩,⟨(R u32 Z1580 32),Z6959,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2474 112),Z7769,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3665⟩,⟨⟨(R Z1090 u81 81),Z6261,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7174,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u119 Z2833 119),Z3881⟩⟩,⟨⟨⟨Z159,Z5071,Z159,Z159⟩,⟨Z1314,(R Z6740 u68 68),Z1314,Z1314⟩,⟨(R u98 Z2176 98),Z7406,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3155⟩,⟨⟨Z557,Z5290,Z557,Z557⟩,⟨Z1484,(R Z6832 u68 68),Z1484,Z1484⟩,⟨(R u48 Z2350 48),Z7575,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3454⟩,⟨⟨Z763,(R Z5986 u68 68),Z763,Z763⟩,⟨(R u32 Z1633 32),Z7002,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u116 Z2671 116),Z3719⟩,⟨⟨Z1125,Z6330,Z1125,Z1125⟩,⟨(R u98 Z1963 98),Z7204,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u113 Z2928 113),Z4766⟩⟩,⟨⟨⟨Z309,Z5132,Z309,Z309⟩,⟨Z1349,(R Z6763 u68 68),Z1349,Z1349⟩,⟨Z2228,Z7437,Z2228,Z2228⟩,Z3208⟩,⟨⟨Z622,Z5538,Z622,Z622⟩,⟨Z1512,(R Z6875 u68 68),Z1512,Z1512⟩,⟨(R u112 Z2388 112),Z7611,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3521⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6052,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z7073,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2724 113),Z3826⟩,⟨⟨Z1147,Z6418,Z1147,Z1147⟩,⟨Z2014,Z7237,Z2014,Z2014⟩,Z2979,Z4838⟩⟩,⟨⟨⟨Z378,Z5178,Z378,Z378⟩,⟨(R u123 Z1390 123),(R Z6784 u68 68),(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u112 Z2281 112),Z7493,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z676,Z5724,Z676,Z676⟩,⟨(R u32 Z1535 32),Z6925,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2433 112),Z7660,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3589⟩,⟨⟨(R Z1015 u52 52),Z6174,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1844 u34 34) u52 52),Z7100,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,Z2774,Z3863⟩,⟨⟨(R u119 Z1193 119),Z6574,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2058 112),Z7302,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u123 Z3037 123),Z4903⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5058,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6724 u68 68),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7369,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3121⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5259,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1451 96),(R Z6813 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2336,Z7539,Z2336,Z2336⟩,Z3424⟩,⟨⟨Z724,Z5918,Z724,Z724⟩,⟨(R u96 Z1600 96),Z6964,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2478 112),Z7777,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3675⟩,⟨⟨Z1095,Z6282,Z1095,Z1095⟩,⟨Z1948,Z7180,Z1948,Z1948⟩,(R u119 (R Z2838 u115 115) 119),Z3886⟩⟩,⟨⟨⟨Z262,Z5091,Z262,Z262⟩,⟨Z1324,(R Z6747 u68 68),Z1324,Z1324⟩,⟨(R u98 Z2180 98),Z7414,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3163⟩,⟨⟨Z586,Z5304,Z586,Z586⟩,⟨Z1489,(R Z6848 u68 68),Z1489,Z1489⟩,⟨(R u48 Z2360 48),Z7581,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3460⟩,⟨⟨Z772,(R Z6000 u68 68),Z772,Z772⟩,⟨(R u32 Z1642 32),Z7021,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3756⟩,⟨⟨Z1129,Z6365,Z1129,Z1129⟩,⟨Z1974,Z7214,Z1974,Z1974⟩,(R u113 Z2936 113),Z4779⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5140,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1355,(R Z6767 u68 68),Z1355,Z1355⟩,⟨(R u123 Z2234 123),Z7456,(R u123 Z2234 123),(R u123 Z2234 123)⟩,(R Z3234 u59 59)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5561,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1516,Z6888,Z1516,Z1516⟩,⟨(R u48 Z2404 48),Z7624,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3528⟩,⟨⟨Z920,Z6074,Z920,Z920⟩,⟨(R u96 Z1658 96),Z7081,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2748,Z3831⟩,⟨⟨Z1160,Z6432,Z1160,Z1160⟩,⟨(R u119 Z2019 119),Z7243,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2991,Z4852⟩⟩,⟨⟨⟨(R Z401 u68 68),Z5186,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u123 Z1401 123),(R Z6790 u68 68),(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2305,Z7500,Z2305,Z2305⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z680,Z5738,Z680,Z680⟩,⟨(R u96 Z1549 96),Z6937,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2437 112),Z7681,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3615⟩,⟨⟨(R u116 Z1022 116),Z6184,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1850 116),Z7111,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R Z2781 u114 114),Z3869⟩,⟨⟨(R u32 Z1209 32),Z6590,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),Z7308,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u123 (R Z3047 u115 115) 123),Z4915⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5063,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1284,(R Z6731 u68 68),Z1284,Z1284⟩,⟨(R u98 Z2164 98),Z7376,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3132⟩,⟨⟨Z519,Z5263,Z519,Z519⟩,⟨Z1466,(R Z6820 u68 68),Z1466,Z1466⟩,⟨Z2341,Z7547,Z2341,Z2341⟩,Z3436⟩,⟨⟨Z738,(R Z5960 u68 68),Z738,Z738⟩,⟨(R u96 Z1604 96),Z6973,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2482 112),Z7790,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3697⟩,⟨⟨Z1104,Z6300,Z1104,Z1104⟩,⟨Z1954,Z7191,Z1954,Z1954⟩,(R (R Z2865 u52 52) u55 55),Z4745⟩⟩,⟨⟨⟨Z293,Z5103,Z293,Z293⟩,⟨Z1336,(R Z6751 u68 68),Z1336,Z1336⟩,⟨Z2189,Z7422,Z2189,Z2189⟩,Z3176⟩,⟨⟨Z594,Z5310,Z594,Z594⟩,⟨Z1503,(R Z6855 u68 68),Z1503,Z1503⟩,⟨(R u48 Z2364 48),Z7597,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3489⟩,⟨⟨Z777,Z6030,Z777,Z777⟩,⟨(R u96 Z1646 96),Z7040,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u116 (R Z2679 u115 115) 116),Z3761⟩,⟨⟨Z1137,Z6372,Z1137,Z1137⟩,⟨Z1992,Z7219,Z1992,Z1992⟩,Z2958,Z4804⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5144,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1359,(R Z6772 u68 68),Z1359,Z1359⟩,⟨(R u48 Z2255 48),Z7465,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u119 Z3251 119)⟩,⟨⟨Z654,Z5645,Z654,Z654⟩,⟨(R u32 Z1521 32),Z6903,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2409 48),Z7636,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3553⟩,⟨⟨Z936,Z6106,Z936,Z936⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z7086,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R (R Z2755 u50 50) u53 53),Z3848⟩,⟨⟨(R u119 Z1178 119),Z6460,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2025,Z7260,Z2025,Z2025⟩,(R Z2997 u114 114),Z4857⟩⟩,⟨⟨⟨(R u2 Z470 2),Z5217,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u123 Z1406 123),(R Z6795 u68 68),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2312,Z7505,Z2312,Z2312⟩,Z3326⟩,⟨⟨Z697,Z5744,Z697,Z697⟩,⟨(R u96 Z1559 96),Z6947,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2458 48),Z7702,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3619⟩,⟨⟨(R Z1036 u68 68),Z6200,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1873,Z7138,Z1873,Z1873⟩,(R u119 Z2815 119),Z3873⟩,⟨⟨(R u32 Z1221 32),Z6678,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z7313,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3052,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z5067,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R (R Z1304 u73 73) u81 81),(R Z6735 u68 68),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2169,Z7400,Z2169,Z2169⟩,Z3151⟩,⟨⟨(R u67 Z543 67),Z5267,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1480,(R Z6826 u68 68),Z1480,Z1480⟩,⟨Z2345,Z7569,Z2345,Z2345⟩,Z3446⟩,⟨⟨Z748,(R Z5974 u68 68),Z748,Z748⟩,⟨(R u32 Z1627 32),Z6984,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2487 112),Z3704⟩,⟨⟨Z1119,Z6316,Z1119,Z1119⟩,⟨Z1958,Z7199,Z1958,Z1958⟩,(R u119 (R u116 Z2873 116) 119),Z4753⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5117,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1342,(R Z6756 u68 68),Z1342,Z1342⟩,⟨Z2219,Z7429,Z2219,Z2219⟩,Z3189⟩,⟨⟨(R Z616 u68 68),Z5459,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1508,(R Z6862 u68 68),Z1508,Z1508⟩,⟨(R u112 Z2378 112),Z7604,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3514⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6045,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z7053,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2714 113),Z3810⟩,⟨⟨Z1141,Z6404,Z1141,Z1141⟩,⟨(R u119 Z2006 119),Z7226,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R (R Z2971 u50 50) u57 57),Z4812⟩⟩,⟨⟨⟨Z354,Z5152,Z354,Z354⟩,⟨Z1371,(R Z6779 u68 68),Z1371,Z1371⟩,⟨(R u112 Z2273 112),Z7487,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u119 Z3257 119)⟩,⟨⟨(R Z668 u69 69),Z5700,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1531 32),Z6908,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2429 112),Z7653,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3560⟩,⟨⟨(R u67 Z968 67),Z6136,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R Z1787 u3 3) u33 33),Z7094,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2764,Z3859⟩,⟨⟨Z1188,Z6498,Z1188,Z1188⟩,⟨(R u48 Z2044 48),Z7293,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u123 Z3029 123),Z4884⟩⟩,⟨⟨⟨(R u2 Z477 2),Z5236,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u32 Z1425 32),(R Z6801 u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2319,Z7514,Z2319,Z2319⟩,Z3337⟩,⟨⟨Z705,Z5810,Z705,Z705⟩,⟨(R u32 Z1575 32),Z6952,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2468 48),Z7711,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3654⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6238,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1899,Z7153,Z1899,Z1899⟩,(R u119 Z2822 119),Z3877⟩,⟨⟨(R u96 Z1236 96),(R Z6715 u68 68),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7324,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u123 (R u116 Z3086 116) 123),Z4986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5030,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u96 Z1245 96),(R Z6720 u68 68),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7362,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3108⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5253,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1444 96),(R Z6809 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2332,Z7534,Z2332,Z2332⟩,Z3395⟩,⟨⟨Z720,Z5879,Z720,Z720⟩,⟨(R u32 Z1581 32),Z6960,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2475 112),Z7771,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3666⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6262,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7175,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u119 (R Z2834 u115 115) 119),Z3883⟩⟩,⟨⟨⟨Z247,Z5072,Z247,Z247⟩,⟨Z1315,(R Z6741 u68 68),Z1315,Z1315⟩,⟨(R u98 Z2177 98),Z7410,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3156⟩,⟨⟨(R u67 Z558 67),Z5293,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1485,(R Z6834 u68 68),Z1485,Z1485⟩,⟨(R u48 Z2351 48),Z7577,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3455⟩,⟨⟨Z764,(R Z5994 u68 68),Z764,Z764⟩,⟨(R u32 Z1636 32),Z7004,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u116 Z2672 116),Z3724⟩,⟨⟨Z1126,Z6338,Z1126,Z1126⟩,⟨(R u98 Z1967 98),Z7206,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u123 (R u113 Z2930 113) 123),Z4767⟩⟩,⟨⟨⟨Z310,Z5133,Z310,Z310⟩,⟨Z1350,(R Z6764 u68 68),Z1350,Z1350⟩,⟨(R u123 Z2229 123),Z7439,(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3210⟩,⟨⟨Z628,Z5539,Z628,Z628⟩,⟨Z1513,(R Z6877 u68 68),Z1513,Z1513⟩,⟨(R u112 Z2389 112),Z7613,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3522⟩,⟨⟨Z883,Z6058,Z883,Z883⟩,⟨(R u96 Z1655 96),Z7074,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2725 113),Z3827⟩,⟨⟨Z1148,Z6420,Z1148,Z1148⟩,⟨(R u119 Z2015 119),Z7239,(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z2984,Z4843⟩⟩,⟨⟨⟨Z379,Z5183,Z379,Z379⟩,⟨(R u123 Z1395 123),(R Z6785 u68 68),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u112 Z2285 112),Z7494,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z677,Z5726,Z677,Z677⟩,⟨(R u96 Z1546 96),Z6931,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2434 112),Z7662,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3596⟩,⟨⟨Z1016,Z6178,Z1016,Z1016⟩,⟨(R u98 Z1845 98),Z7106,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2775,Z3864⟩,⟨⟨(R u119 Z1194 119),Z6576,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2061 112),Z7304,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u123 Z3038 123),Z4904⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5059,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6726 u68 68),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z7370,Z2136,Z2136⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨(R Z511 u66 66),Z5260,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1452 96),(R Z6815 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2337,Z7541,Z2337,Z2337⟩,Z3432⟩,⟨⟨Z735,Z5943,Z735,Z735⟩,⟨(R u96 Z1601 96),Z6966,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2479 112),Z7779,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3677⟩,⟨⟨Z1099,Z6290,Z1099,Z1099⟩,⟨(R Z1950 u34 34),Z7188,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u119 (R Z2839 u115 115) 119),Z4735⟩⟩,⟨⟨⟨Z263,Z5097,Z263,Z263⟩,⟨Z1327,(R Z6748 u68 68),Z1327,Z1327⟩,⟨Z2181,Z7415,Z2181,Z2181⟩,Z3164⟩,⟨⟨Z588,Z5305,Z588,Z588⟩,⟨Z1498,(R Z6849 u68 68),Z1498,Z1498⟩,⟨(R u48 Z2361 48),Z7583,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3462⟩,⟨⟨Z773,(R Z6002 u68 68),Z773,Z773⟩,⟨(R u96 Z1643 96),Z7030,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3758⟩,⟨⟨Z1131,Z6366,Z1131,Z1131⟩,⟨Z1977,Z7215,Z1977,Z1977⟩,(R u113 Z2937 113),Z4782⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5141,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1356,(R Z6768 u68 68),Z1356,Z1356⟩,⟨Z2237,Z7458,Z2237,Z2237⟩,(R Z3235 u55 55)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5579,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1517,Z6892,Z1517,Z1517⟩,⟨(R u48 Z2405 48),Z7631,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3531⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6076,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1749 98),Z7082,(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2749,Z3832⟩,⟨⟨Z1162,Z6438,Z1162,Z1162⟩,⟨(R u119 Z2020 119),Z7247,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z2993 u114 114),Z4853⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5197,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u123 Z1402 123),(R Z6792 u68 68),(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2307,Z7501,Z2307,Z2307⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z693,Z5739,Z693,Z693⟩,⟨(R u96 Z1556 96),Z6938,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2453,Z7697,Z2453,Z2453⟩,Z3616⟩,⟨⟨(R u116 Z1024 116),Z6186,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z7119,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R Z2782 u114 114),Z3870⟩,⟨⟨(R u32 Z1215 32),Z6591,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),Z7309,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u123 (R Z3049 u115 115) 123),Z4916⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5064,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1287,(R Z6732 u68 68),Z1287,Z1287⟩,⟨Z2165,Z7378,Z2165,Z2165⟩,Z3133⟩,⟨⟨Z522,Z5264,Z522,Z522⟩,⟨Z1472,(R Z6821 u68 68),Z1472,Z1472⟩,⟨Z2342,Z7551,Z2342,Z2342⟩,Z3437⟩,⟨⟨Z739,(R Z5962 u68 68),Z739,Z739⟩,⟨(R u96 Z1606 96),Z6975,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2483 112),Z7802,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3699⟩,⟨⟨Z1105,Z6302,Z1105,Z1105⟩,⟨(R u98 Z1955 98),Z7193,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R Z2866 u52 52),Z4746⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5104,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1338,(R Z6752 u68 68),Z1338,Z1338⟩,⟨Z2204,Z7425,Z2204,Z2204⟩,Z3181⟩,⟨⟨Z595,Z5312,Z595,Z595⟩,⟨Z1504,(R Z6856 u68 68),Z1504,Z1504⟩,⟨(R u112 Z2375 112),Z7598,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6034,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z7041,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u119 (R u113 Z2708 113) 119),Z3762⟩,⟨⟨Z1138,Z6374,Z1138,Z1138⟩,⟨(R Z1998 u55 55),Z7220,(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z2959,Z4806⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5145,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1360,(R Z6774 u68 68),Z1360,Z1360⟩,⟨(R u48 Z2260 48),Z7467,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u123 (R u119 Z3254 119) 123)⟩,⟨⟨Z660,Z5658,Z660,Z660⟩,⟨(R u32 Z1522 32),Z6904,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2410 48),Z7638,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3555⟩,⟨⟨(R u51 Z954 51),Z6110,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7087,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R (R Z2756 u50 50) u53 53),Z3849⟩,⟨⟨(R u119 Z1181 119),Z6474,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2032 48),Z7262,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z2998 u114 114),Z4858⟩⟩,⟨⟨⟨Z471,Z5224,Z471,Z471⟩,⟨Z1407,(R Z6797 u68 68),Z1407,Z1407⟩,⟨Z2313,Z7507,Z2313,Z2313⟩,Z3328⟩,⟨⟨Z702,Z5745,Z702,Z702⟩,⟨(R u96 Z1560 96),Z6948,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2461 48),Z7704,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3620⟩,⟨⟨Z1042,Z6202,Z1042,Z1042⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7140,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u119 Z2816 119),Z3874⟩,⟨⟨(R u96 Z1229 96),Z6686,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,Z7315,Z2083,Z2083⟩,(R Z3075 u59 59),Z4932⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z5068,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R (R Z1305 u73 73) u81 81),(R Z6736 u68 68),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u98 Z2170 98),Z7402,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3152⟩,⟨⟨(R u67 Z546 67),Z5272,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1481,(R Z6828 u68 68),Z1481,Z1481⟩,⟨Z2346,Z7570,Z2346,Z2346⟩,Z3447⟩,⟨⟨Z749,(R Z5978 u68 68),Z749,Z749⟩,⟨(R u32 Z1628 32),Z6985,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2515 113),Z3706⟩,⟨⟨Z1121,Z6318,Z1121,Z1121⟩,⟨Z1959,Z7201,Z1959,Z1959⟩,(R u123 (R u113 Z2921 113) 123),Z4755⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5120,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1343,(R Z6757 u68 68),Z1343,Z1343⟩,⟨(R u123 Z2223 123),Z7433,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3205⟩,⟨⟨(R Z617 u68 68),Z5519,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1509,(R Z6864 u68 68),Z1509,Z1509⟩,⟨(R u112 Z2385 112),Z7605,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3515⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6046,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z7054,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u119 (R u113 Z2718 113) 119),Z3813⟩,⟨⟨Z1142,Z6406,Z1142,Z1142⟩,⟨Z2007,Z7229,Z2007,Z2007⟩,Z2973,Z4821⟩⟩,⟨⟨⟨Z372,Z5160,Z372,Z372⟩,⟨Z1374,(R Z6780 u68 68),Z1374,Z1374⟩,⟨(R u112 Z2275 112),Z7489,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3264⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5707,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z6918,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2430 112),Z7655,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3561⟩,⟨⟨(R u67 Z979 67),Z6158,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u67 Z1798 67),Z7095,(R u67 Z1798 67),(R u67 Z1798 67)⟩,Z2768,Z3860⟩,⟨⟨(R u119 Z1189 119),Z6500,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2045 48),Z7296,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u123 Z3031 123),Z4887⟩⟩,⟨⟨⟨Z478,Z5240,Z478,Z478⟩,⟨(R u32 Z1430 32),(R Z6803 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2326,Z7515,Z2326,Z2326⟩,Z3339⟩,⟨⟨Z706,Z5816,Z706,Z706⟩,⟨(R u32 Z1576 32),Z6954,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2471 48),Z7713,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3658⟩,⟨⟨Z1070,Z6244,Z1070,Z1070⟩,⟨Z1905,Z7155,Z1905,Z1905⟩,(R u119 Z2823 119),Z3878⟩,⟨⟨(R u96 Z1238 96),(R Z6716 u68 68),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7334,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u123 (R u116 Z3087 116) 123),Z4989⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25395 ok25395)
