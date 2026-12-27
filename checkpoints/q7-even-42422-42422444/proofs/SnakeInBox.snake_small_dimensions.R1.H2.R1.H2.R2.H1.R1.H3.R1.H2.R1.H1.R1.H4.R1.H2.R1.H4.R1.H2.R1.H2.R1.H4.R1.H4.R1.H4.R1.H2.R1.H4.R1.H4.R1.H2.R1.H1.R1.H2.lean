import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s17867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14094180434) (lf 57349) (lf 57349)) (lf 102816619602099) (lf 14966972575) (lf 9372062961325334003728)) (node (node (lf 42334217674757) (lf 9396142092) (lf 42334217674757) (lf 42334217674757)) (lf 4094124077) (lf 13872528070710259286072) (lf 9371765736944066543656)) (node (node (lf 10330573028833030774806) (lf 11006165028) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 13826097355) (lf 3490073) (lf 9298122883533751631926)) (node (node (lf 1400875) (lf 945853785665323058) (lf 1400875) (lf 1400875)) (lf 65426781003799) (lf 3514795) (lf 141296774594574))) (node (node (node (lf 1155205) (lf 141300801060938) (lf 1155205) (lf 1155205)) (lf 16443154597) (lf 2105553) (lf 7600770212876601507868)) (node (node (lf 81605370723245044522893318) (lf 765690004797440014) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 8523341871) (lf 139654822838458) (lf 9371756733043346669614)) (node (node (lf 1548445) (lf 1125990074984349732) (lf 1548445) (lf 1548445)) (lf 43435743043599) (lf 3244331) (lf 9372062995410194464846)) (node (node (lf 95119232770189) (lf 14093762642) (lf 95119232770189) (lf 95119232770189)) (lf 14564384981) (lf 3309943) (lf 141304022384662))) (node (node (node (lf 22541666230281) (lf 9126985736) (lf 22541666230281) (lf 22541666230281)) (lf 3825655861) (lf 69826438094895) (lf 7896107269240841109532)) (node (node (lf 82209907429036952849072136) (lf 137448483930126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1564861) (lf 1056895) (lf 9150512897748741242926)) (node (node (lf 1319069) (lf 115456640434214) (lf 1319069) (lf 1319069)) (lf 7583965257) (lf 3375425) (lf 725156514947497992)) (node (node (lf 25841409253391) (lf 945866979804856394) (lf 25841409253391) (lf 25841409253391)) (lf 14967070923) (lf 3383707) (lf 10805428262))) (node (node (node (lf 7379454317793767399556) (lf 639588120819515404) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 67623924949035) (lf 8389566517) (lf 7896026205547059920926)) (node (node (lf 12147990661) (lf 115454224154646) (lf 12147990661) (lf 12147990661)) (lf 47834058006599) (lf 3449251) (lf 9372026952319524274228)) (node (node (lf 30239724216359) (lf 1098971775351963690) (lf 30239724216359) (lf 30239724216359)) (lf 14363033811) (lf 3260747) (lf 1157540562351046668)) (node (lf 7583703081) (lf 6376087631) (lf 7526983229984559317008) (lf 93469293789226)))) (node (node (node (node (lf 155655) (lf 966689) (lf 155655) (lf 155655)) (lf 12483739827) (lf 106390194915959185433296928) (lf 7526974227183351070744)) (node (node (lf 918820095555379332) (lf 909804095509413900) (lf 918820095555379332) (lf 918820095555379332)) (lf 12685107381) (lf 69827377979483) (lf 7896134297435675148328)) (node (node (lf 972878685320454280) (lf 97867541135396) (lf 972878685320454280) (lf 972878685320454280)) (lf 44535388921869) (lf 3359007) (lf 9372062982216054931510)) (node (node (lf 1342104577880973322) (lf 1125997771565678642) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 122060287959250) (lf 3309935) (lf 93469293232150))) (node (node (node (lf 1543577607) (lf 1157559258746617938) (lf 1543577607) (lf 1543577607)) (lf 34638307680295) (lf 2040009) (lf 6715371533333206204444)) (node (node (lf 96217938927759) (lf 93468018163726) (lf 96217938927759) (lf 96217938927759)) (lf 12819325087) (lf 16980599029) (lf 7896026214343152943150)) (node (node (lf 10551960982613844549654) (lf 945849385739436070) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 100949364644900102929432590) (lf 3195187) (lf 9298239993616737894484)) (node (node (lf 11611234445) (lf 16375513198) (lf 11611234445) (lf 11611234445)) (lf 16711884953) (lf 3449251) (lf 141298653020198))) (node (node (node (lf 84122371432583) (lf 765686708141637640) (lf 84122371432583) (lf 84122371432583)) (lf 8120639529) (lf 13577380161132323012656) (lf 7896161312436369653788)) (node (node (lf 97316510998665) (lf 909805197973864462) (lf 97316510998665) (lf 97316510998665)) (lf 2105535) (lf 2105597) (lf 9371900848231422787630)) (node (node (lf 29140078370853) (lf 7748434245155675324458) (lf 29140078370853) (lf 29140078370853)) (lf 14027448465) (lf 3547567) (lf 141296371548168)) (node (lf 97318524510351) (lf 16846119123) (lf 3506559) (lf 17247944742))) (node (node (node (lf 2885804043) (lf 738667312621846540) (lf 2885804043) (lf 2885804043)) (lf 12685107371) (lf 138555110105300) (lf 8855392005370522796062)) (node (node (lf 116558702772356) (lf 945853783786012694) (lf 116558702772356) (lf 116558702772356)) (lf 1646665) (lf 3383707) (lf 7822347328837284118582)) (node (node (lf 1324087980348203014) (lf 9224471008630530801706) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 1531287651155116117) (lf 3195219) (lf 141296773939214)) (node (lf 11879702673) (lf 6376054815) (lf 9297942718657935556624) (lf 1157562554597195818)))) (node (node (node (node (lf 1097860) (lf 115459526115398) (lf 1097860) (lf 1097860)) (lf 12416622771) (lf 2105567) (lf 7895963151853741735960)) (node (node (lf 25840603766799) (lf 9224470992137856385036) (lf 25840603766799) (lf 25840603766799)) (lf 9298010295745849426076) (lf 1702429936701104186) (lf 8855392010868080934952)) (node (node (lf 14631026844) (lf 11006754852) (lf 14631026844) (lf 14631026844)) (lf 13758980237) (lf 3522847) (lf 9298239987019668127816)) (node (node (lf 12483674283) (lf 16375513158) (lf 12483674283) (lf 12483674283)) (lf 14899929298) (lf 3441009) (lf 10805100566))) (node (node (node (lf 2617368583) (lf 141303619682414) (lf 2617368583) (lf 2617368583)) (lf 65424633159703) (lf 16980222125) (lf 7895990175650529263644)) (node (node (lf 113811198697607) (lf 7453286324582622838798) (lf 113811198697607) (lf 113811198697607)) (lf 17114325175) (lf 69827243728991) (lf 8855274920576303972398)) (node (node (lf 14966579343) (lf 13556596774) (lf 14966579343) (lf 14966579343)) (lf 999913480378728590) (lf 3326259) (lf 9372026971011221946454)) (node (node (lf 103915460010125) (lf 137455329034356) (lf 103915460010125) (lf 103915460010125)) (lf 67626341195851) (lf 3277179) (lf 1056806))) (node (node (node (lf 110511187370119) (lf 111059801817096) (lf 110511187370119) (lf 110511187370119)) (lf 12416639129) (lf 2007157) (lf 6715371534432717832222)) (node (node (lf 7674638256168252833928) (lf 78073245319182) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2105533) (lf 3219847) (lf 9371909855430677545006)) (node (node (lf 2751766533) (lf 11409080362) (lf 2751766533) (lf 2751766533)) (lf 16174948497) (lf 3293511) (lf 88520081457164)) (node (lf 96768768688270) (lf 6241869901) (lf 7526956208386795044880) (lf 11409563690))) (node (node (node (lf 15944059559947) (lf 909804095509151756) (lf 15944059559947) (lf 15944059559947)) (lf 12819325099) (lf 1135043461982617780) (lf 6715398561528040243240)) (node (node (lf 30238650343447) (lf 13556596758) (lf 30238650343447) (lf 30238650343447)) (lf 14564270217) (lf 3457297) (lf 9298086854736732602422)) (node (node (lf 10920724719606218145800) (lf 11946278962) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 16443449557) (lf 3342675) (lf 10805690382)) (node (lf 16174686353) (lf 14967070935) (lf 9371765723749927010320) (lf 909824992068845618)))) (node (node (node (node (lf 2483134469) (lf 10805493830) (lf 2483134469) (lf 2483134469)) (lf 16443154611) (lf 1810593) (lf 9372026936926361485336)) (node (node (lf 43432789794827) (lf 78072707727374) (lf 43432789794827) (lf 43432789794827)) (lf 4228309039) (lf 140204578660539) (lf 9371909852132142661672)) (node (node (lf 1279072875734892573) (lf 7748542328248197529636) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 1695823) (lf 3309863) (lf 8855401038958056620110)) (node (node (lf 24741897609229) (lf 13556891722) (lf 24741897609229) (lf 24741897609229)) (lf 8120901717) (lf 3539313) (lf 17247879190))) (node (node (node (lf 4765048839) (lf 141304022384758) (lf 4765048839) (lf 4765048839)) (lf 104465954169010) (lf 16913105068) (lf 7822239228152575868956)) (node (node (lf 927837191354318991) (lf 115458251046926) (lf 927837191354318991) (lf 927837191354318991)) (lf 516129) (lf 115457138711701987074490430) (lf 9298059828740921819182)) (node (node (lf 270365) (lf 966694) (lf 270365) (lf 270365)) (lf 1712209) (lf 3391803) (lf 9372063014101892137072)) (node (node (lf 6936768500368374268044) (lf 1098993765584617542) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14832853195) (lf 3416479) (lf 111061479538726))) (node (node (node (lf 7379382255801213173892) (lf 9127772168) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12416524441) (lf 8121131093) (lf 9297915704756752678942)) (node (node (lf 12147990681) (lf 765702099425329174) (lf 12147990681) (lf 12147990681)) (lf 1450145) (lf 3318163) (lf 9372062977818008420398)) (node (node (lf 99517413531813) (lf 134151828045866) (lf 99517413531813) (lf 99517413531813)) (lf 1522266157712302098) (lf 3490121) (lf 10805673996)) (node (lf 3288719401) (lf 14832853205) (lf 7895909104260166680592) (lf 909820594022334506))) (node (node (node (lf 24740957921293) (lf 9224173754562449391628) (lf 24740957921293) (lf 24740957921293)) (lf 16845856947) (lf 69826975031351) (lf 7379517376979811090472)) (node (node (lf 47832447049751) (lf 966678) (lf 47832447049751) (lf 47832447049751)) (lf 1486230763086635018) (lf 3277079) (lf 9371900852629469298742)) (node (node (lf 12416524453) (lf 909824986230341682) (lf 12416524453) (lf 12416524453)) (lf 48934106587207) (lf 3539291) (lf 88520216395790)) (node (lf 1378133375436881971) (lf 14967038159) (lf 9371873810140984098832) (lf 141299190513714))))) (node (node (node (node (node (lf 90117) (lf 1319022) (lf 90117) (lf 90117)) (lf 102266796671155) (lf 17114587295) (lf 9372080975723843518480)) (node (node (lf 42334217805837) (lf 134149814779916) (lf 42334217805837) (lf 42334217805837)) (lf 8389107771) (lf 13872528070710125068344) (lf 7896107275837910876200)) (node (node (lf 10330573028833030774792) (lf 90164651409444) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 14631403723) (lf 3375389) (lf 9150666024534118629430)) (node (node (lf 1342104577880981547) (lf 945853786202193970) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 65426780905495) (lf 3211631) (lf 1157562552718147598))) (node (node (node (lf 11074117765) (lf 141300801126474) (lf 11074117765) (lf 11074117765)) (lf 9002857885867424759972) (lf 1712289) (lf 7822131141761518780444)) (node (node (lf 87420906365063) (lf 9529769998) (lf 87420906365063) (lf 87420906365063)) (lf 8523341855) (lf 14020102025499227619420) (lf 6863008546213539004462)) (node (node (lf 1810589) (lf 801734195516096550) (lf 1810589) (lf 1810589)) (lf 61028197556239) (lf 3260715) (lf 9372081009808703979598)) (node (node (lf 11611234469) (lf 134154512400466) (lf 11611234469) (lf 11611234469)) (lf 14564384921) (lf 3342711) (lf 11007172644))) (node (node (node (lf 40133852274697) (lf 90169080578056) (lf 40133852274697) (lf 40133852274697)) (lf 3825655849) (lf 1648379043718479918) (lf 9371846795140289593372)) (node (node (lf 79724190736521) (lf 1098956382189174798) (lf 79724190736521) (lf 79724190736521)) (lf 1564857) (lf 1056893) (lf 9298086850338686091310)) (node (node (lf 1319065) (lf 7919747110) (lf 1319065) (lf 1319065)) (lf 5436416017) (lf 3408193) (lf 88519813021704)) (node (node (lf 61026049810471) (lf 1098989367538335818) (lf 61026049810471) (lf 61026049810471)) (lf 16846151899) (lf 3408255) (lf 17247879206))) (node (node (node (lf 1006739467) (lf 9395421196) (lf 1006739467) (lf 1006739467)) (lf 11585104751533025091634) (lf 68727329169461) (lf 9150512888952648220702)) (node (node (lf 14295474309) (lf 11408850966) (lf 14295474309) (lf 14295474309)) (lf 1468216364308684806) (lf 3482023) (lf 9372062981116543303732)) (node (node (lf 10846928735012546469894) (lf 7748542331546732412970) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 14631469267) (lf 3293515) (lf 88520082178060)) (node (lf 7583703057) (lf 6376087583) (lf 7822131135164449013776) (lf 141298653577258)))) (node (node (node (node (lf 155659) (lf 1319030) (lf 155659) (lf 155659)) (lf 1482805) (lf 1827037) (lf 7895909108658213191704)) (node (node (lf 918828891648401540) (lf 76973733363724) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685107373) (lf 69827377979451) (lf 9298086847040151207976)) (node (node (lf 14698373277) (lf 11006427172) (lf 14698373277) (lf 14698373277)) (lf 51132458688525) (lf 3408159) (lf 9372080996614564446262)) (node (node (lf 102816082665643) (lf 13556596806) (lf 102816082665643) (lf 102816082665643)) (lf 122060287959250) (lf 3342703) (lf 141298653020182))) (node (node (node (lf 2617319431) (lf 115459526410322) (lf 2617319431) (lf 2617319431)) (lf 30239992635415) (lf 2039977) (lf 9371702679952213475356)) (node (node (lf 113811198713999) (lf 9002776797980024717326) (lf 113811198713999) (lf 113811198713999)) (lf 17114325179) (lf 16980598973) (lf 9150404811357684154414)) (node (node (lf 10551960982613844549646) (lf 93466407551014) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 114912858300559) (lf 3227955) (lf 9372026969911710318676)) (node (node (lf 97318390243469) (lf 966766) (lf 97318390243469) (lf 97318390243469)) (lf 1794139) (lf 3506553) (lf 141299189956646))) (node (node (node (lf 92918464454791) (lf 97865662087176) (lf 92918464454791) (lf 92918464454791)) (lf 8120639513) (lf 1657395039200477232) (lf 9371900838335818137628)) (node (node (lf 114908697043081) (lf 9224281842053018107918) (lf 114908697043081) (lf 114908697043081)) (lf 1548473) (lf 2105593) (lf 8855401021365870575662)) (node (node (lf 24741763391493) (lf 801734199542693930) (lf 24741763391493) (lf 24741763391493)) (lf 14027432137) (lf 3211591) (lf 909801896485855240)) (node (lf 105015105904783) (lf 16846119115) (lf 3539327) (lf 141304022384678))) (node (node (node (lf 5033287691) (lf 9224110704167666089996) (lf 5033287691) (lf 5033287691)) (lf 138001394393259) (lf 138555110105268) (lf 9298113863140357341214)) (node (node (lf 116560313417880) (lf 97863917256726) (lf 116560313417880) (lf 116560313417880)) (lf 12101460473106039095304) (lf 3211535) (lf 7896134305132256542774)) (node (node (lf 1384489) (lf 11945951282) (lf 1384489) (lf 1384489)) (lf 14564368595) (lf 3227987) (lf 765700456868823054)) (node (lf 11879686313) (lf 8523604047) (lf 7527091316375616405520) (lf 11946696754)))) (node (node (node (node (lf 1089541) (lf 10805428294) (lf 1089541) (lf 1089541)) (lf 12685058227) (lf 1826977) (lf 7527046284777389129752)) (node (node (lf 43432789811215) (lf 738668406630432782) (lf 43432789811215) (lf 43432789811215)) (lf 1564735) (lf 1702428837122097210) (lf 9371900844932887904296)) (node (node (lf 14631256220) (lf 11006820388) (lf 14631256220) (lf 14631256220)) (lf 14027432077) (lf 3211559) (lf 9372026963314640552008)) (node (node (lf 1417261) (lf 966726) (lf 1417261) (lf 1417261)) (lf 5973401685) (lf 3457393) (lf 111061479538710))) (node (node (node (lf 4764852231) (lf 17247944814) (lf 4764852231) (lf 4764852231)) (lf 93696104730989123407757334) (lf 16913400012) (lf 7379517370382741323804)) (node (node (lf 783713206245908614) (lf 801718806379905038) (lf 783713206245908614) (lf 783713206245908614)) (lf 12819226783) (lf 69826975227999) (lf 9150422825756193669166)) (node (node (lf 122608365592719) (lf 14093533222) (lf 122608365592719) (lf 122608365592719)) (lf 114363102478478) (lf 3391797) (lf 9372062999808240975958)) (node (node (lf 12684992677) (lf 16778215542) (lf 12684992677) (lf 12684992677)) (lf 67626072694859) (lf 3342715) (lf 2105382))) (node (node (node (lf 92918464454789) (lf 115457848393736) (lf 92918464454789) (lf 92918464454789)) (lf 12416622761) (lf 8389599349) (lf 7600815249972386922526)) (node (node (lf 3422740499) (lf 1125977980356378638) (lf 3422740499) (lf 3422740499)) (lf 1515697) (lf 3227907) (lf 9371927869829187059758)) (node (node (lf 3557138469) (lf 111062083518506) (lf 3557138469) (lf 3557138469)) (lf 1728595) (lf 3342663) (lf 88520081588236)) (node (lf 104465417232526) (lf 6241820749) (lf 7895891089861657165840) (lf 17248370730))) (node (node (node (lf 42333143932939) (lf 76973733101580) (lf 42333143932939) (lf 42333143932939)) (lf 16845889723) (lf 69827109511255) (lf 7822203205952626606120)) (node (node (lf 47830836387863) (lf 14093533206) (lf 47830836387863) (lf 47830836387863)) (lf 118761216090248) (lf 3490065) (lf 9371873831031705026614)) (node (node (lf 97318121808009) (lf 134152364916786) (lf 97318121808009) (lf 97318121808009)) (lf 16443482325) (lf 3391829) (lf 17248141326)) (node (lf 1466419) (lf 14967070927) (lf 9298059812248247402512) (lf 945853789087875122)))) (node (node (node (node (lf 9463472261) (lf 17247944774) (lf 9463472261) (lf 9463472261)) (lf 12416622757) (lf 1777873) (lf 9372080980121890029592)) (node (node (lf 43433863536651) (lf 6567779558648170446862) (lf 43433863536651) (lf 43433863536651)) (lf 4228309023) (lf 139654890217690) (lf 9298239969427482083368)) (node (node (lf 10478164998020239958028) (lf 909817292601770020) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 44535523139655) (lf 3326247) (lf 9371909873022863589454)) (node (node (lf 33538124898317) (lf 134153975529546) (lf 33538124898317) (lf 33538124898317)) (lf 5973385241) (lf 3211639) (lf 141303619682326))) (node (node (node (lf 9597689991) (lf 76974940848136) (lf 9597689991) (lf 9597689991)) (lf 12349530290) (lf 69826572574799) (lf 7896026204447548293148)) (node (node (lf 927837191354310790) (lf 9530359822) (lf 927837191354310790) (lf 927837191354310790)) (lf 466993) (lf 140204578693311) (lf 9371846805035894243374)) (node (node (lf 270361) (lf 16778215462) (lf 270361) (lf 270361)) (lf 5436465229) (lf 3473723) (lf 9372081028500401651824)) (node (node (lf 1433647) (lf 134148204118086) (lf 1433647) (lf 1433647)) (lf 16846135515) (lf 3473789) (lf 141300800765990))) (node (node (node (lf 7379454313395251101828) (lf 137448081276936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16711622809) (lf 8121131061) (lf 7527046288075924013086)) (node (node (lf 14295474329) (lf 11006148630) (lf 14295474329) (lf 14295474329)) (lf 2105521) (lf 3326211) (lf 9372080992216517935150)) (node (node (lf 94569275629700) (lf 11409473578) (lf 94569275629700) (lf 94569275629700)) (lf 1522266157846519826) (lf 3539273) (lf 88520081850380)) (node (lf 7583703087) (lf 14832853197) (lf 8855139796094808195088) (lf 1157536166317735978))) (node (node (node (lf 42333143965709) (lf 9395814412) (lf 42333143965709) (lf 42333143965709)) (lf 16845856939) (lf 1684412239320891446) (lf 7822239234749645635624)) (node (node (lf 84023517546404981246148614) (lf 16778215446) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1486237360156401674) (lf 3326231) (lf 8043744286519220420662)) (node (node (lf 11342749833) (lf 97863917420594) (lf 11342749833) (lf 11342749833)) (lf 52232641470535) (lf 3318163) (lf 141296774529038)) (node (lf 1378131176279400466) (lf 17114587351) (lf 9298122862643030704144) (lf 1157562555134066738))))) (node (node (node (node (node (lf 155653) (lf 2105454) (lf 155653) (lf 155653)) (lf 12215287987) (lf 778273) (lf 6346382606463792283672)) (node (node (lf 112711552868493) (lf 9396207628) (lf 112711552868493) (lf 112711552868493)) (lf 8389107765) (lf 16712114393) (lf 9298059825442386935848)) (node (node (lf 12416393353) (lf 93469494558756) (lf 12416393353) (lf 12416393353)) (lf 14631420107) (lf 3391773) (lf 9298239977124063477814)) (node (node (lf 1342097980676988938) (lf 1098976173398802482) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 103367511432038939215052822) (lf 3244399) (lf 10804838422))) (node (node (node (lf 1351813) (lf 1157562556744679498) (lf 1351813) (lf 1351813)) (lf 1499191) (lf 9445732885817342951584) (lf 7895918118056491204636)) (node (node (lf 96216999387271) (lf 78072707858446) (lf 96216999387271) (lf 96216999387271)) (lf 12819325111) (lf 14020102025499227422780) (lf 7600878309163263246382)) (node (node (lf 14832345229) (lf 11408850982) (lf 14832345229) (lf 14832345229)) (lf 61028197523471) (lf 3309867) (lf 8855401042256591503444)) (node (node (lf 103915460059277) (lf 14093828178) (lf 103915460059277) (lf 103915460059277)) (lf 14564368585) (lf 3408249) (lf 141298250924068))) (node (node (node (lf 40134926016521) (lf 9127116808) (lf 40134926016521) (lf 40134926016521)) (lf 8120639543) (lf 1648386740299874350) (lf 7896134290838605381660)) (node (node (lf 97316511015053) (lf 78073244991502) (lf 97316511015053) (lf 97316511015053)) (lf 1564849) (lf 1056881) (lf 9371873826633658515502)) (node (node (lf 1319057) (lf 97867943788586) (lf 1319057) (lf 1319057)) (lf 7583965201) (lf 3440961) (lf 88519813152776)) (node (node (lf 61026049810447) (lf 111058594152522) (lf 61026049810447) (lf 61026049810447)) (lf 138003407855819) (lf 3441023) (lf 141303619682342))) (node (node (node (lf 2885787659) (lf 90169349013516) (lf 2885787659) (lf 2885787659)) (lf 11585104751533025091626) (lf 7852433461) (lf 9371873817837565493278)) (node (node (lf 14295670941) (lf 909820588183601174) (lf 14295670941) (lf 14295670941)) (lf 1468220762355195910) (lf 3514795) (lf 7896044233139708969014)) (node (node (lf 1324083581899038726) (lf 909820591136653354) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 14631485651) (lf 3342667) (lf 88520082243596)) (node (lf 11879702701) (lf 6376054863) (lf 7895918111459421437968) (lf 1157559256062263338)))) (node (node (node (node (lf 1161938600137375748) (lf 111061479538758) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 64324987412517) (lf 1827033) (lf 6198817661073102192664)) (node (node (lf 918828892453707908) (lf 7748542315054057996300) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685058221) (lf 68727731871803) (lf 9371873823335123632168)) (node (node (lf 14698373279) (lf 111061680865316) (lf 14698373279) (lf 14698373279)) (lf 14027432139) (lf 3440927) (lf 9371873833230728282170)) (node (node (lf 11678351531) (lf 14093533254) (lf 11678351531) (lf 11678351531)) (lf 14497276114) (lf 3375473) (lf 141299189956630))) (node (node (node (lf 4764803079) (lf 141301337997394) (lf 4764803079) (lf 4764803079)) (lf 65424633258023) (lf 136355549610152) (lf 7600842270470639566876)) (node (node (lf 96217938911367) (lf 97866064740366) (lf 96217938911367) (lf 96217938911367)) (lf 12819292335) (lf 2089087) (lf 7600896323561772761134)) (node (node (lf 86441664369572614550765582) (lf 11945787430) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 122609439694991) (lf 3277107) (lf 9372081013107238862932)) (node (node (lf 11879686309) (lf 16778215534) (lf 11879686309) (lf 11879686309)) (lf 67626206978131) (lf 3219847) (lf 311329))) (node (node (node (lf 110510650499207) (lf 9224173752363426136072) (lf 110510650499207) (lf 110510650499207)) (lf 12416639157) (lf 1974481) (lf 8855401011470265925660)) (node (node (lf 7674638256168252850316) (lf 9002956941965119864846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548465) (lf 2105585) (lf 9150548926545760272430)) (node (node (lf 3020234789) (lf 9002812842170206535722) (lf 3020234789) (lf 3020234789)) (lf 16174948557) (lf 3227975) (lf 1157540562082611208)) (node (lf 855780697969082510) (lf 9224371956933029675210) (lf 5756068777307456864272) (lf 11408850977))) (node (node (node (lf 5033517067) (lf 765688905285812236) (lf 5033517067) (lf 5033517067)) (lf 16845873339) (lf 136355885252788) (lf 9298239963929923944478)) (node (node (lf 116560313417860) (lf 97864454127638) (lf 116560313417860) (lf 116560313417860)) (lf 1477229061658451976) (lf 3244303) (lf 8855364996966898057270)) (node (node (lf 31338833174565) (lf 111062620389426) (lf 31338833174565) (lf 31338833174565)) (lf 14832804051) (lf 3277139) (lf 801729253887852558)) (node (lf 11879686289) (lf 6375989279) (lf 7896026197850478526480) (lf 97867339972658)))) (node (node (node (node (lf 872488965) (lf 17247879238) (lf 872488965) (lf 872488965)) (lf 12148170917) (lf 1810649) (lf 7600842268271616311320)) (node (node (lf 43433863553039) (lf 765690004797308942) (lf 43433863553039) (lf 43433863553039)) (lf 4228341791) (lf 1702429936633724986) (lf 8855401018067335692328)) (node (node (lf 14631256222) (lf 137449960325156) (lf 14631256222) (lf 14631256222)) (lf 14832738445) (lf 3227943) (lf 9372062992111659581512)) (node (node (lf 26941055131661) (lf 16778215494) (lf 26941055131661) (lf 26941055131661)) (lf 5973401673) (lf 3482023) (lf 115459526115350))) (node (node (node (lf 2617434119) (lf 141304022384750) (lf 2617434119) (lf 2617434119)) (lf 104465954169010) (lf 16913399980) (lf 7527091322972686172188)) (node (node (lf 927828394321764486) (lf 9530032142) (lf 927828394321764486) (lf 927828394321764486)) (lf 17114325167) (lf 115457138711704186634616894) (lf 9297996778346138517550)) (node (node (lf 999903581619609742) (lf 901158) (lf 999903581619609742) (lf 999903581619609742)) (lf 122059751022734) (lf 3359031) (lf 9372081014206750490710)) (node (node (lf 11611185293) (lf 1098989367538040902) (lf 11611185293) (lf 11611185293)) (lf 12765570287955625001034) (lf 3375485) (lf 10805100582))) (node (node (node (lf 110512261243017) (lf 9127706632) (lf 110512261243017) (lf 110512261243017)) (lf 12416622745) (lf 68727597867093) (lf 7822176178857304195102)) (node (node (lf 5570224147) (lf 1098956382323769358) (lf 5570224147) (lf 5570224147)) (lf 1515681) (lf 3260675) (lf 9298239972726016966702)) (node (node (lf 3020201989) (lf 115460130095146) (lf 3020201989) (lf 3020201989)) (lf 1522266157846528083) (lf 3424585) (lf 765700456734605324)) (node (lf 104465350082702) (lf 8389369941) (lf 6715317483540607893520) (lf 93469293461546))) (node (node (node (lf 15944059559941) (lf 93467883945996) (lf 15944059559941) (lf 15944059559941)) (lf 12550824107) (lf 69827109511223) (lf 9297942731852075089960)) (node (node (lf 47832447000599) (lf 901142) (lf 47832447000599) (lf 47832447000599)) (lf 1663051) (lf 3522833) (lf 7896161326730020814902)) (node (node (lf 11879653541) (lf 11946344498) (lf 11879653541) (lf 11879653541)) (lf 1098999269854716114) (lf 3359063) (lf 88520216068110)) (node (lf 32439284441139) (lf 17114587355) (lf 9150512881256066826256) (lf 141299190448178)))) (node (node (node (node (lf 1122437) (lf 141304022384710) (lf 1122437) (lf 1122437)) (lf 16443187381) (lf 2105561) (lf 6346391615862070296604)) (node (node (lf 43433863667727) (lf 90169483231246) (lf 43433863667727) (lf 43433863667727)) (lf 8523341879) (lf 139654890217658) (lf 9372026945722454507560)) (node (node (lf 10478164998020239958028) (lf 945846089620799524) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 44535523106831) (lf 3522857) (lf 9298239990318203011150)) (node (node (lf 97318390292621) (lf 13556957258) (lf 97318390292621) (lf 97318390292621)) (lf 8120901705) (lf 3252619) (lf 10805493782))) (node (node (node (lf 9530572935) (lf 738665108095549448) (lf 9530572935) (lf 9530572935)) (lf 12752191671) (lf 69826572574767) (lf 8855256896282189807644)) (node (node (lf 44531361898509) (lf 134149948997646) (lf 44531361898509) (lf 44531361898509)) (lf 401441) (lf 140754602934462) (lf 7896134300734210031662)) (node (node (lf 270353) (lf 7382548518) (lf 270353) (lf 270353)) (lf 5436465225) (lf 3506491) (lf 9372081032898448162936)) (node (node (lf 26941189349415) (lf 7919747142) (lf 26941189349415) (lf 26941189349415)) (lf 14967070931) (lf 3506557) (lf 115459526115366))) (node (node (node (lf 7379454317793297612932) (lf 7748542312855034740744) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1531963) (lf 66528305913909) (lf 7600842271570151194654)) (node (node (lf 14295441541) (lf 90167335747606) (lf 14295441541) (lf 14295441541)) (lf 2105505) (lf 3350935) (lf 9371765743541136310324)) (node (node (lf 98967322140804) (lf 137450362978346) (lf 98967322140804) (lf 98967322140804)) (lf 120410953392339) (lf 3195211) (lf 909815644810723340)) (node (lf 7583703085) (lf 14832804045) (lf 6198817656675055681552) (lf 945849391041364010))) (node (node (node (lf 42334217707533) (lf 111060070252556) (lf 42334217707533) (lf 42334217707533)) (lf 9224227824150620029098) (lf 1684415537855774774) (lf 7896026211044618059816)) (node (node (lf 84023517546408279781031942) (lf 111058593857558) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1486237360290619402) (lf 3408153) (lf 8855401025763917086774)) (node (node (lf 12416524425) (lf 1098976173398474802) (lf 12416524425) (lf 12416524425)) (lf 65426781003847) (lf 3408225) (lf 1157559254183215118)) (node (lf 1378133375302656018) (lf 14967038111) (lf 9298239956233342550032) (lf 1318982))))) (node (node (node (node (node (lf 90119) (lf 17248977012) (lf 90119) (lf 90119)) (lf 12483723443) (lf 663585) (lf 6715317487938654404632)) (node (node (lf 774704907479523460) (lf 137448349712396) (lf 774704907479523460) (lf 774704907479523460)) (lf 8389107741) (lf 2056315) (lf 7822347321140702724136)) (node (node (lf 14563877001) (lf 9224137738959569895460) (lf 14563877001) (lf 14563877001)) (lf 1679437) (lf 3490077) (lf 9372026953419035902006)) (node (node (lf 1342104577746755594) (lf 97864454619186) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 122060287959250) (lf 3285391) (lf 17247289366))) (node (node (node (lf 1105927) (lf 141301337931858) (lf 1105927) (lf 1105927)) (lf 31339772796967) (lf 958501) (lf 9371657643955939688476)) (node (node (lf 113809185431687) (lf 78073244729358) (lf 113809185431687) (lf 113809185431687)) (lf 12819325103) (lf 14020102025498824769596) (lf 7822239238048180518958)) (node (node (lf 1302559) (lf 909820588183601190) (lf 1302559) (lf 1302559)) (lf 100949364644900102929465358) (lf 3326251) (lf 9298122900026426048596)) (node (node (lf 12684992683) (lf 137453047332946) (lf 12684992683) (lf 12684992683)) (lf 14564368537) (lf 3424633) (lf 93469293232166))) (node (node (node (lf 40134926082057) (lf 93467615510536) (lf 40134926082057) (lf 40134926082057)) (lf 8120639541) (lf 1974385) (lf 8855364982673246896156)) (node (node (lf 114908697059469) (lf 7748542316153569624078) (lf 114908697059469) (lf 114908697059469)) (lf 1564833) (lf 2105599) (lf 9298113871936450363438)) (node (node (lf 1351717) (lf 7453286339975785627690) (lf 1351717) (lf 1351717)) (lf 14027448525) (lf 3473729) (lf 10805641224)) (node (lf 61026049777679) (lf 14698569931) (lf 3473791) (lf 10805493798))) (node (node (node (lf 5033271307) (lf 738667312084975628) (lf 5033271307) (lf 5033271307)) (lf 12685107379) (lf 136905641074869) (lf 7896161313535881281566)) (node (node (lf 98966516727940) (lf 11945787414) (lf 98966516727940) (lf 98966516727940)) (lf 1468220762757849094) (lf 3547567) (lf 9371846809433940754486)) (node (node (lf 1324087979945549830) (lf 9002956957358282653738) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 1744981) (lf 3359055) (lf 88520215805966)) (node (lf 11879702697) (lf 8523604055) (lf 7600842263873569800208) (lf 141298653642794)))) (node (node (node (node (lf 1106053) (lf 141300800766022) (lf 1106053) (lf 1106053)) (lf 11363716799950966136882) (lf 1827025) (lf 6715371531134182948888)) (node (node (lf 1171471) (lf 76973733691404) (lf 1171471) (lf 1171471)) (lf 12684992669) (lf 1702429936701104218) (lf 7896161319033439420456)) (node (node (lf 12483543196) (lf 115459727441956) (lf 12483543196) (lf 12483543196)) (lf 14832738507) (lf 3490079) (lf 9298086864632337252424)) (node (node (lf 12483657899) (lf 901190) (lf 12483657899) (lf 12483657899)) (lf 14899937495) (lf 3408241) (lf 1318934))) (node (node (node (lf 1543626759) (lf 1157562557281550418) (lf 1543626759) (lf 1543626759)) (lf 65424633258007) (lf 16174915757) (lf 7822203199355556839452)) (node (node (lf 113810124955783) (lf 801718803695550478) (lf 113810124955783) (lf 113810124955783)) (lf 12819292319) (lf 69827243729007) (lf 8043618181331607306286)) (node (node (lf 12819095695) (lf 573478) (lf 12819095695) (lf 12819095695)) (lf 122059751022794) (lf 3309875) (lf 9298239994716249522262)) (node (node (lf 11879686285) (lf 16375529588) (lf 11879686285) (lf 11879686285)) (lf 67626206978123) (lf 3244411) (lf 1318950))) (node (node (node (lf 92919001325703) (lf 9127378952) (lf 92919001325703) (lf 92919001325703)) (lf 12416639145) (lf 1974449) (lf 9372026939125384740892)) (node (node (lf 7674638256168252850312) (lf 1098956382189502478) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1548449) (lf 3195139) (lf 9298122879135705120814)) (node (node (lf 3557105701) (lf 801734200079564842) (lf 3557105701) (lf 3557105701)) (lf 14027432081) (lf 3260743) (lf 725157614727577612)) (node (lf 104465417232554) (lf 6241869909) (lf 6346364587667236257808) (lf 11409825834))) (node (node (node (lf 1155085) (lf 9395552268) (lf 1155085) (lf 1155085)) (lf 12819325107) (lf 138554908508340) (lf 9372026940224896368670)) (node (node (lf 17044108140563) (lf 573462) (lf 17044108140563) (lf 17044108140563)) (lf 14027399305) (lf 3293455) (lf 9150512902146787754038)) (node (node (lf 22542605918217) (lf 115460666966066) (lf 22542605918217) (lf 22542605918217)) (lf 16443416787) (lf 3293523) (lf 1157522970298957838)) (node (lf 16174686381) (lf 8523603999) (lf 9297978747454954586128) (lf 141299190120498)))) (node (node (node (node (lf 2483101701) (lf 141303619682374) (lf 2483101701) (lf 2483101701)) (lf 134702322573477) (lf 2105565) (lf 9371765728147973521432)) (node (node (lf 25840603750411) (lf 9529638926) (lf 25840603750411) (lf 25840603750411)) (lf 8523341883) (lf 139105067032763) (lf 9298122875837170237480)) (node (node (lf 1286173) (lf 90167336026148) (lf 1286173) (lf 1286173)) (lf 990906280989769868) (lf 3260711) (lf 9372081006510169096264)) (node (node (lf 33538124898341) (lf 115462277578826) (lf 33538124898341) (lf 33538124898341)) (lf 5973385289) (lf 3506545) (lf 141301337702422))) (node (node (node (lf 4764917767) (lf 141303619698804) (lf 4764917767) (lf 4764917767)) (lf 104465954169010) (lf 16107798700) (lf 7600878299267658596380)) (node (node (lf 927837190414786694) (lf 111060204470286) (lf 927837190414786694) (lf 927837190414786694)) (lf 17114325151) (lf 115457138711704186097745982) (lf 9371783754641110941742)) (node (node (lf 270367) (lf 16375513126) (lf 270367) (lf 270367)) (lf 122059683872910) (lf 3424567) (lf 9372026973210245202010)) (node (node (lf 12684992653) (lf 111058593857606) (lf 12684992653) (lf 12684992653)) (lf 12765696389844770185298) (lf 3391869) (lf 17247551526))) (node (node (node (lf 6198790635083801870468) (lf 134149546344456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16711622837) (lf 68727597867061) (lf 7895963155152276619294)) (node (node (lf 5570453523) (lf 90162503909398) (lf 5570453523) (lf 5570453523)) (lf 2105529) (lf 3293443) (lf 9372026949020989390894)) (node (node (lf 3557072901) (lf 11409408042) (lf 3557072901) (lf 3557072901)) (lf 1522263958689046546) (lf 3457353) (lf 801729253753634828)) (node (lf 1450033) (lf 8389369885) (lf 7600761199080276983824) (lf 141298653249578))) (node (node (node (lf 42332338626565) (lf 97865930522636) (lf 42332338626565) (lf 42332338626565)) (lf 138001260109995) (lf 66528440148023) (lf 9371729708147047514152)) (node (node (lf 47830836371475) (lf 16375513110) (lf 47830836371475) (lf 47830836371475)) (lf 50033081278475) (lf 3211543) (lf 9298113876334496874550)) (node (node (lf 101716168319113) (lf 137450899849266) (lf 101716168319113) (lf 101716168319113)) (lf 1761367) (lf 3359067) (lf 909815644944941070)) (node (lf 32439284424723) (lf 14967070879) (lf 9298086833846011674640) (lf 1157559256599134258)))) (node (node (node (node (lf 11074084997) (lf 111061479833674) (lf 11074084997) (lf 11074084997)) (lf 12685058213) (lf 1777825) (lf 6715326497336932417564)) (node (node (lf 81605370723237347941498886) (lf 738668411596603406) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 4228243487) (lf 138555311210682) (lf 9372080988917983051816)) (node (node (lf 1286285) (lf 9224317882944665042980) (lf 1286285) (lf 1286285)) (lf 61028197556295) (lf 3195179) (lf 9372026966613175435342)) (node (node (lf 11879686315) (lf 137452510462026) (lf 11879686315) (lf 11879686315)) (lf 8120901657) (lf 3277175) (lf 17247944726))) (node (node (node (lf 1122313) (lf 74769341005832) (lf 1122313) (lf 1122313)) (lf 12752183474) (lf 62129856700463) (lf 9371765730346996776988)) (node (node (lf 82209907429036952849072140) (lf 9530425358) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96718788214909369626001440) (lf 2105473) (lf 8043708253324154880046)) (node (node (lf 1319071) (lf 111058593857574) (lf 1319071) (lf 1319071)) (lf 7583965263) (lf 3350935) (lf 17247879201)) (node (node (lf 34637770743847) (lf 137447141654598) (lf 34637770743847) (lf 34637770743847)) (lf 138003676356811) (lf 3359103) (lf 141301337702438))) (node (node (node (lf 7379454317793767399558) (lf 78074720927756) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 34638576115755) (lf 8389566549) (lf 7822239229252087496734)) (node (node (lf 14295670937) (lf 311318) (lf 14295670937) (lf 14295670937)) (lf 9445588753034933305504) (lf 3416479) (lf 9371846808334429126708)) (node (node (lf 98967590576260) (lf 909820588183830570) (lf 98967590576260) (lf 98967590576260)) (lf 119861130461395) (lf 3244363) (lf 945844441829752844)) (node (lf 3288670225) (lf 1826911) (lf 6346391609265000529936) (lf 1157540564364312618))) (node (node (node (lf 42333143932933) (lf 115458116829196) (lf 42333143932933) (lf 42333143932933)) (lf 4094124085) (lf 113643749955258445950812216) (lf 9297978760649094119464)) (node (node (lf 1253401) (lf 115456640434198) (lf 1253401) (lf 1253401)) (lf 120410416455883) (lf 3424537) (lf 9150548930943806783542)) (node (node (lf 828759099802157192) (lf 909824988646293554) (lf 828759099802157192) (lf 828759099802157192)) (lf 47834326425623) (lf 3473761) (lf 88520216461326)) (node (lf 1378133375436873746) (lf 17114587343) (lf 9372026932528314974224) (lf 13557309514))))))
set_option maxRecDepth 524288 in
private def p17867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13f40288619073e092c0804051898e133402886e101be1e6c10c82d701be1e6c164823900aa27dc280405189fa131c26684cb0e72151430c824707320e74395871305b60b5c16882c914be03740288010848f131c26684cb0e72091c264873b08ae1b722a3c73108ee01522a2c24702720e7c0804501898e132c2668739083a10443cf838b100d01362a282be8097132c266842105ba0b6c067804d009610b208ec4c7099a132439d811d07ae151a08ec4c70996133439c85010c32092c1cf84bf0b56120c22885c1023916ae26384cd0a02186409d806f09921cec2d585a48c031cac07286e08b831334263841d08220b5c164838f047a1cc407a8054823b131c26584cd0e72140430c824b073e04ec03784c90e761e6c080845508ae13f439586e109be0394282811d0c9d16ae26f8505023a151e08f864e81bf132426384cd0e76132c39c845508ae1cac06f86e08a6b07143e145338b8214d2280c2db05ae0b441648a5f003613342658a950021138e40b879b099a131c20e841110520e2423fc37f0e6111c6125847f020616ac2c08500850b1edc3eb81c31029083e26684cb0992131c25f8421083a0b6c16b82c908e20bcc2168a970a66068c2198159039e2a2c35d820f0e72180437186d9068204f40f182850896164c271854714d608f402a420f883a108417986bb05920b6c0e784c7073a083c35086178fa620140e187b2841f12fc22b82470c2e083a35dc2c905b6073c26584c70e2a1b7c35d84570fca1f140e18830823b0a1c08e45f18be21fda54bc4cd099210d2278c4e309e115e62738578952b0144027842c8a1313a4284812a95231634538c5c10a11166e23e85290b5a166a4fdc357141207ea41bc51713ea07ea238c41d08420bcc26684cb099210b4538853281b7008400840d98996132406d80d908e1201e23b87308e13132c26484c70e7a11dc39a46e78ff227ec3e4453385b60b5c0bf420f88ae0a1410784830a6616e42d246dd897e16942414681844200940af461783e617c616b82c90f8a20dc11b85b7845a01522c7c5050b7213f208dc13907ae0a1c25385bd09ca141c08d455789c6164a28ec5950aad138602580108577139c28e4055898e132c38484c9083a105c403805507320e7c37c861706ea037c2354055900e132426384cb0e121c2c20e841700aa114422a83750df1015626384cb0e12133438384c90e1612fc21082dd05b6138431f813907ae0a1c54784a70576092412585b70b7a1a0430b84df09ca163c283844b023a0d041a2806f0dce17c402a80d089c313342648433086a131c26587090e0e12fc54884830b4a169c2d584df09c213942db85910a021b7430b813b020600fc54585f11527078c1a2844a8dbb1324263870b097e036c06c86f90dba0f5414284a69523092c123861701b21b72547c28707ae120c25385a5151b16e42db4a8b88420b7416d808501a1201e26384cb0e12132438589f708a6201a544c3ab06ee0d92543c1e108952a161eb82871507046428384e50b7a129a540c279041129fe03582f894fb207418f88349417035c5054a7b86b615b6006856d0b0e135253cc4c9098e29de1e4849a94eb08ac5004a7387660d62538c22108d529be26684c9086529b626383ff084929ae14c8241057d05660f5815886970d2c1794a6990ea07044374a61881229841b44a67855a08f2532c3dd062d150e2a182be94c709840ff46718d020a84338415982b205fa01ec03d002129862be85738b7215ca2dfc5c10b7d13de2d684f694bf050c52a841d05bd297614682228f4f1e9c3d482de94b7161c2914a59874e295252bc21501cd29560a1810889d713ac2d6855c89bb13740b24a239446144a529c55f0ad5294600a887494930a1c5244a4f81421454526c59d09d9292e13b81908973130425c4a4989860f5c15f811d0a8616e42824a47857e164c2ca8546948b15ac2d7c59d0b5d15d62e08574948716342b3c5c10acd27964f289ea948327c428f4a3f8a2e13e62c384f8947b15ec2a84a3b85fa28e64f2818889bb146c1ad84dd0ae128de03481c1031128d601d80b4946713742934a318a4a136600684d789b2135a4eec9dd05c528be26e851a945b146c17384dd0aa528ae2d684ea940328040b44a2982d6059a268c2e30a9613442ae82fc944f0d6c512c2e70a96288e2d685688abf16742af4a21845a07fa376c441087a1bb250fc4cb0992287c1ad835906ce11a441b837d102d287e26584c90ade136429781ff03fa08b4105846b106d2876116837d1415286e22b8455143307f45048358942f15ec2b74a158b0e15b2509c2ff0865284626684cb098e1c24381843b0ddd283e01c8166941b070c0c24a0b86b607fc504c56f0af614ba503c031038e05a2502c833063e206a501c1671403144c268852903fd27fe29485ad006a144c0b349fd939e14a24fdc22b0f3d27e60d4831693ef132c264836f08d127d62c3852c93e700342af84d38b3a134a05bc0c3007602da4f8c9cf02c927be0c9843493db11e436c49eb80da0bea4f4c4770e41279e2b182fc93cb14942b1c57b0ac5278e18f89e185fa277e17389dd93ae15724edc03b00212766292818893af16b42a545218b3a14824eac03913a705a44e8c51f139f16b428949cd863e0b9a4e5c03902d1272641381c30f7d271e1a081e10891) (ReplayFast.packedGroup 6 0x13e0de80dd0fc61fa43f384af0fae131c16d82d705a20b240e787a7007211c42588225022e1f7c1be804e89630154118878a88e31074208838e850b20b41bf879e809f013c368847d087e1684124ca3d05cd06fe2bd856f06b5037616482d7047a0b6c16481cf049206f426684c9098e1074208820909ce0e3c0df80dd073e206c3e4879f0072045c41680d506fe1b4436586cf087612245134117878e0d9206ec411083a0e3c26584c9098e138c1428471038612bc3c380dd14de00dc1c182e70e361ccc2a582ff0b5a0d942b489c908a603543e2811706ad06fe208841d071e133426484bf0e7e20543e1883300721e641cf8383046206fc02a86fd0e0212c424486fb078e0434413866101aa0d6c09585690a1e16b42c0854b0a26165c17289c702cd139e20e841109ce20e41c7839e894b0b2416b82370ef61da43c0876f090712bc2db44499436287a124c1bd05a20b2413e82db039e129422482d7046e141c12487f904c213fc27a4249883a1044257839f0492120a283c2c905ae08dc27181c3095e1eac02a822f0f0d1296273841d08220b5c164823710720e7c1c383c70949112641a82d7059208dc419841d08220e3c22445058a4e125429f85b28a070b9c280c00d0a9616b426744ff899a132426386b70d6a122450986ae89eb133426584c70d5a1adc35986b10d4611d421d883289e71b9c11682310f1906f60de87e705b60b2416b82d10f4e1f8c3ed8421083a10443eb832f063e1e2c1c7823d04620e0c37541bd837a20843dd81c305b60b240e7882309db107420882d705920e3c11e839e89d301b426484c70d8a1b0c24584891475139e41a81c30f95137e257844488ef29f43fd881d083a10441c787a1070608bc375439f8996131c1cf444989ce205218dc71b087a1c620dec4cb098e108420e841105b60b5c16481cf09be0cbc1c7823d037a0c6c1cfc39f089211d423986a88893131c265839f00aa11dc368431b85ae0b2411e8411083a0e3c26484c7140a1e7c35286c50d861af4373848901f2123435f810d0cb906f616b82c9047a104420e838f098e138c14284e9091a06f40e18471095e1e1c1c1871a837b133426484bf0e7e1f0c3cc81bd037e08c41c180550dfa1c0437584b109120c6c37d8449021a1634284866089d3131c16882c904fa139c0e18471095e1eac130870c89cf1f0c3fa8799045a09841c186e489cb16b42c144e39066070c3e444df8996131c2108411106a1f2c41c81c3065e207453e80390d821b1423a847309a728b40b444a5883a10441c78364891b0b5c164823d0411120e26380dd0da6123435b447f93ca061a238c441087e013a22bc4cb098e0374229872080c3028400684d309d9017e030800f00bd105e2628a86876f0fd425e43b587f60e1a1cfc6ab13da1b321cec9d103050e66262844885e70a1c252424b88060adc25e424782520edc2bc8510841f00940ae410986de0d8a06ec20f01ba040601d810081bb131c264842105b60b7406e80d10c0604f4265873d083a0b5c084861b04960e7c12385a909fe0e7438b80430205091e26384c908420b6c16e80dd01a2180c02784bf0b222a4a06ec021048e132426384cd09960b74210841d08220b6c16b82f30212186c216817f0342057c10a838f01b9091e26384c905b60b240e786170db5083e26384c908420b6c16e820f048d0cc627a85490ab5083e107810084930f1c1c3420f8992131c20882c908420b6c025820f0c05091e067860308220b24107c33503a613242638723009e1b6c21f84c9098e1c8c36d80950ef504762cb858109e5037e16e842105b6034401d80cc81bb132426380df01ba1c2a08cc1391509037626484c70e12037439a411786ce11a206ec0f50f3d0366273851080a30924523844a809f131c26584cd0e72013c32780dd022e036430c813b00a200fc25f839f08e2107420882d7059208f41c78546822f014406e811d05ba131c266842108220b6c1648117007603343be85f109c604d42ff866f0126024438f86d7039a0cc413a83c70229045e0288101803a004206ec4c7099a013c32784c90e76132c39c845508ae1802028c4c7099a1324107873a809f29bc26384cb099a1ce4210811d009e132439d805108aa29943954051898e132c266873905b60b2416882d700a2297c30c824b073e132439d84bf151d014626384cd007e037430c84c90e760f5c14384cb0e720e7c02840dd8992131c266873b050e0f5c09c84bf01b9014609c824b0206163c08c404f898e132c266873902021cac1cc84c90e761154028828707ae04e408b84bf003a046400880e90a0a013c26f869d0b4a09242414101899a131c0808737078e132439d828707ae04e425f841d082e0dd42288a8280a3131c266805102021cdc1e38247073b10741a58a6e848f131c26682db05920b4416b8a5f0c32108416e811d01a217fc20e84110e26010c3a6838908fe1d22080c4cd098e091c20883e10e3e0b2416e83e30cde04d4264873b015e0402123c2f50992131c266873b050e0f5c09c81190a06141c27484e50aee16f41da83530992131c266873b050e0f5c2658739097e107420b84a708a211541ba872a8203004400e820e81bf0b5c164823481bb037c5414051899a131c264873b050e014426f83d70a0a04e408c4051898e133409c84cb0e72)) (q (ReplayFast.packedGroup 6 0x7fc19b8186857f150415f437983fe062419bca5b0a590cce061808a85b70df41d982db000e002416ec2fd14a60d6a16dc37d07660b6c0058a2685b70df41d989e085af035c50e41d5866e103c19941d183a20b140ea42d181ae0d5a164c345081215fc2ca85931525089e01989e0841b06a40c741cd89aa003208bc9d70a510156527816880a315ec277404f87060b9a025c39f00960734028404b844e013c047842108220cd41bc804f011e0b2416d81d3032210442108335073e089c16e835504f6120c0198055026a012a02ac04f011e0b2416d81d3022e05ac26484c706f61f2441188390d8a1b0c0b2806b0912014e28d82fd0a7e1592025c04f00660b241cf82d7046e023c16d81d3022e05ac26684cb098e0b74210820d00aa0b9c2a8857b0a32012c0bd80cf00a5012e164839f05ae08dc027808f05b6074c106811702d6133426584c702fe012c029c41d05a211d437681670f85012e08b804f011e012c02980108893198404985ec873f013c23b84110842023c19a822706aa0e7c26484c708a50dee1bd87c8883b199404885f885a3198c04885f480ab132c26382d113d20152168c47308f21bba0e6ca79044d0146027851108221084047833505b60b240e682270992131c16b82d104fa0d5402886c50d861ab42458839046e083208bc117044e013c04784c9098e1084208833506aa29dc1cfc4110842013c047833505b60b240e6851100a20e7c411883909d21f9a1cfc4110842013c047833505ae0b2411e820c822f013c04782db0592074c08b87c9073e045c113804f011e133426584c9098e1084208803114f20cd41aa80510d8a1b0c216881b1072208c174848900d613421cfc1170f92045c027837b838e20ca08bc117044e013c047842108220b5c16484ed046e0cd4106837980a20d561e38304841b1a9426584c70d8a11d436041178322089c027808f0842104419a84ed022e1f0c22a827b0f9612bc22b89f70f89045e16482d7046e132c266842d05d20974113804f099200c453c81c709061fd4116811706ee0b942a585ad0a5207e4105846b041e20c410687a4822f015411384110842013c04783350996045c02886eb08e61bba18dc2e708f6153c150c5870b3d09162c385b0844f0d54027808f0996131c25f8421083a104416d82d705920e1c11b833503a60a84288839f10361f243fc882d10660c9435e86a50d8a1b041bc837b044e08a41228481090e169c25a85a90b890a86027808f05920b6c0e9841108420cd41aa82d7046e10741c384cb0992131c0c8825d0a0e120c18d82a109ae13cc19281c7073e1b1436086c30ff220b424480d70891141e027808f05920b6c0e984f584f6064218dc08f05920b6c0e9841108420cd420e838709060a84192831a89e72074279883889af14243e444558f6e0c943e1405189ea014440a4355809e023c26484c70842107420882db05920e1c1aa881b0f9220b423b81cd066a20cc192831b06f20914229c27909390916264804f0fce070436184cb0d82131c36284bf1072122c24486ad146e1afc085851f0c5a16b42898a0708a609145474355883a10441c3804f011e133426482db059211dc0e68511073e08941aa84d70a0e14240348a070a2616b428f89ef03090d561cf822508221084027808f066a133426584c9098e1af436586d10d9e1b3421d87c3102a209c018816906421464410857b060a15bc1d5835506ce115423488308a2314440e081c70fc5144629a87a88a131edc1be87be8a0f1f7c1be87d689ff0b9c4eb851e89eb0c8c192880e89e70df441744ed84ea064226bc81506fa209a028c3211041013e02784c9098e014413d849c80a3013c23b805089630b9c221848d0a99129625882e681bf037c2a6448d8b3a161223bc275091910f64f982fc850b05a406ec00d09ae1462028c4a5009e1334264841d08220b5c1648237090601441c382a101ba0a1402a87010dfa11dc257843b087a1f2c269c03909a511de16482d7046e0154241841d08220e1c15088390f921fe4416803901ae13cc02a80d7099a132c26481bb087a0644382870304ba122422442a185920b5c11b84c9106a1f0c41987f5104e08b41be80550e02122c2448a0a80a3120c16482d7046e108420e841100a206ec1c780dd022e015419784ed054212bc23b882485430b2416b823701ba015426488350f861fd43cc82a10072034c38084f389162802276c2c905ae08dc06e8055099220e441987c90ff21e7c411803901a60c7c276848b0de1120e16482d7046e205440e881b0f6e120c3f744b18a9a11c625780df8b3a1614222405185920b5c11b8421083a104416d818d03220e3c06e811706ca0cbc086810b017202ec06f803b034205fc028847105422052238c42108220cbc02a84cd14221bb42398470854320cc1c1879880a3015426684cb099212fc38086eb0d521bfc37e86610c7619f419f82a103b604dc1438050850b12c414244ed899a13b218dc4cd098e0c6c35e44ed94021bb402a44a5894a1e0a273c1bb1401138e0cc818689630df41c18796837b0dfc01b8502809f013c26384c9093a126c1d581bd04f20b6c16481cf099a108420882d7046e0f2c19780dd00aa1bb427684718d4a281441141bd84ba1f0c4198a7904f2209c3fa822d14160e043cc40dd89e61e1c373822f0f55) (ReplayFast.packedGroup 6 0x51409f83ab0472163c05c81bb008508e62aa8353083e104c16a8145027e0b1c172806300d21d943aa86d10eae0e2c11c8751070208bc22442e58aaa04fc0a083ab0e9e1dfc032876b0da21db4087825d0ece0b5c375404389ba1c0c16382d5047a0d4c20f8413070e002c003804306b615a44eb89cf05ca1f1c3b2879d0bca05a2172c1450286001c17285110e86011402385d28a23051400385110ea61d142f280450bd9137616382d5047a0d4c20f8413070e05140a0875b10321e443da8381046218ea021c353083e104c1c3800b000e010c40c87910f6a0e0426e4043858e0b5411e81450016001c381835b0ad2275c27b89cf02ca1d4c3c287450bca0b942f6804301f51c0e1be837f0f3917960a2813f0282050c2f246eb8eb6018c3ba460b86fe08ac50545e58c1601c42f2458f828a04fc51a45558e061c2c2c78555078e204436887f310560b5416387bd046e08b4415841f082605140a083870f2a0e0c31dc5ed00e218ea224c4490dd51c0e2c787030e17163c38d80650e16155616a82cf05b20b1c1e385548e1705140a083110e16022238dc58f078e1f7238ac71500da01ac3b547158fb201a43bb458f8ffe1c54035841f0826108c20c858e8e2f008404447138f9e01b43ff470d8e261c3238ac715028a04fc38b80b48e2b1c540a2813f05b20b1c38b8719839e02e238bc41308460cba38ac141027e043c12e800f0826051421186d10e32019c38b825d028a05040dd818b010e1c5238cc413028a04fc211800b000e1ee43c987f1045628040dd8717865e02e238ac00b000e1d443a98a750ead1c4e03680650eb91c363aa80670fb11c2e01087588e130fbc151812a8e07051418886dc80bf0cdc0ff4041828a050c0b5804100be1d02380c023036a057a37fc215041d17962f280f10ba51bf601983210a050e460f1834507310e361c8840d071906b60d981ad05bd06ae0d581b105bd1bee254849c8ddf0dfc1ab46ed86920cd61f983348117008c18881b501151b9e37386ed06460c944bc46ed92fe0c844bd46e7916622bc18f88b08dcb007c371c17b0b83068c0ad41a1804606842e086e302be0a240f382de84a7057c129815a82ef007c0bb815c8dc7068401185c104a6057a370c3b306b51b7e25684a084d70c8c17e41a7834e09ac0c746dd8352008404546db849e1b4a36cc3fd026913ae17e84eb01411b5e15481348da707ac14582de8da304fc0a08275021d1b3601281410286295a365c68106e91b06034800c8d7f04fc0a0810e8d770dfc513447381fa0b9c23985528d6f0e841fcc3f908491ad61e283028d6708ac06986b181ba059a357c02101cd1ab60c682a7031d1aae1ed83dd06c51a96046808903da033a351c36d0ab303b4074825514a9012e0258558897f012c25f44cd80961332212c04b08490b7e02582de833f067c0c646a188f21112331c03305c519861d583190609187e1d583048307135c0c1461b8b2a0e6230cc2a30895182e31280f10c15181e30f80f30c0d185e1e4811080b3030c02c460384f6063a300c22b006a28022ffc5af09250cce00d83328bf3047c04645f580d2027a2f8c021023e03b22e3c127037602ea29ac535014117060d0802302b516f611684d28b7301b451c859c8b6f01b451d45b181ae2862293c06d0a4d16b613d820c8a9305ac2a445278a4e0be2282c505031116ae1e583048b53071c01881648b4f06a40c645a5951a10822cfc9e70a49167603682f88b2b155c2e3459386220c022c8c0650309163e3b887730849161e0158035108116161e483628b07045c0fd458182b605740c9820b047d152e06b854a8a872a342a1457f9462061a2bec3c9021115ee10a82068af30ddc2bbc3c906c915be11780d303fd135e0c984d68ab708840ae4559851a079416f45558ec21d7c16f4551946206122a5c22d03f51526105815c8a8f0a8428b4545806a059a298c0d5070208c4298454186fa13ca29fc2170409149e29385648a7b28cc2c5451d863e013a19bc9f503990ac624f849d05620eda11fc187066e07f211dc23f058608ea123c3e3048d1026176851d081114e60628086897f047c01084b5022203a4076826d04e604fc25f453784f212d229ac0510a4914c601a80fc8a5b08c401a81688a4f28cc0c2451b838a0612289c02d107d144611881688a1f047c087450988ee14f2283c1c1006205a227dc9d3030913ce01c82e489df14840c244e984ba089410444db8382061226bc16b02b51356019832113be0be2268c4d90a5e07ea266c26d0999133e1a780ce899b09cc16f44cb855e04d2264c3ab0969131e10c84b6809b076c02644bf84aa0b7a25ec20b0326057a25bc279040d129e01984a6896b047c08944a786420b9a123c137048d013e01b804e8497131c12544a382722922179c4c305e5122e26084b48897130425b40bf827a02fa09dc4c50895040e09d81028913130c25344838986128a240c5810ab111de2c0850e801b14fc00644758a7e14c2239c53f09f5115e2d4855488ab16a429b44538b7214e2204c57f081110862be8408801b136c006441d899e0032094c137025104ae09b812a818304f4060412d826e04b220bc341082d0ede26383b688231314549434b874a0d2a0acc25302b103460a280d0819f051406740cd828a033209ac13f02690e7e26384bc86f7))) (q (q (ReplayFast.packedGroup 6 0xb1c19781cf047206d402087d90fc21e9c3b587550f12071c31685e700f61352020c43b036a104c211832f04721c5416c82c7039e064c0a28141080e112c02088130f821de43b1832103821852020c44b05b20b1c0e7814502821e2402087670e9e070c30ac62d00f6179a020c2d9058e073c0a2814102861f140c2862d0c2a179c28f807b13ae273c3a9875b0d6e01041748662880f104c211832f027e050c40687b9103e1ddc19281c70c2a197420380ef0f25112e22587750bda204a26ac2d9058e073c2098423065e13543ec4407827e050c40687b90eee0c940e387370c2a197420380f10f251f1616a82cf05b20b1c0e281c70f4d1e2618f83230ee9167e2cf8184887710ec16c82cf00e606e221dc193060e04fc0a08111021e0eac12e843a8ecb108c20c89f88e8704fc0a081108da7070435b452781a61d9226ac4d510261dd42f687d489ab0b5409f82cf05b20b1c0a1844b0fc21e9c3b587890646071c26a861501e61972225c44b0ef21d9c0e1831f0a4d112e19085ed0a4e07043e0443b8f9e11fc3ff44078006000427d4405804a083c369815e85d70e8c1d38360857b0b8417542b9880e0af415c84050876112a00dc01b00211d0600f815a842f085c3e2450980621d0a072c20106c60394089427783860592126c24d04ee1424525415382a607f2385c15f02b6082c0b5874087431c2c1d0453b8aae14ea3e3c10f055e08223e2c2ff040d0fe60448349014e1a921d0c3a107f11f0e1ec83a107e21092154c2a904f9123e1d9848e8f7f09f415481108f6b255c0e389248f17018c3c541e583ca1ed23dec17b0dfd1eee08f808c8edf1464297876f02d11ede2a985710cc1089e0358226896300cc258456d81ae15b2164c13d0591046e261811a83b70cfc0ed40598076016202dc01b018600ec02d47b5822a0acc0e947b3815e04523d5c25504451ea61d581148f4b070403482848f4307041bc46018382180224dc4a909351e36115878c8ecb00d43b2479f82f6083a21cc4a908711e7611685068f37109c4a64799895210d23cbc1a30c0515a6254846a8a970df41ce83570ad215c44e784750982152a38cc22b03f607fc260c20b03ea05740b58a0e873b0df438c8a2083070e7410581fd0a5214ac4e78521030605921cec15d02be05ac0c9839d02c9124626084c309211c6e1d9831f0e351e560bd83988f23151c3554505895e14123c6c7010732082c0b589ff03f51e2e06e8a068ed312a43b484dc88df12a42374787845a281a3abc3b30d561d5c1ad4785819e05d41cc405f806a08ac02f4783838a06223a8c03504561d423c0c06d04c2017a3a8c2610ea11dfe03682fc89df070c277477d845608bc4a0477b8ef6073239bc0690e6d15262a4854a8ef713e407e477385421aaa2e5c06d00d6228225cc4b9025a036606c85ca8edf1bac0ff44d78386061426b81648edb08c40b3476989360aac1cf4285806a08ac142473780621cda3b2c22b09a1139e2d384e704190c5618983148667064c1994761879618ea3afc3cb06051cde26c87368ebb030c04444e784ba139a3abca170b411d460e18a008e9b1bac0b44749845e1aaa113c321044d1d162d1847a86670c1c1994599881a04d215dc9dd05f105c60b882bb0b311d0e03184d88e8320dc0b3473f870608bc239473d8456272a39cc1bb02c91cde29284da8963071419284b08e6b28fc2984733944a0d5a2cdc22f0b3509de13b818e8aa300d42a846ef86fe00dc1734551838615422b6c0370ada1bba398c37d05cd0c5618a8424899f047c074408d810e133c046472384aa0e8c52a472182820514043471f81aa1c6e1bf8037144d1c6650483568a130ab4025412580420c54092808c87f30c1428483f88e2f0acc09a471382860504073470d83d2033a0dbc1b7035e0b7a377c0d50ddd1c2e1ec83dd06050176082805c8d6b0fc41c7466185ce19841ad43c5878a1ad417283048e0709d410346fd80da061a375c25d0376064236dc0e714b203b2224c56d06b10e6e06b844882070e6c08142c9898a0b22359c06b0df91446034851089fb00d43594473806e11ca0d0c2a70341135603584d486d3078c27e41db83b60da223fc06d08fd016600d80588233130c08c45f9804217e235bc03902c90bce1eb82f28ae70c940e384d289fb0d1405f811d0d6d0e6601181b502b50da621f83988207040c1b4857309f91aee1eb84888d6f078c1cc46ab895e11f231dc3110605186e10c82068c3305ec0ad460786fa16f22f6c323038a149a225c61b089517961f78618857f0afc29982328ba714d401c855305c5099e133820689b701a426d458f838a110a2b5c1ed01a115561d383748a6b00e400645118a6a0622284c303068e0c1226ec4a9093d1126295856b03fa0d64105836701d907260e581c905bd0e2e103824d04110bfe152815f0db60572172c3470d560d9435b836284cb006c4ed412b86b229142494071852a0994284812a808710640a0813f082615541a98043079a01c4386827b021d01c62d687128087010c03883190aaa002c00383ab0d761e3a038c04305fe01c4039c14502821c5a038c7b500860bfc2aa82d5028a04fc0a082c702860eac172875b0da21fb4087825d046a1e441158a0b0c0e01cc03885ea85cb1f54032875a8473051409f82d9058e1c62021c5930aaa) (ReplayFast.packedGroup 6 0xa6e14d868f0cf6195407c8620853718ac24585c30b922a3423b84830d2e19fc32c843b0d1603e414d462b8d321a7c346869d0c560e4c26183d7867e0f5a310c6930caa19cc14f8686812318842eb80910c59198e1c984e08c270e5c1eb448387aa120a270c4c307aa10845468482897704f41ca8612889f102c1ed876883b703e40ed444d856a012a1d4c1b7062d05c6121816102e107be25481ef027e02cc24f849d09760eec22683a8821b12a424e810d093510e61ed83f1016910d621c84a9086a0d34234844f090a1da41ed80b4889f12a421a846908de095c22783c3042f126c26e84bb042d0d061e180b483bb07741a0813a89730ef405a420784ea13b425c818e81d303a41b040eb8432081c26280eb0211020e06a8082841b008c1cc84e10115050610681410b4d196e01c861c8ca3070426d8031148118d6016801509b1187613b89d108c5186611681668c2b0e0c118857285670c942d481c70a2a123422140e381c609ec27a8011022a02b415986d889130f54244461386861082211c6390c9211e4325429f853e108a157c2af01650f9e1f283e70d191846338829d053219da307c2a309150e26207841b071105162bd8215028a0812306c0d50e35182608f86ae81d70d7408580ea8c0b0b0c165821104f9160e1fe86d681570d24055435786fa0d5a22ec21904090c6e06b837d06360b9c399845d0b0517ae10c8207040a097411282ce8bc30eac11345df854a0abc08745d5800a000c2e7c261047d09ae035826a88a7114c13145cd87e60d1c05a45c181aa10722c8c0690f0515be1908662822f013c08b856e8ab710041aa40ab81561c32231c1c30b21080610082b083cf00942ad41a3834617040c7818d02be094c0f384628b8f01442fa45a583260cba1fcc1110dae044a071c585079209ec0718112801f003c1fc459b818e0222074c72301d10fe608f83f88ad7047c04342d586ca0b541b1453f809e0e0c2a782a10e9106f606a81bc8973081c1c5804a849b2a04126870281e70f9c0794233848605841194171882e01140b8442387de027422084b883b7076c04e829f08450ca619f843f03b6290c194429b85360fb40964391884e25f21a2c22d09a104761c8811d06890106020853e8a63167403689f2898b0dbc1b04493850e1aea1ebc13907ae169417943c5932a09844a843a9890a02d212dc25b0752295207ac34f00fd03ce23c848a81e303d4078861101f2183a078c0f101e619f207ac6570c1a03d4328404d898a01321a2c3450789118e14482a701650d6606b89f5142a09140fe835908c6124a280c3cb04f6127a27dc31f038616da26ac06d09f513362cd856e884b172423b870888472a4409640d984be0fbc130812901b2122a20fc37f11f1106621388d4880f05bc00b844a880b066400c8a310b210f160f180c087430f2454080e5096d0d4e036806510e10c5601a8169147e03f217fc27504110b96116816913fa07e216fc03103821442073c0d701ce03a4105836713f50b6651686b6842f0a2405940418082085a16ac04107410936020824c858f01043e14239808210120e7c0410629072602083c4836f01040db41ab808206aa0d6c0410359068602081c8828b010417f414380820b920a0c0410341012e020804a827f010426640ef808229b205ac041084902ce02082de812714c42e3852c80ff02142b5407d80d60c8401985010cc501ce1908a7e80870ecc17d404180fe010c3ac80730622010c3ac802100e6010402187210eb1010e021880100e6108c20c806f0c2a0c5a021c043027e0504087825d00f9010e3c780d5027e050400981110086024c3b8802f14f60e044054093801e004c3c780d5028a04fc05a87fd063206f2020c765008101f61a9841f028210640a1871301d2082c1b383750b6208643f5407b86fe140a03ac01f0c3101ce03980750da21f3a03cc37f14f501ce03c80730eb101e60c0823900ea051409f8065058e01f402087ff00f21dc43a183ab00f6024c01380b5080e02ca03dc78f028a050c36687a3033201ec07785cd0b9d024e0a2813f001a17442b281bb05fa0c6405c4083870229ea03cc18100fa010403a82c7047201e403d819909a901ee0a2813f0282196c30e807b0bbd01e604182d900f1020e3c7802f00ca05140a08143013a024c2e882d501de020c2e7407d8f1e01d411c807d0ee200bc0e782c700ca174416cc1c510050b1e00c84d480fb073c032878f0ffa00dc03e803b0f5e1d1c00a85d10386200a0e7c78f01aa1854400407d8302051409f82d9058e073c05940798f1e00bc0328141028606242e885110a3e03bc51585f50b9a01f403c45cd8282050c302807b0c25020e04185cc8ba313644ec4407863206ec2db407980f2182216ac78f028a04fc0a185e101de174211cc25d0d7d08d618c804e80ff04fc0a0840680eb1e3c16a814502820b1c3f580d3046a1ebc11582390d7e097402f801301121d6403f85eb00ea18d203fc145028201fc03b85d4847304fc0a082388e2b06640c24615827e050430a465d86320d5230ac3c70221179e1bf87b689ab1b343d1444b8072037435b443b8cea1a2c04e8658859f0b3c51b42bb863e0aea209c16f02c9101e1d58110866f0cdc0fe432f89b60b3e4e885068473010c08840418876064c20982d5028a0504167842305b2)) (q (ReplayFast.packedGroup 6 0x1cc2194c31909bd0a1e1958286864f0d3c386431d824e1442011c02300210bce0e182f2852b25dc2578970850300c403581c109aa141c16780550502146414a856309b21dfc2ce83e307a204a4123850b01ae114a16ec0d705b90c5e5178a3305550c3e4e781e2861b0c3c18680b4862b0984069860085e708c4179852c862708c40f182f38a8e11f2170c2e10032005442142e190ca005c41d42d9928a22b40e0892c85a3070c4ea8462858f08b43b742bd86fa129a15dc93b076624ca15cc06b09b10ad64e8818681c309e425b83cb01c2044a155ca3709d2141a133c21304cd0a96019832509fe164214fc0d705350a761e8824685370df43db429386ee1782127c3cb0229069601087ba831f0e8c21c40fd869e10e204ec24f14cd026e0d2818e813301a4293409780d207044f8841c805f00bc04b831501fa11cc27c809b0399025e04b855305ce027404c80dd1395025e5178535012e272a143c32d01690a1600b8840827308ac09c411d84ba1b7a076c0ed023a228a076c7b50382071449a40e981d203b20f4c2d1141207a2125c0650809090e0698284846f00c43c540e38792038a119c0670e29085e13787c683df034c3a841e981ae07ea0f1c0350ed907861f7860e83bf00842b541d980d2146a079c29d01e5075e036818483a70f6c2e641b981a61c620b8c0d70a950586069878c827b035c1ce405f81a6017a09dc06d087904e61178938826f0e24163404793ae00b427989cf09ee03ec0238544826707440f486ad03a50136254804c825b10942f2411d9176070c454411b884e258208cc42713690436036859e821700e416c40ef86e20112066c1990cb5030647f822d11d102fe1d589e28177034c06b88fe812b01a43d04091884e26a2026c2b5054e1272022c4a908d211bc12b8435051a07bc254846f08d2095c2198485008a076c24f849d076e0b1421a828d089a073c11084f503710116022804d00ff126c1fd8768809b01142548469090a0fc42c28386808b12a4234846f04ae10d41468433090a113c07781e300fe08cc2288487008a013419c840f061a0c4c3b484990216024404a8423090616ec2ab813f03ae04ec327863d08f2193204ac4a9086611a4242844f01de11bc12b8435051a078c03f804508a20462048c4a9086611a4242844f01de11bc12b8435051a01fc08680b9046610ac09b83070326114405d80950232024204ac943127e229c2f684f51255024605c8091118a26dc4de81c7064618b2048c0b9012a271446883210121025601c809511920c7c03382bb0bae191c31b81390c5902ee08d888f10e6222c4308095838e0c94316404d895211a42378257086a0a342198485089e03bc0f1807f008a08cc214842b026e114424380b507be025405d83f5077e042c18b806f035206dc0d782930182013409680be8183046c261842309060f5405f85bb151a05c42ab84170976176a05dc4a9086611a4242844f08de095c21a80b5042e06bc18b84a9086611a4242844f01de16aa04ac24b07ee126a03fc34f03da01fc04280cd016a02cc099803b0175011623784a908d2095c21a81e3046610a42198485089e03bc21581370182025405a83df00890256254843308d2121422780ef08de10d421581370852095c11981e301820ce42078769021a126405c80950e5e1b54382866d0e7603e423c829e812b07840b0813b0b2e120411b843f012a0474452822102de227a060c70f0de21b0c2fb81390e3901162548469085210cc242844f01de10ac09b813d0e2217f439787290daa0e5c19e804503be025415e8331018104f6254846f08d2095c11984290866121422780ef085604dc09e81618be617ec2f785e905c2058421f893c827b078409e8597090216342b3833f03b208de36386cf0d720e4c02282bc83b30cfc21f8095064e0da417a81d883b7127c1fa849c827b0cfc09d40ef868e1734077849a826f12a42348485026e04f435a849a827b16141da4137895211a421485ab095211bc2348257046610cc21a8451090e04341438339069e08dc2268137027a1a2432b86830d1e1a5c1f682a4827b04f41f283e90ca504f609e86630d161a6c342867508760b84194413d8cf61954339868703b61a4209bc137027a177211bc287067208dc08684a908de11a412b8233086a1144243849d03c6042c30882ab07ce0a6c12184c3057211e431486790c2619ea15cc62b0d250aae34486990d061a3c34b869505720fac152c39709c10a1e11b84a90866113c23484850681090e34f84790cfd08de2548433089e11bc2348257086a126c26e87690556103c1d4410d84960432119c20105620a9411b41e3854e012a0ecc06f062d05c631984790c8504b61c984830b6a16fc53885330aea122c0b881d9026e03e409684e1070a08cc18e86c483b3130c313866f07ae19920b8c4c30de618fc1eb87068273078c0b840bf8906046c2dd86450c621764312864109e202740ec8343017d0136146825701660a4c228804d08ee199c39387250dea192409b84c30926078412182870a850136251824305e6122c32586c90e5a1cac143823308aa04e402642f38b8617145468455046618bc17986c689471be432f86a7053e1ba223bc28d04ae02cc1498451044206e4037808508ee18e408d86f688ef03e412185e30c4619ac33481e30945) (ReplayFast.packedGroup 6 0x23c208dc16f0e7213d208cc3c903b901fe070807f0232046a08ec27b09ea12d40cb850e823700640018001115a25b443b811f12d60c8408d894505b2052c1d581130222097418e411b84f613d425a850f03760eac09384ea823301fc08d801904f22a0408c885e8237038403f811d02360614540419787861c5a0c2c225038200040aa84d4823b09e4540824d023210e208dc001049a254c0e08a81044a121c4c589cb0a3214540288521091a065c4cc41198a6e143c1e184ca81ef17c42aa860880ff03dc08c80e1115a25ac0ea8185023a26041e4857700fe046a08ec031038e076c0ee81d103b2260c06fc57706ee0a9408e80de83b30f5c28f855d03b2130c0c98307086e053422382b283bb09ec27a81e50c05076e1d583c904d6115c4c141d192920f242bb807f0f350616035832103a207040ed8987057a0df42a6810b0a4205340c241db88460df44ba41d183a2252c026811a83a3071c1ff8321009a07444a7837d044e1af41d5807e809b12a413d84f503b61274026839e8237109c4c240f7823203dc54083a104f2078408d843b150209e40f080f7083209340ee837d084e108c46741dd884e22aa08dca8104f2078408c81dd01ef121c5408225023603dc1d08279049a0784100848081ef0c84035803103820aac14084d300aa03dc15c4201864201ac0188a81044a121c03d8281049a2a0413c847703c312a4158411b849a12dc54083a1044a121c10084a9086a046c15582b901aa0a04191843e8233038408c857706ee0e840f080e3128d07864588031090e07044bc88b112fe1b9c0f082e68233038445b80e1023225b2017c231005d07862a68a4d0a4212340cb4119823203840f08996832f0c942c881d90b1e17d42228297032e104429d826283c30384540824d04f20782017c0d506fe00ba0f0c487044a078430d824883c300e419281c7140e15cc28c851506fe0df4028848d11ca01a42c785f500aa1114208859503c10466070896d01c209e430d811889a31cd40f144c3864629fa25dc0bf11750fc618f83f08947038445b429382120a4c26243a38b520e8c28c83770ac60d941d5826a893f109c47b4479945e11d411b43d5883a273c11683d50c31115e1eb855c889b288c0f1414b864207040a5444382aa0544328414b821a1dfc0a5855d139e1b4a214c42905550ffe213897287af071c19089d7139e139425386a1140d0b860ce80b28493109c4e14237845a1d3451041dd884e230a0d3c427133503860e480e081e700c412440e181e60384487414381a61cfa079c0e1079616ac3af8143089a1212070c76101c101ee06a807a81c3069c070810105c1038611b8479034e0ffc07085ab0632242406b848701e6219c0e1860710d103ce18c803900ca174c29a841d09b2140c2c589cf0a4a0dfc18c88dd0386118c2228443139603cc2ca81dc85db04a417684570a19069e11b847907ae16ac18c81a7113a24240e0849311b511e611b890a87ff08dc1ebc331120908de11b85ab07960cc418c83ff00720384080849f094611e406b884b07ae25c2251c427089a220a24fc10106322514423816f11c60dfc19f4479803200e40cc806509b2140c292837f08c623d21ffc87b046e0cc408080e112d625444c7884f01ae070c015824a81c30f2c2d580e104f21ecc0084249864a09241554237846e0ffc06b81a710ed08de19883ff01aa035c11b849f034e22b40d3819911da0df423c88ea893f0ffc06b81a712890ffe2d58319034e0cc41ff823710ee217c534849990c6124e115837f09a50ffe2d58331046e0ffc032843180c622a21ffc319003200e4281837d07fe006423088be87ff006418c80390a060df44ad41a78796069c2d543318ebe180c2188500846f0cc406b887b116a23bc00c822b046e263a198c5ab079625ac0d3c279034e0ffc25041a7950209e4265811480c301a401881c100c106860348330833f069c05981a1033d0b1e163848b942e28f41be86608557146429282aa80b30bc40838058890b109c4d1448386320ce2240c42712cd11e601c832509fe118a225c44b029a1cda23bc42712b10636099818c88e3109c42b446f884e220a234c4271179119600c887a88c3066439b445f806a23ba22ac0350105114e2928277029a283204bc0310e6e053404b444f89b20b1a226c32d060910fe21389ba887b109c4c8443b884e233221cc01910e910d621389b88853158c3bf4425838e137a05fc109017e13121efc06d07660c7c0e1803905fa04341ef855c8847070c18f806d0072108a1ebc16f07ad108e4e6810b0a9a0534277441780da10160e1824286c30d841b180bf86ee02fa1fdc3810dc10fd61d9843c87e3140c544843c87db0c7c4e683eb95121dfa03cc03700f10f9e54484a687c707f42d8852b08be17fa1efc9cf029a09da1ebc1990c390b6e18f82da87ab053c26842f3895e0bca1e8c03903860c7c1748168876f0c7c174c4710a29016e174805a857300c415c43b58ee6153a1d4c015001907a61bf822b03d10e8e19281c702150e7616586da828b00940a24177843605da06fc9cd063e037a1c4c26114050e1e19085b6870b08b411588fc859b0b14166827c86d30a2413e42bb857624c21a1c19905a10cfe1158339807228b45074331838a1742196c49b07fe1da2095c0d708c21194095432b8066)))) (q (q (q (ReplayFast.packedGroup 6 0x8941eb890085db236c1bf890101c20bb221bc90511b62424480837f045607bc0a5891501c2243221ac033064a140a176c2ed1225109646d8909122a07bc48043fd921e0df4489438f863e1dfc2ae89cf09f613a41eb4137826e0e3c1fe811088470e0c118814a883f077c051850e883300cc01b8892880f0a1c18243e986fa1aaa1ebc1c313950f5606a8550873f0e0c1794391805a00dc41e435d864a1092195c32506550d4e192858e861b0a1c1868300847b08f41ea434184c20aca002c0d700090ace01882b285d3098414b40dd84560ba2002c0310f3a001406e4297845600d414b433f898600c42b18232863b11d451785490c3103063be80c111c10c2e46f805711b50bde036806710d90bc61a9892685df01b4033887485db244448a82f311b50ba606980350e16064c26a417382e61d0216fc4af09990b561e382d485b3139c44242b9878e0422159c1c10305001611680048503240400c886e800b004c002800105020cba158c01511010ab648a801710b50a5e1bd828183261c2a13dca51108d098e422801510dd026604c889c8493216c00a8886848f216400a8884848717e40ef834f0f0908f60028001045a05440ab88370c3108de00c88848467146429284d6845313f40b5815d0416149a103ca3309b5080610d820e81d7186c22e80eb04de094411e41f786de17c20e3c323038e0ba43c341f5893e236a0f2c4691139078602f86eb048501ae035806d115107560ea891483bb00940d14055806201520cfc415033d01e606a807883b710e4482413786ba04da02bc14700ad07660be890083ab109c4d841cb88ee24120dfc2ff040e0ab4276419f82461a8a0bec427126d04b606988de821714f411940e786ee1312030c87704ca212a02ec381062604b42684059883a13644e7845280af06fc02c80e3090a05f407381bf00c2016402b805d09ea06ec06b810a82fb06fc21e40e7837e039a02bc4f5039609ec02b819e80bb01640df824d07fd015e00e803b02fa041402e805705e20bbc054810f022a048c1a0405d803a05f402e41bf809a01620cbc31f0c0d042e2138857080e16b4033888280b3018407080590aee0ddc2be81a7032e06fc23b806d03aa05bc00b810b09fa23d20eac57d020211c20dfc57d0879065e070806100b215dc1d081010afa069c1bb8391128a212c0b789710217070c18f810a830b0c64085413b82de005c27e40ff89fa053c293405981fe005c02c813b109e214c213815710ae0114420836703d104ee03080ff0026276a02cc0ff002e061407f801900c2016443b84b7043211ba07fc06101c204ec07f819702de06fc4cb895500da074627e88f2837f05bc01580d7037e07540e8806d09fa0f5447c41d1884e076443e811f004204640e8899a83b305bc066899883ab035c0b7802b131601b426c851904ee263a0dfc953037e21d408f80210232109c4ac81d1808a0dc41b981cf0b3602d20dfc16f00ce13f4471419790a6211c42880d700da213c01c83d510b103fe09d80ff12de12dc10c848481ff03840c2819701fe06fc4a2806d0236101c0e18970837f05bc01584b7150208641128427141e25644e7806d0b8223da07fc0ff12d5065e4b684b70432069a0c2c84b096e0864238416381a623ca08dc0d511cd016608f80590236007408f875c82970c7c0e184d282770404030411b839e04661e18131022103fe25b82190879039e07081a680b705ac02d407f86fa107a03ec06b00c621f2030c07f00c201f408c88b5029222e408f8013000a000444b822b06fe039c07f80fb09f2145c0a88a0e823301f403080998032217a03ec06100fa110c00c80990b5a05244aa409990ea038c43f407d80c2110c03f807d00c2006407080990b5a0384030807d00fe254c19088e306fe054419f409990ea21f427a83210376126203ec0610886018400c89510b5a21ea03dca0f0672146417b81be80c301fc070806100f622dc03e8099117215dc1bb84231175026603680d70a6a109c2b888bd008a0d9c1ab88be80fb018445a407b80f6018445485ad00c201fc27a81bb10be019c121889680f7128c030c07f01c2121c03e807b029602640e080690642046c1218281045201840fb85b90b6e0a7416f4061806204ec030829d0a61026603e807b01c201fc0a581630132034c0a488f281330704034803105721cdc2e8851902320264477416381ae1e94477414b8296035c0a48996829701a401884d90a321e744ce4149823e052203dc07d0b5a038403e814b023e01ec0a4895480f701ac0188951064201ea0a5c5ad12a505261e485770c2e160c25a40bd824e1ea203ec07d038201a403f80bd0486218a08dc1c100d2035c2254119829207d40b140bd80fa0704034803100fe121c230819901ae034c05e81d70a3e149451589cf0ac623bc190807313961dfc050830b0452091a05ec07f01a60384478407d80fe038403e887509ea06ec071887d10fe035c15c851910f61cf4431407d80fe01f406b80d3023202f2071c0e30aed046608c88f2817b25542be847680fb00c403f80e10a1214640a5818509ea046c01880630376142428c852f046e1074515899306421acc03e89cb0486027c0508395045202f41f482ec830b038403f814b0062018c4a883210d660ddc2bb895500f701ec471414b80c6254c27a81bb0486) (ReplayFast.packedGroup 6 0x1dc0b18005134e009417488f280ef00e403280d700ee0204002807711f6001401280dd038626b203bc0771331022e4a98955000a2574471860d12ad02061d9826102560d6411f8561039a020423e40238162008c2c980a70115001600281c9028a0014071816883f714642604169856607ec4b5898b02d2263a0fdc00504be0acc002802503f625b44b8806d046507ee002857706ee00940fd806d046626ac168810111ea21540b082b104510b4607688bb064216f20fdc999133626740e1822d1396145c4fa82a111e211ec069845b03f508ce01c8233147a158c1f642b392a200140128039128a0a742bb837705ce153c2a989f5145e06e4471429d92a60c7c4ab425f86de079c110842b08d900160a2825f000a25ba12fc1dd04bd04fe059813f025e143a12fc14504be00144a2896b007201b40128971063e08cc51e86ef11cd097e0028145128a25ac4ba896d00720df447380d504621edc51783d712e1093e0ae83b502bd01f617a807d0655065e423827b12b600ac20e822d068a273c0cb423b8476091e034806510bd08ee2188874846b23e4123895b080a26aa107c07d116d065e1058a29041d043606b803908e5036601583a88163164c04586ed0c7501560e1831f0219001601281a3000a079c11084a9085611aa002c00500aa03640f98025131e26340e181691316264c1c6823b11de08b41c086a90b5602c400841698386009406e88ee81b3254402ac055007203644d089a5038608b40b48519147a05c44cb85ab046a23ca0b8c42311e5036601c802501b2065c4d481711355065e01281c300ee0c7c06e860711f1036606b8039004a01fc3db8a2f08ea0c740dc88f880ef035c012803911e208ac0b0870b10fa064c1684055804a00e44aa895b12ae256406b822d063a0c6c18f829b12a5001603b8055116a2544034800480ab009406c8055007222f445c88bf02e308b40b8837d063a11643a2405580d207040cb89a1134a0c9411682cf00aa0974093824e832f00e40128197063a0a7a0cbc1c113560c9424988f881b322a44ab8325093101de242807712a222d40368005931a00144c94077890a121c24e807701da22ec45c8197117d01de01281c101ba0c84036803900ee26844d28233067e08b42b182cf00aa1dfc12f829c80ef00940e0832100da00e406b8607056626ac12e80d904660cfc191856300ee1dfc2648884893b12144548321093325544ad80ed0c0d12164c58953116e07044cc8997133a0c943034323838208cc19185c6890328cc517806509ad11ce115847288fb0ecc4f544738ede0dfc151446f80ce18d2230c065002a08a211cc21504de08e222bc5190a5e06e2229c27101650ed60c9816b0ca103060f980c085ef0ed448a42f185ee0bc211cc1790471111601084ce840301c448b417982f2080203dc00b00f510462af839a87df0ecc214409b84d2026a151ca17147a19820e2c0d3009e11e42a9412980e2242a06fc32101bd032606481de81430cc447d409f80d200cc0e284b1013e0284222841107de0a8c548812887f703541fd444f87ee04d2225c2250179111e08d896e886b0df421a432b80ce217a0d0c0d301ae23ca06cc03301ae01a420e8a2b0d82162c2a98325038a068419581bd088a0364050443f817e11c221cc021099e1eac2f8442586de03a20a9c4d90afe14bc0a944198222156c1fc440791de0e043a444018be20e9c30443fd879616ac088840107f10f9e00c8862877f27344ab437980320de21dac019110d0e8600c8876873b0c7c26f4391843a15a21c7c04506e20dcc18683bf080d0a5614a897486f3019451882ec86c31834440433191e223d416d88f8861704c41e642f384fa0a241ce42ed80ca138a16fc79102d102f61c0877b017a020a163c38105e50a96031844e81cb09d417f870301ca143c1de84ca80e302640df8071122109fe1c1874880e3026403880e304fe0c7c185427f921a01c432e830a826706a418885a702661b72135c3b5139901c648880710132243c484826b121a236c306824d122909ae0388909121e0264126891511b6240448980d5006e08c424585a107d108be1c18231076a013a0a5c37f006e052a0f2c415081a0f32038c09911b6079415280711226243418f82c680e3121c0698181123a24641178383063e147423981170a9a153c12e855f13ea0a840fd847d04fe12b425984a1075609ac03842c7822e0974069871f017a1cfa152c0d3058e0dfc152822f122a1d5c48642c7923e247448c831f0a7d0a96490860d1235079604c833111b6034c01b890f07fa244c48a814b8e92122c2d040f98072035c16340f387060b7a06fc3170852154c1f340999222241417680f307420bb4152814b083203cc04c81c50792037a04cc41900da224c44d80d307e2052404c40f382960a9417680f903ca24041c78a8901e5079620c806d06c20dbc0f240f982961064152889d063e01b40e288db1212245421c826101f10c2e46d8909122a14fc489414b854a0bb4080814b0742052c1c8891512020de4489414b884a0c2c4848901045615e40a5443b81a607d221cc8db01a6242221bc1c30b790de618f81c3071e2a2425242a585da243446d81c9122a24041cf891281f30a9428880f906f10bb6488890f086e241446d803706fe0bb4486860d139a24542a98a2f1502)) (q (ReplayFast.packedGroup 6 0x2154118859302de120a040c45d10ad016e02b803900b6020447c88fb11ea0404066408180ae016c00c806501aa0de402c825d135608c405e405b910a221c44082c710c5011e01c8057134e26944d081c3008e21fc132885302de05940b98514808f070c03281990686118c112851f09ca082426f825d0632187c282403b80ae042c01d899f01020cc201dc06d0216015c00280a1008e00ec049817100b626ac11880b6808f015c0028175008d024e01c81bd0b8201e418c84f7139e0ecc04989b2808f01e402383b3046226ca0bac017050a0ab4306885482e30bdc00c836107cd02de01c805702aa054426a8a0f0376146405b8a3d0ac60c64377877f076623ea023c03901aa0dfc2e08079008e0ecc42d410b932e26940b889a081a301b4068404f821625ac002890900ae013c4bb410b81d6042a0b9c48d0652164a066c0cd073e05bc420410b85aa05ac0b982650122015c00281c3084e07540d3843d135e220c085839c82e705ac2c3843d0122015c0e18471084e05bc4cd89b1135e0edc13b416b800a06040b4c0991215058e42d884110aa07bc423416184e6023a02dc31f038601b402d851f0aba075c19982f882b701b42e740538642014a095c3210aa615941f584a6824b0ecc2d8405b939e275c01c82e300b61ada071c03901c5048e13a82ff07160aba079c2750225038e015884881bb00e422f40d180ca2222047c0b3035a05ca040c99d13320e7c4cf405f866e12f42bf404182460bbc4a94005828a017c020896b000a26540408265028222d4068895081031b9443d8005004a25441e28065025623ba020c025034601040028977128a013e4ba88e7073e25c2020c05f0f2a017c01286e30082017c0278101000a009411d8080809f0014012808f009e05ec0ad8193024a0cbc069822d11f1013e01289530642238c22b8a3d009e256a040c8a911820984095889680830b54020405f804a068c02f88e7000a25dc4b5894512e20e7c4ba405f804a068c020800500be020403b808b07560f1c0b088ef000a23ec478826109f623d202fc0e3004a017c06e884f10f6118447740dd80be009406e80f304c2048c09588f111f208b41e888f48257034c14b412380da019443e40f3800a00944cf824911f60bbc11440dd80be0094020819f0022161c1e38305063202bc143811506d609741af80dd06ee002c0698235086e23d202fc0050082161c0bc802512ba211c4a8887504f6238c069822b0e1606b409780f312a60bbc237852703f6017a079c951078e04544ab895b04ba03ca068c31511dd017601a822b140501060ee8005008225544d3898d11e626941cf89a0808301743de8005008225444ca809d91de264c163898e8083038c03f802500ba08540af86ff03d605e436d828f016605ac02082390e02048c0978203022a089404e83c106720c3418c841b01a202e2071c0250079017602e895512de00144d388f303de268202ec05d0082038c47380d5006a00944b5802312e20dfc43b84810f6d038e02e804101ae038c1068005004a276c092c23b024a00d411582e90e161694460412591f60d0444b40e381ae017400280e3024a09840b088fa824b161c01281830386058447a40e38b0e035c002802501ba098444388fb0492019411440dd804a060c0e188f5052e0194440405d80ba2512040c16111c50176020802500ba276c454895111c60dfc115857312ad017606b88470056238c4a8837f0f6e28bc23a81b88083009402e804100ba1a040da808112de017404080e301ba01b40f3816b044221fc3cf8853002a0742071c95501030174340819301ba038c092812b010225aa095c3b300da114413080d708fe061c1bd85250a4608b42b18a17048a1dfc3708a7309220cec1f283d307262024530412580ba079c0b580e30d02064c110879f000a049443c884d005618744c44125800a0174110879f04920374071806d004a08a400288fa81c7251406e805d01ae08843cf82ef032d037602e895301ba22340f3816b0d02064c110879f10ba00ac30e89c081bb254c02e868103260884002879f10fa25b44cf885100ca098406b802b002a15fa058c2150e01022e08f87bf096901de012821f0362057a02ec17900ba1c0410f839902ea02cc0da8075000a009403b8125023e04bc08883cd081a0dd42ac407780ea090a02ec02500ee08540af819302ba05ac045805d10fe23cc01a861d13410176002802500ee08540ae816b01620174443888510c6020e22683fa80bb02c4045807701ba038c1778025042a05740af8193049e1ef4002816b00ba0ecc2c38993010623ba02ec8fb07aa0172071c0150f7a213a06ec0770116001405880dd004a0854127815f032605740b5865b05de01741d9807911e90376012821502be064c0ae816b0cb61ef406e405d91f601744d940dd802a2152058c08b00ee21f403287bd10a200544c5899d004a08540ae816b007223c418785c0811701dc4a9895112aa00144ae83b305de022c03c88e281171ef413d407780ee25ac03b899112a221ec4c68065004a035c045826113160ecc1ac8523030e064c0af820b07c5022e002899480ef001403b89b112e6268c4ac899b0766098430588f680ef01dc040c96d12de00144bb88e70c1a25c203bc005004a01dc43e887f10ea221c17780d705d2218a03bc08b00ca) (ReplayFast.packedGroup 6 0x8420d80c70ab202241ba8347043a012c05c409380d601dc0b4409184ca047c01080910126028a048c131002209940468159023e00840488123016a031c1ba808908ce0d2c0534091812201dc0238265011a0564146811f004206dc077825708720e9404d80a3810e022204dc42f085902460988011008e0234146806b01160f3406d80af0b250236132806b008e047c01085f10c12100404683730db6096c165839104fa143c0568131061902361328011023e0084046809301ed0236010811f011217c4008840106ea0f6408880878146036a03bc11f0042023403b8111025e021c0d5821b01be1822043c077096a008408f808d022204bc0358265008e0bcc13680110bf214e434080930166086c07b4077811a0994008811f004201dc20681b5013617e203bc091011a021c062802304ca004401083db01ea0f3403b8253027d021e08f8021036a021a04dc0930d961562048c1b50bf101ae2d6806b088a02441ee81a90bf1024603c806b088a0244056827104d21824008811f004206a40ef85390166169c10e80a906ea0794088408388160f641fc406b80f2004405282650036052c082811d013601ac04140a583520292056c011096a143c1ec830a814f0d3421640a583be17e42d38327014a036a049c41507ba156202dc2bb0079014e428885b10a6049442540518236263201ec9330b6224b2008c11f0042004401e83c700b604440578304807b008408f801100a60db41b5803d00a202240498131039d024e010811f0022014c1b6836b007a0144044808713b6011c28786170222074c05c818b054e0bca01ec05306d60db40108011008e047c0a4803d0126029c04480490196182405a828d077a06a404540a780a6024c1b580ad0352052402380a705160aa2053c0a7096902b61b5811f0222029e1de81ce8127014c1b5836d023e016405a83bd026d02363ca803c80d70674229405983be0d3c2fc4053808e014c02c8133088a131408482eb0d69014e0a085f10416111412a80210022011c08f806b03be17e40298307069e143c088818f04ba0a241d584c508720014498892513d615844fa892d025a07f2035c021023e01ac074403d804200f2035c585008e17c4146808b077a11140108011023e012408381cf011101561e3814d06c5011e08f804704ea03cc28783f70322036c0568716808f011c0f98055126200ec4a94055823e00842c9831101b6022405383490125014e08f802103be052c051808d14aa0b142cc404f884e0482023c047009e086449b80b100a9013e02782f500d6014a091c021026a09942ac40e5823e008404481ed0bf1011e102860904a217c41d3804714a9020e08f8021096a143c1fb83cd082a0f641ed8445011201242ac406b823e093413a80f30a1e0fdc1e683d907b617c42fc8213033a048a029c1f30076020c454803100d6013c4aa80b1120a015c4ae83b308ee011c22e8847044a05bc0b3805312a1020e02781f3007602c4482805712ba2554132884702de256c04188e2809f07cc01d80b101ca013c0e540e5823e085c06d812b01c905361b5811f078e04de09b836480b317c4222825501b6016421c8a5d0512107a0a5c1df028f012400d41338872047c2f882c10512043a095c2670e0609d410882e1083d044e0bd8580821f044c227810e824301c4481411b8b6225aa03ac79f00ea082c0c9815a821701a42e5892681c312ac0d9821f02420a4206fc25504b20572066c0d70099032600280e0817b072449940ab817a02aa061c057120902f602b80b7800a01c2055c487013902860f9803a813b001448580571329024e1818335060102460d4818d03bd01fe01b85e6809b24b449c892f126a01fc498807f063e109c49b804d126615f449d853f11bd013649882db009a24ea03fc92d00fe24cc21382b9126d01fe048807900fe0e3c0be4091926a24bc49d89390296237a03fc935028e0a04048807f10dd02464978939086a228a03fc063114501e62d383110b261b7409980c301550186002890480b7047c1e3841880b3047c01081010849014605180c709720442027c21903ed011e02c8211020a182201dc005007604a402388ad00a2013c22382b907fd014601d8047115a0014094805712ee25ac4b6897100a20f7c4b74051874604ac0a68206808f001401d8129008e016c028803b008e016c002812900ae001418b858b084e17ac0ea809106ba26ba02dc0050252015c0c088c1116a00e416a88b9117e0df407688bb05be089422e8468808f00ec0028129008e22dc2f581a680b3099c08f8217016606dc0644047800a04a402c804700a317ac21e404780ae001402385eb03a9011e06f8321038200c418b82ab0852011c2a9858b00a20ec41d7856f094e17d41ca89a105920d4a02cc8b500b222e4002812900ae230402d83b300da01e444b405b800a04a4036846902aa054422e861b044a097415a8a0e80b3001409480eb08d101562138128809f110c04b404786420fba01dc04f0076011c4b7896b00aa25d408d8039091614644b881c304ee092c0b7806080ab25bc08d896f00ae25dc4b683b300da00e44b8805902aa0152023c03b000a242201dc04f02d6015c01d8995013a263201dc03b008e016c132805700fe024c0e180b701422104163885a816f2164050c59302de0612049c9ab11ea))) (q (q (ReplayFast.packedGroup 6 0x255c15c80bf12a5022606988da810f034c46b80850016020c0c4851f13ae00242138937021213141e383771262273449a408581a623ba041c0d304c223ea03bc00f05ed01ce01d892c80b7243402b899e809724c403b803a808b24bc02588b48027240405089048007011400188f7007a004c01c805b11ea02fc033800f10c501162138072802723bc001c1bf00b601cc01e8013000625d401a80570105000e009805b0006021401e822b00ce002c01a84e7008a0c7c4404085807a08ac02d800300ce002c01a82d88027000c4b5803d0456016c033800b006a139c43d4003800600f401a805b0026149c0df8085001a154c4ba896b0a3a25c2042c1bf0109004e10580130e06021601e805b01a600d4039805712ea25ac041c97704620e0c13589708027082c001803d006a01cc20e814f139e13f435881e3044a08144ba4003800601cc0078464800701cc21380130106276c01e8035000611a44d786151351000e001805b052612ea041c073007a005c4278003006a016c21f885480e700f4035c0050251016e16a807312da01ac4cc805b00ef034c478406b80d602dc01e407380d600f4002807101d6069a035c98b00d60ae421e406b807a0014485405b807a015c4cf898b0072267423c85a304fe23c2026c02b082500c601e803113260a9443d403d83ba06fc026803d12010166000893a809b0134499404f801e21ba026c92f126a013c49b80591262016c035804d0012002c05f406b809e097c49b405980b224cc15c8937009f0774027405980b2016e0df892c80b3077406b804d824207cc0264053880a00ea028c4170075012e04a803a809307bc01d4047800a24c2022c039038900f6066892c804305541bd401b807208f2008c427126e00ec23b4001815600f449b801b000216ac18c8021002224e446f803702720c6a01ec0ab003600042d583cb06590086055801b017a000200dc01b015624b2008c0ab125d000600789310002228c008892f0642049c49788df028624e2008c9310002228c010879705e2004401e826302ee011408a403d925e00cc01e893301ae00342a982bd127100f6497832100661e5c2bb83770a060b9c069854d149a1234492809f12690046498892f0002228c19080210f2e0bc41d583c912660b741bf88de800300843cb82f112620044497803d0002098c0bb88df06fe0114070808f025e04541d589e3126901161368160807b24bc49a831f037a237a008c92f1266040446f82630022034c013c3f1126900864378931120205f4140857d008a0d9c033892f126615b446f401b84f215ec263824d03e6076401d80c28023161c01b8512801f011c035800f03be016401e804b00221824024814b0a1e0b34067801b0586024a00dc011001e18240a5811f0092011c035803d0a1e00841794011809600f400780590bf2077c035804700e60f6c05a83f70a1e18141b482c50022052c04980ce8023047c01e804700d601cc0078059009617e41ed80b507ee143c1b485df058a01dc302825d0782077c07e80110756082c2228367003609940bf816900b6014c053816f007603c42d888f28037011c01e8011001e012c2fc807300b20f6c05a806b07ee143c1b4844507820d9c162825d0756082c0d2801b0146009c02d8051014e03b427d803b070e0b94468404b8802012c039c03d00d6011c25a82890115012e008800f007a17e418881e4807b01dc00780590bf200f41ed83c3016a03bc035809b02d100f608f8111007a012600780590bf2077c2f8860908020f740a580b50262033c1698a54807b12d41368077008e00f402480450871012625a827304da047c088800f03be01dc02380490166088c0f887988093003c2fc83dd002208742cc8374807b047c088800f010e077a007c06b008e012c160800f096a09cc045400f801e01ac025811f032600440238021075601241fb83f30a1e0974153803d060e021405c8089010611fc4a888a9128a25542088072811324c42e58090807b012c02483f70a1e0974206840f0756003c035811f0586004402380210112023401e86090126051c352409384ca295201ec3670326082c01e8931012600ec2d88996807b00f405280a7928a16c44aa40a580761bf42d88523018227d40fc40a39262024c01d85b1070a0b3c4634093928e258c4af813d12c90236010811f0119012608f8021009210541ec83db011b11140448147023e00842ac408392a600ec4ce899705ae262a024c00f00960b0404682730a1e0adc37d82c3058201dc0088047044603da007c07700960b0c023811f0042036c31d83110b260ee41e08089001e0d2402480b5088a18241b88a5c809701ac023811f0096043c145827d07fa047c0258021008e00440358193021e0974145827d0156020c18389311146042c04883ab07f210342058111080606bc24d8375097d020e049804b0022011c08f810f051601ac13e80ab04ba008404480e50d4a02cc00d8049088a18241b38083041608741ba840d07f20eac01e409380960044023811f021e0a2c035827d0156228c12e81930042103c1fc83ab092e0f2c498810b01220c1c04483510865024617d847f0abe248c1cd8928811b01ac0088047079a022a025c11f01220444010806b04ca011c28782f307760464008808d009602d404980ef0137015c0be404b84ca) (ReplayFast.packedGroup 6 0x240028933001a24c400c803f028a24b406b804680330024002801900220514039401980060024002884504c621bc0328933004a051449680d700be00a446f4015801214842af85af03120bf424a8441126900360018009000a21bc03287b10f5a24cc00a892d01ae004400e801904c621140168635001a17442bf83370a5e01fc0cd819503fe0a7c14c8241057d00660018009000a005449680111266035c4378065003e044a00ac01d0f7a000c0048005127221bc032893304c621140168025042a05e40af81ad04de237c10180d5089500460108009801200f4002812900060044004803d002a00644b7800f0742009c456801d005e239a013c0030022002401e805712de009c0b78295003a0df418988e68033005400c81010006002401e800f003a00cc01c802b02de214c41d885101ae019c11e402b801e00740198003001200f401c86190a32015c0d0823d005621544cc846f110100ae004803d0072186428b82a1045a00ac1be83e900f6267a015c0030056269a019c003001200f401c805701f204044d38853134205bc30c8517054200ae13f88f28033007400c8015001200f401c800f003608f401580f9041d00ae00188b900c621fa00dc003034100660018009007a005402b801d001e00e403e823d01ae269c45c81c7134100560078003001200444ba89a5007a00544ce801d021a23e200ac237110a00444ba8009007a019c07f88f8802306fc004c00900c22492004c7d10012003c00c80410026012400888470056015c00a895d12a60ecc2248a7b07261f341fa83e510ea03642b2804307a60c242108a8d09b214642d9804d084e255c220848f092a0a0c2444019803a004400980e300120054423816f08ee256c245851902ce1864112845d12890046009805712ba003c43a8009002a012400888a90a1216244ad895706ba0072008c019002600fc00880088033040400c800f0475006600480150026007400d895a802b03544714013807a249401b801300de013a009c019003a00d40f9803d000221bc492893b00ca005449c89350026136406a88de803300640274015803a00cc0168015114500de00e803500e6016406b8261006e0de40274037806e237a018c15502ae08fa010c26100b10076497801d0062242a00ec09d001e21ec00e803b0042035c13080dd06f100c6002892e8043000c4c6401d92a20084022884f003a00c4025898a8063000c4c680d7007a0014485807913b61194018404b807a00144858021001e119443d806703c223ba022c03d0056263c001898d0042035c01e809d132611e42d18406806300c445a4021837e25aa00ac021125e008449c8045002a0084498800112760b6c49a4045804200d60018932804300d4008c0150022008402281bf12d9011600a80110042001402281bf0096242402b897680970b6c4b84021807600841328846804300ec00280c30076254c01d8021009300140ed40218076257402083b308aa238a00ac0150022009c01a8021008b040442740358006040442940278202212a010c37d0072032400280710202216c42a80210546035442040218b420fa421382250101005e1be8039147a285c2a082e706ae0d6c1cb833d07c20f3c204401582022112009c5250b420bb427483e88023040442c400992aa000e00a80090006004c0f9801080270514009401581d600260018015001200ec4a24015925a002600a8009010a01540028129002e0ae4213800308ee01944414017802e0014001806b01fe055c0aa85d503b5005e06480050006005c0108427004e0ae444840278006019415c89688043241c032886a802f001406482f701fe04a200ac003124a02144978009010e09841aa8319022e24e2004c009002a24ba004c021002a02141158035004e012400b809d00121e044c5401780ae08ac00b884f04ca002400183c50089012600280151215009e04280350456008400a800901a2009c26c80530a5e298c00289bf00ae0802013c00508ca242a010c04b002b00540418085002a000c0558957053a2574117895a802b0054013800500e2015c042822b006e00240018163009201b401080ff00a2099417b405180ae0214004805b012e0144465405b80ae001403b405180ae025c02888d2804301b413080210f01009e0138931002a00240ec8047908a01d402c4027810a00dc498806d011100560428037008e0054013806d00b6022605f893480b7001409d8070804f00dc0018083045601840b785450a3228f407383be802b011c042800300b600144928085008e016c0028085006e009c00a804e804f01b40028009004d016e0ec80030132000c00b80ff00da11da023c04712620214001804992a6016c0248998810b021447888df000a0ae40fa4087839224ea042c0850006238c477800911be01b401c88db00ae23ec130815302aa055c0ad400981a60024042c00511bd002600480848097000c4a8400981a6002c004804b0116000c46c408380062492025c0d311be012c0e180d311e9012e025808301a62102025c0d3010e10ec080800b0012042426283ab078e0ddc0258227017e2262043c10101a6000c0438109098a0eac1e38377112a089c47240878252000c23b40838106000c49280830002021a041c00b0012022402680570a2a148404580830311022e213800312b2)) (q (ReplayFast.packedGroup 3 0x5c00e8a2108ea0a6a00bc0050012004c0018011001e0984005800d144214ac2d784910a5e001c116801502de0064036885d0e96005c00e400d801201940064019801200140098011007e002c0078261084e01a400381010042007400c822b00ba07fc00f816d029e14a41bf860b03d213dc07d83ad020500861238008801f00240008065001e221a00dc01b0025007e0018265117100661328896802b004c00483890021004e008803b001100460098004801b003c4424005801204a40068701000a085403940058006001400680230e02082c49980d7002207f429580010012000c498806d12760aec00a400d8006) (ReplayFast.packedGroup 2 0x880050026001c0058001003608f2000c0030026000405d8013000e0024002800b0062054a000c0090026000413089b28017037400840078026001400880030032002c0078007001a08b400a816f10a6004c0048011001e0984006800b000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17867 : (runProg 6 (evenMask 217) (s17867,get4 s17867 0) p17867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  intro h34 h50 h69 h74 h75 h77 h98 h115 h116 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2604 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s17867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6542 u34 34) u98 98),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1281,(R u112 Z2436 112),Z4902⟩,⟨⟨Z266,(R (R (R Z6997 u34 34) u98 98) u119 119),Z266,Z266⟩,(R u32 Z1521 32),(R Z3077 u52 52),Z5362⟩,⟨⟨(R Z588 u10 10),(R (R (R Z7491 u34 34) u83 83) u98 98),(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3437,Z5696⟩,⟨⟨Z1042,(R Z7714 u119 119),Z1042,Z1042⟩,Z2205,Z3763,(R Z6164 u123 123)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z6616 u119 119),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u74 Z1353 74),(R u112 Z2484 112),Z5065⟩,⟨⟨Z326,(R Z7095 u83 83),Z326,Z326⟩,(R u32 Z1581 32),(R (R Z3157 u117 117) u121 121),Z5520⟩,⟨⟨(R u77 (R u74 Z703 74) 77),(R Z7566 u123 123),(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,Z1990,Z3521,Z5836⟩,⟨⟨Z1127,(R (R (R Z7750 u34 34) u98 98) u119 119),Z1127,Z1127⟩,(R u112 Z2269 112),Z3856,(R Z6292 u75 75)⟩⟩,⟨⟨⟨Z158,(R (R (R Z6769 u34 34) u75 75) u98 98),Z158,Z158⟩,(R u32 Z1414 32),Z2807,Z5151⟩,⟨⟨Z378,(R (R Z7136 u34 34) u98 98),Z378,Z378⟩,(R u96 Z1643 96),(R u48 (R u32 Z3274 32) 48),Z5563⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7616 u83 83) u123 123),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2047 48),Z3614,Z5954⟩,⟨⟨Z1160,(R Z7799 u119 119),Z1160,Z1160⟩,(R u77 Z2336 77),Z3881,(R (R Z6434 u83 83) u119 119)⟩⟩,⟨⟨⟨Z193,(R Z6899 u123 123),Z193,Z193⟩,Z1484,(R u50 Z2964 50),Z5252⟩,⟨⟨(R u74 Z502 74),(R (R Z7325 u75 75) u83 83),(R u74 Z502 74),(R u74 Z502 74)⟩,Z1770,Z3333,Z5649⟩,⟨⟨Z941,(R Z7657 u99 99),Z941,Z941⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3666,Z6076⟩,⟨(R u32 Z1219 32),(R u48 Z2403 48),Z4775,(R Z6478 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z6561 u34 34) u98 98) u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u48 Z2471 48),Z4912⟩,⟨⟨(R Z295 u69 69),(R Z7001 u99 99),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1546 96),Z3108,Z5391⟩,⟨⟨(R Z616 u75 75),(R (R Z7512 u34 34) u98 98),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1928,Z3460,Z5706⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z7729 u119 119),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,(R (R Z2237 u75 75) u99 99),Z3824,(R Z6246 u75 75)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6644,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1371,(R u116 (R u115 Z2662 115) 116),Z5076⟩,⟨⟨Z334,(R (R Z7108 u34 34) u98 98),Z334,Z334⟩,(R u96 Z1601 96),(R u118 Z3189 118),Z5526⟩,⟨⟨(R Z747 u13 13),(R Z7571 u83 83),(R Z747 u13 13),(R Z747 u13 13)⟩,Z2002,Z3555,Z5848⟩,⟨⟨(R u118 Z1131 118),(R (R (R Z7763 u34 34) u98 98) u119 119),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u112 Z2287 112),Z3861,(R Z6404 u83 83)⟩⟩,⟨⟨⟨Z172,(R Z6820 u99 99),Z172,Z172⟩,(R u32 Z1431 32),(R Z2865 u52 52),Z5172⟩,⟨⟨Z391,(R Z7150 u123 123),Z391,Z391⟩,(R u96 Z1647 96),(R u112 (R u96 Z3306 96) 112),Z5571⟩,⟨⟨Z894,Z7636,Z894,Z894⟩,(R u112 Z2065 112),Z3620,(R Z5996 u99 99)⟩,⟨Z1177,(R u77 Z2340 77),Z3885,(R (R Z6444 u83 83) u123 123)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6957 u123 123),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u77 Z1500 77),(R (R Z2993 u114 114) u121 121),Z5294⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R Z7346 u75 75),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,Z1818,Z3341,Z5680⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z7686,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R (R Z2162 u10 10) u34 34),Z3699,(R Z6120 u83 83)⟩,⟨(R u96 Z1235 96),(R u48 Z2408 48),Z4824,Z6492⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R Z6574 u99 99),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,(R u74 Z1336 74),(R u112 Z2475 112),Z4946⟩,⟨⟨Z308,Z7035,Z308,Z308⟩,Z1570,(R (R Z3127 u53 53) u57 57),Z5399⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R (R (R Z7527 u34 34) u98 98) u119 119),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,(R u118 Z1960 118),Z3467,Z5784⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z7738 u34 34) u98 98) u99 99),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,(R (R (R Z2241 u75 75) u99 99) u123 123),Z3828,(R (R Z6258 u75 75) u99 99)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6692 u119 119),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1380,(R u118 Z2780 118),Z5109⟩,⟨⟨Z345,Z7120,Z345,Z345⟩,(R u96 Z1605 96),Z3223,Z5538⟩,⟨⟨(R u77 Z765 77),(R (R (R Z7589 u34 34) u83 83) u98 98),(R u77 Z765 77),(R u77 Z765 77)⟩,(R Z2025 u99 99),Z3561,Z5859⟩,⟨⟨Z1138,(R (R Z7767 u34 34) u98 98),Z1138,Z1138⟩,Z2309,Z3870,(R (R (R Z6411 u34 34) u83 83) u98 98)⟩⟩,⟨⟨⟨Z176,(R (R Z6840 u34 34) u98 98),Z176,Z176⟩,(R u96 Z1445 96),Z2946,Z5196⟩,⟨⟨Z405,(R (R Z7168 u119 119) u123 123),Z405,Z405⟩,(R u96 Z1651 96),Z3320,Z5576⟩,⟨⟨(R u50 Z899 50),(R (R (R Z7643 u34 34) u98 98) u99 99),(R u50 Z899 50),(R u50 Z899 50)⟩,(R u112 Z2076 112),Z3649,(R Z6038 u75 75)⟩,⟨(R (R Z1197 u83 83) u119 119),(R u48 Z2350 48),Z4742,(R (R Z6455 u34 34) u98 98)⟩⟩,⟨⟨⟨Z249,(R Z6963 u83 83),Z249,Z249⟩,(R u77 Z1506 77),(R Z2998 u114 114),Z5328⟩,⟨⟨Z518,(R (R (R Z7354 u34 34) u75 75) u98 98),Z518,Z518⟩,(R u116 Z1864 116),Z3395,Z5685⟩,⟨⟨(R Z1014 u52 52),(R (R (R Z7693 u34 34) u98 98) u119 119),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u74 Z2178 74),Z3706,(R (R Z6130 u34 34) u98 98)⟩,⟨(R u96 Z1247 96),(R u112 Z2428 112),Z4848,Z6502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6594 u99 99) u123 123),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u74 Z1343 74),(R u112 Z2480 112),Z5053⟩,⟨⟨Z315,(R (R Z7064 u75 75) u119 119),Z315,Z315⟩,(R u32 Z1577 32),Z3147,Z5407⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z7539,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,Z1977,Z3505,Z5824⟩,⟨⟨Z1101,(R (R (R Z7744 u34 34) u98 98) u119 119),Z1101,Z1101⟩,(R u48 Z2254 48),Z3832,(R (R Z6280 u75 75) u119 119)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6712 u123 123),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1409 u75 75) u123 123),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z5131⟩,⟨⟨(R Z350 u69 69),(R (R Z7130 u34 34) u98 98),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u32 Z1630 32),Z3236,Z5549⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R (R Z7595 u34 34) u83 83) u98 98) u123 123),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2030,Z3591,Z5870⟩,⟨⟨Z1142,(R Z7779 u99 99),Z1142,Z1142⟩,(R u77 Z2330 77),Z3875,(R Z6418 u83 83)⟩⟩,⟨⟨⟨Z189,(R (R (R Z6846 u34 34) u98 98) u123 123),Z189,Z189⟩,(R u96 Z1456 96),(R u50 Z2960 50),Z5206⟩,⟨⟨(R u74 Z497 74),(R Z7308 u75 75),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1655 96),Z3326,Z5585⟩,⟨⟨Z920,(R (R Z7649 u34 34) u98 98),Z920,Z920⟩,(R (R Z2108 u33 33) u57 57),Z3658,(R (R Z6062 u34 34) u98 98)⟩,⟨(R u32 Z1206 32),(R u112 Z2375 112),Z4762,Z6462⟩⟩,⟨⟨⟨Z261,Z6991,Z261,Z261⟩,(R u77 Z1511 77),Z3018,Z5353⟩,⟨⟨Z531,(R (R (R (R Z7360 u34 34) u75 75) u98 98) u123 123),Z531,Z531⟩,(R (R Z1894 u33 33) u53 53),Z3427,Z5692⟩,⟨⟨(R u116 Z1030 116),(R Z7697 u99 99),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2191,Z3741,(R Z6154 u119 119)⟩,⟨(R (R Z1276 u17 17) u57 57),(R u112 Z2432 112),Z4882,(R Z6528 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z6554 u34 34) u98 98) u119 119),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1301 u73 73) u81 81),(R u112 Z2437 112),Z4903⟩,⟨⟨Z267,(R (R Z6998 u34 34) u98 98),Z267,Z267⟩,(R u32 Z1523 32),(R Z3078 u52 52),Z5376⟩,⟨⟨(R Z591 u10 10),(R (R Z7492 u83 83) u99 99),(R Z591 u10 10),(R Z591 u10 10)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3451,Z5702⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z7716 u123 123),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,Z2209,Z3820,Z6168⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6624 u123 123),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1355,(R u112 Z2485 112),Z5066⟩,⟨⟨Z331,(R (R (R Z7097 u34 34) u83 83) u98 98),Z331,Z331⟩,(R u32 Z1582 32),(R Z3179 u54 54),Z5521⟩,⟨⟨(R u77 (R u74 Z704 74) 77),(R Z7567 u83 83),(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,Z1993,Z3522,Z5837⟩,⟨⟨(R u118 Z1128 118),(R (R Z7751 u34 34) u98 98),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u112 Z2275 112),Z3857,(R (R Z6362 u34 34) u98 98)⟩⟩,⟨⟨⟨Z159,(R (R Z6796 u34 34) u98 98),Z159,Z159⟩,(R u32 Z1418 32),(R (R Z2810 u51 51) u53 53),Z5156⟩,⟨⟨Z380,(R Z7142 u99 99),Z380,Z380⟩,(R u96 Z1644 96),(R u48 (R u32 Z3280 32) 48),Z5564⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7628 u83 83) u119 119) u123 123),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2048 48),Z3615,(R Z5966 u75 75)⟩,⟨⟨Z1161,(R Z7812 u119 119),Z1161,Z1161⟩,(R u77 Z2337 77),Z3882,(R (R Z6436 u83 83) u119 119)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z6922 u34 34) u75 75) u98 98),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1489 u13 13),Z2965,Z5289⟩,⟨⟨(R u74 Z503 74),(R (R (R Z7333 u34 34) u75 75) u98 98),(R u74 Z503 74),(R u74 Z503 74)⟩,(R (R Z1788 u33 33) u51 51),Z3335,Z5651⟩,⟨⟨(R Z957 u17 17),Z7660,(R Z957 u17 17),(R Z957 u17 17)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3668,(R Z6086 u119 119)⟩,⟨(R u32 Z1221 32),(R u48 Z2405 48),Z4777,(R Z6480 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z6562 u34 34) u98 98) u123 123),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1307,(R u112 Z2472 112),Z4915⟩,⟨⟨(R Z296 u69 69),(R (R Z7007 u99 99) u123 123),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1547 96),Z3109,Z5395⟩,⟨⟨(R u77 Z654 77),(R (R (R Z7522 u34 34) u98 98) u99 99),(R u77 Z654 77),(R u77 Z654 77)⟩,Z1933,Z3462,Z5707⟩,⟨⟨Z1070,(R (R (R Z7733 u34 34) u98 98) u99 99),Z1070,Z1070⟩,(R (R Z2238 u75 75) u123 123),Z3825,(R Z6248 u75 75)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6646 u123 123),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1374,(R u116 (R u115 Z2663 115) 116),Z5087⟩,⟨⟨Z336,Z7115,Z336,Z336⟩,(R u96 Z1602 96),(R u118 Z3193 118),Z5529⟩,⟨⟨(R Z748 u13 13),(R (R Z7576 u83 83) u123 123),(R Z748 u13 13),(R Z748 u13 13)⟩,Z2007,Z3557,Z5849⟩,⟨⟨Z1133,(R (R (R (R Z7764 u34 34) u98 98) u119 119) u123 123),Z1133,Z1133⟩,Z2295,Z3863,(R Z6408 u83 83)⟩⟩,⟨⟨⟨Z173,(R (R Z6829 u34 34) u98 98),Z173,Z173⟩,(R u32 Z1432 32),(R (R Z2866 u52 52) u54 54),Z5177⟩,⟨⟨Z392,Z7151,Z392,Z392⟩,(R u96 Z1648 96),(R u112 (R u96 Z3309 96) 112),Z5573⟩,⟨⟨Z895,(R Z7639 u119 119),Z895,Z895⟩,(R u112 Z2067 112),Z3644,Z5997⟩,⟨Z1188,(R u77 Z2341 77),Z3886,(R Z6448 u83 83)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6958,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1501,(R (R Z2994 u114 114) u121 121),Z5296⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z7349 u75 75) u119 119),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R Z1843 u52 52),Z3384,Z5681⟩,⟨⟨Z989,(R (R (R Z7688 u34 34) u98 98) u99 99),Z989,Z989⟩,(R u74 Z2166 74),Z3701,Z6122⟩,⟨(R u96 Z1238 96),(R u48 Z2409 48),Z4840,(R (R Z6494 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6586 u99 99) u119 119),Z35,Z35⟩,(R u74 Z1339 74),(R u112 Z2476 112),Z4957⟩,⟨⟨Z309,(R Z7054 u75 75),Z309,Z309⟩,Z1572,(R (R Z3130 u53 53) u57 57),Z5402⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R (R (R Z7529 u34 34) u98 98) u123 123),(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,(R u118 Z1966 118),Z3500,Z5785⟩,⟨⟨Z1095,(R (R (R (R Z7739 u34 34) u98 98) u99 99) u123 123),Z1095,Z1095⟩,(R u48 Z2243 48),Z3829,(R Z6262 u75 75)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6696 u119 119) u123 123),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1385,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z5128⟩,⟨⟨(R Z347 u69 69),(R Z7124 u119 119),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u96 Z1606 96),Z3228,Z5539⟩,⟨⟨Z770,(R (R (R Z7590 u34 34) u83 83) u98 98),Z770,Z770⟩,(R (R Z2026 u99 99) u119 119),Z3564,Z5861⟩,⟨⟨(R u118 Z1139 118),(R (R (R Z7768 u34 34) u98 98) u123 123),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2312,Z3872,(R (R (R Z6412 u34 34) u83 83) u98 98)⟩⟩,⟨⟨⟨Z179,(R (R Z6841 u34 34) u98 98),Z179,Z179⟩,(R u96 Z1450 96),(R u50 Z2957 50),Z5200⟩,⟨⟨(R u1 Z420 1),(R Z7169 u119 119),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1652 96),Z3321,Z5580⟩,⟨⟨(R u50 Z901 50),(R (R Z7644 u34 34) u98 98),(R u50 Z901 50),(R u50 Z901 50)⟩,Z2083,Z3651,(R Z6050 u83 83)⟩,⟨(R (R Z1199 u83 83) u119 119),(R u48 Z2359 48),Z4745,(R (R Z6456 u34 34) u98 98)⟩⟩,⟨⟨⟨Z256,(R (R Z6969 u83 83) u123 123),Z256,Z256⟩,(R u77 Z1508 77),Z3005,Z5333⟩,⟨⟨Z519,(R (R (R Z7355 u34 34) u75 75) u98 98),Z519,Z519⟩,(R (R Z1866 u98 98) u99 99),Z3397,Z5686⟩,⟨⟨Z1027,(R (R Z7694 u34 34) u98 98),Z1027,Z1027⟩,(R u74 Z2181 74),Z3708,(R (R Z6132 u34 34) u98 98)⟩,⟨Z1254,(R u112 Z2429 112),Z4866,Z6506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6596 u99 99) u123 123),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u74 Z1347 74),(R u112 Z2481 112),Z5056⟩,⟨⟨Z316,Z7084,Z316,Z316⟩,(R u32 Z1578 32),(R (R Z3152 u117 117) u121 121),Z5413⟩,⟨⟨(R Z695 u13 13),(R Z7544 u123 123),(R Z695 u13 13),(R Z695 u13 13)⟩,Z1978,Z3506,Z5827⟩,⟨⟨Z1103,(R (R Z7745 u34 34) u98 98),Z1103,Z1103⟩,(R u48 Z2255 48),Z3852,(R Z6284 u75 75)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6721 u34 34) u98 98),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1410 u75 75) u83 83) u123 123),Z2795,Z5132⟩,⟨⟨(R Z352 u69 69),(R (R (R Z7133 u34 34) u98 98) u119 119),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1636 32),Z3253,Z5550⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7596 u34 34) u83 83) u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2032 48),Z3594,Z5871⟩,⟨⟨Z1148,(R (R Z7791 u99 99) u119 119),Z1148,Z1148⟩,(R u77 Z2331 77),Z3877,(R Z6420 u83 83)⟩⟩,⟨⟨⟨Z190,(R (R Z6847 u34 34) u98 98),Z190,Z190⟩,(R u96 Z1458 96),(R u50 Z2961 50),Z5213⟩,⟨⟨(R u74 Z498 74),(R (R (R Z7310 u34 34) u75 75) u98 98),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u96 Z1656 96),Z3327,Z5586⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R (R Z7650 u34 34) u98 98) u123 123),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R (R Z2109 u33 33) u57 57),Z3660,(R Z6066 u99 99)⟩,⟨(R u32 Z1210 32),(R u112 Z2376 112),Z4764,Z6464⟩⟩,⟨⟨⟨Z262,(R (R (R Z6992 u34 34) u98 98) u99 99),Z262,Z262⟩,(R u77 Z1512 77),(R (R Z3023 u51 51) u57 57),Z5356⟩,⟨⟨Z536,(R (R (R Z7361 u34 34) u75 75) u98 98),Z536,Z536⟩,(R (R Z1896 u33 33) u53 53),Z3430,Z5693⟩,⟨⟨(R u116 Z1031 116),(R (R Z7701 u99 99) u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2200,Z3756,(R Z6156 u119 119)⟩,⟨(R (R Z1278 u17 17) u57 57),(R u112 Z2433 112),Z4892,Z6532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z6556 u34 34) u98 98) u119 119),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u48 Z2460 48),Z4906⟩,⟨⟨Z289,(R (R (R Z6999 u34 34) u98 98) u123 123),Z289,Z289⟩,(R u32 Z1532 32),(R u116 Z3092 116),Z5380⟩,⟨⟨(R u74 Z605 74),(R (R Z7502 u34 34) u98 98),(R u74 Z605 74),(R u74 Z605 74)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3452,Z5703⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z7727 u119 119),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,Z2214,Z3821,(R (R Z6242 u75 75) u83 83)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6628,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1360,(R u112 Z2487 112),Z5067⟩,⟨⟨Z332,(R (R Z7103 u83 83) u119 119),Z332,Z332⟩,(R u96 Z1599 96),(R Z3182 u54 54),Z5524⟩,⟨⟨(R u74 Z715 74),(R (R (R Z7568 u34 34) u83 83) u98 98),(R u74 Z715 74),(R u74 Z715 74)⟩,Z1996,Z3524,Z5839⟩,⟨⟨Z1129,(R (R (R Z7752 u34 34) u98 98) u123 123),Z1129,Z1129⟩,(R u112 Z2279 112),Z3859,(R Z6388 u119 119)⟩⟩,⟨⟨⟨Z160,(R (R (R Z6808 u34 34) u83 83) u98 98),Z160,Z160⟩,(R u32 Z1420 32),(R (R Z2813 u51 51) u53 53),Z5166⟩,⟨⟨Z382,(R (R Z7143 u99 99) u123 123),Z382,Z382⟩,(R u96 Z1645 96),(R u48 (R u32 Z3284 32) 48),Z5565⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7633 u34 34) u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2050 48),Z3616,(R Z5978 u83 83)⟩,⟨⟨Z1164,(R (R Z7813 u119 119) u123 123),Z1164,Z1164⟩,Z2338,Z3883,(R Z6440 u83 83)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6949 u34 34) u98 98),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1490 u13 13),(R u50 Z2966 50),Z5291⟩,⟨⟨(R u74 Z504 74),(R Z7335 u75 75),(R u74 Z504 74),(R u74 Z504 74)⟩,(R (R Z1789 u33 33) u51 51),Z3337,Z5657⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z7665 u123 123),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3670,(R Z6094 u123 123)⟩,⟨(R u96 Z1229 96),(R u48 Z2406 48),Z4778,Z6484⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6570 u99 99),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1316,(R u112 Z2473 112),Z4921⟩,⟨⟨(R Z298 u69 69),Z7009,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1556 96),Z3115,Z5396⟩,⟨⟨(R u77 Z660 77),(R (R Z7523 u34 34) u98 98),(R u77 Z660 77),(R u77 Z660 77)⟩,(R u118 Z1953 118),Z3463,Z5731⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z7734 u34 34) u98 98) u99 99),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,(R (R (R Z2239 u75 75) u99 99) u123 123),Z3826,(R Z6252 u75 75)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6648 u123 123),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1375,(R u116 (R Z2680 u114 114) 116),Z5107⟩,⟨⟨Z343,(R (R Z7118 u34 34) u98 98),Z343,Z343⟩,(R u96 Z1603 96),Z3211,Z5534⟩,⟨⟨Z749,(R (R (R Z7578 u34 34) u83 83) u98 98),Z749,Z749⟩,Z2018,Z3559,Z5852⟩,⟨⟨(R u118 Z1134 118),(R (R (R Z7765 u34 34) u98 98) u119 119),(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2301,Z3868,(R (R (R Z6409 u34 34) u83 83) u98 98)⟩⟩,⟨⟨⟨Z174,Z6838,Z174,Z174⟩,(R u96 Z1440 96),(R u118 (R u116 Z2878 116) 118),Z5179⟩,⟨⟨Z403,Z7155,Z403,Z403⟩,(R u96 Z1649 96),(R u112 (R u96 Z3310 96) 112),Z5574⟩,⟨⟨(R u50 Z896 50),Z7640,(R u50 Z896 50),(R u50 Z896 50)⟩,(R u112 Z2070 112),Z3645,Z6004⟩,⟨(R Z1195 u83 83),Z2342,Z4733,(R (R Z6453 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6959 u83 83),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u77 Z1502 77),(R (R Z2996 u114 114) u121 121),Z5308⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R (R Z7351 u75 75) u123 123),(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R (R Z1844 u34 34) u52 52),Z3385,Z5683⟩,⟨⟨Z991,(R (R Z7689 u34 34) u98 98),Z991,Z991⟩,(R u74 Z2169 74),Z3703,Z6126⟩,⟨(R u96 Z1241 96),(R u48 Z2410 48),Z4843,(R Z6498 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6588 u99 99) u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u74 Z1341 74),(R u112 Z2477 112),Z4971⟩,⟨⟨Z310,(R Z7056 u75 75),Z310,Z310⟩,(R u32 Z1575 32),(R (R Z3131 u53 53) u57 57),Z5404⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R (R Z7530 u34 34) u98 98),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,(R u118 Z1970 118),Z3501,Z5787⟩,⟨⟨Z1098,(R (R (R Z7740 u34 34) u98 98) u99 99),Z1098,Z1098⟩,(R u48 Z2247 48),Z3830,(R Z6266 u75 75)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6700 u119 119),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1407 u75 75) u83 83),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z5129⟩,⟨⟨(R Z348 u69 69),(R (R (R Z7128 u34 34) u98 98) u99 99),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1607 96),Z3234,Z5540⟩,⟨⟨(R Z775 u75 75),(R (R (R (R Z7593 u34 34) u83 83) u98 98) u119 119),(R Z775 u75 75),(R Z775 u75 75)⟩,(R (R Z2028 u99 99) u119 119),Z3572,Z5862⟩,⟨⟨(R u118 Z1140 118),(R Z7773 u99 99),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z2317 u13 13),Z3873,(R (R Z6414 u83 83) u99 99)⟩⟩,⟨⟨⟨Z187,(R (R (R Z6844 u34 34) u98 98) u119 119),Z187,Z187⟩,(R u96 Z1451 96),Z2958,Z5201⟩,⟨⟨(R u1 Z421 1),(R Z7170 u123 123),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1653 96),Z3323,Z5582⟩,⟨⟨(R u50 Z902 50),(R (R Z7645 u34 34) u98 98),(R u50 Z902 50),(R u50 Z902 50)⟩,(R (R Z2104 u33 33) u57 57),Z3654,Z6054⟩,⟨(R (R Z1200 u83 83) u119 119),(R u48 Z2360 48),Z4756,(R Z6458 u99 99)⟩⟩,⟨⟨⟨Z258,(R (R Z6972 u34 34) u98 98),Z258,Z258⟩,(R u77 Z1509 77),Z3006,Z5338⟩,⟨⟨Z522,(R (R (R (R Z7358 u34 34) u75 75) u98 98) u119 119),Z522,Z522⟩,Z1871,Z3399,Z5687⟩,⟨⟨(R u116 Z1028 116),(R (R (R Z7695 u34 34) u98 98) u123 123),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R Z2183 u98 98),Z3716,(R Z6134 u99 99)⟩,⟨Z1255,(R u112 Z2430 112),Z4880,(R Z6520 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z6600 u99 99),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u74 Z1349 74),(R u112 Z2482 112),Z5058⟩,⟨⟨Z320,(R (R Z7085 u34 34) u98 98),Z320,Z320⟩,(R u32 Z1579 32),(R (R Z3153 u117 117) u121 121),Z5414⟩,⟨⟨(R Z697 u10 10),(R Z7550 u123 123),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1984,Z3515,Z5833⟩,⟨⟨Z1124,(R (R (R Z7746 u34 34) u98 98) u123 123),Z1124,Z1124⟩,(R u48 Z2259 48),Z3854,(R (R Z6286 u75 75) u123 123)⟩⟩,⟨⟨⟨(R (R (R Z139 u75 75) u83 83) u99 99),(R Z6765 u75 75),(R (R (R Z139 u75 75) u83 83) u99 99),(R (R (R Z139 u75 75) u83 83) u99 99)⟩,(R (R (R Z1411 u75 75) u83 83) u123 123),Z2796,Z5134⟩,⟨⟨Z357,(R (R Z7134 u34 34) u98 98),Z357,Z357⟩,(R u32 Z1639 32),(R (R Z3262 u119 119) u123 123),Z5560⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7601 u83 83) u99 99) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2035 48),Z3595,Z5872⟩,⟨⟨Z1149,(R (R (R Z7792 u99 99) u119 119) u123 123),Z1149,Z1149⟩,(R u77 Z2334 77),Z3878,(R Z6422 u83 83)⟩⟩,⟨⟨⟨Z191,Z6856,Z191,Z191⟩,Z1466,Z2962,Z5227⟩,⟨⟨(R u74 Z500 74),(R (R Z7316 u75 75) u119 119),(R u74 Z500 74),(R u74 Z500 74)⟩,(R u96 Z1657 96),Z3328,Z5597⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R Z7651 u34 34) u98 98),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z2110,Z3663,Z6070⟩,⟨(R u32 Z1216 32),(R u112 Z2385 112),Z4768,Z6466⟩⟩,⟨⟨⟨Z263,(R (R Z6993 u34 34) u98 98),Z263,Z263⟩,Z1514,(R (R Z3025 u51 51) u57 57),Z5357⟩,⟨⟨Z538,(R (R Z7375 u75 75) u123 123),Z538,Z538⟩,(R (R Z1897 u33 33) u53 53),Z3433,Z5694⟩,⟨⟨(R u116 Z1035 116),(R Z7702 u99 99),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2203,Z3759,Z6160⟩,⟨(R (R Z1279 u17 17) u57 57),(R u112 Z2434 112),Z4899,(R (R (R Z6534 u34 34) u98 98) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6560 u34 34) u98 98),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u48 Z2469 48),Z4909⟩,⟨⟨(R Z294 u69 69),(R (R Z7000 u34 34) u98 98),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u32 Z1535 32),Z3105,Z5390⟩,⟨⟨(R u74 Z606 74),Z7511,(R u74 Z606 74),(R u74 Z606 74)⟩,Z1924,Z3456,Z5704⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R (R Z7728 u119 119) u123 123),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,(R (R Z2236 u99 99) u123 123),Z3823,(R (R Z6244 u75 75) u83 83)⟩⟩,⟨⟨⟨Z88,(R Z6640 u119 119),Z88,Z88⟩,Z1362,(R u50 (R u49 Z2531 49) 50),Z5072⟩,⟨⟨Z333,(R (R Z7105 u83 83) u123 123),Z333,Z333⟩,(R u96 Z1600 96),(R Z3184 u54 54),Z5525⟩,⟨⟨Z724,(R Z7570 u83 83),Z724,Z724⟩,Z2001,Z3525,Z5841⟩,⟨⟨(R u118 Z1130 118),(R (R Z7753 u34 34) u98 98),(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R u112 Z2281 112),Z3860,(R Z6402 u83 83)⟩⟩,⟨⟨⟨Z161,(R (R Z6819 u34 34) u98 98),Z161,Z161⟩,(R u32 Z1426 32),Z2840,Z5168⟩,⟨⟨Z383,Z7145,Z383,Z383⟩,(R u96 Z1646 96),(R u112 (R u96 Z3300 96) 112),Z5570⟩,⟨⟨Z883,Z7635,Z883,Z883⟩,(R u112 Z2058 112),Z3617,(R (R Z5990 u34 34) u98 98)⟩,⟨Z1167,(R u77 Z2339 77),Z3884,(R (R Z6442 u83 83) u123 123)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6955 u119 119),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u77 Z1498 77),Z2988,Z5292⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R (R (R Z7343 u34 34) u75 75) u98 98),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,(R (R Z1791 u33 33) u51 51),Z3339,Z5671⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z7670,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,Z2136,Z3680,(R Z6118 u83 83)⟩,⟨(R u96 Z1232 96),(R u48 Z2407 48),Z4818,(R Z6488 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6572 u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1330 u10 10),(R u112 Z2474 112),Z4940⟩,⟨⟨Z300,(R (R Z7032 u119 119) u123 123),Z300,Z300⟩,(R u96 Z1559 96),(R (R Z3126 u53 53) u57 57),Z5397⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R (R Z7524 u34 34) u98 98),(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,(R u118 Z1958 118),Z3465,Z5766⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R Z7737 u34 34) u98 98) u99 99) u119 119),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,(R (R (R Z2240 u75 75) u99 99) u123 123),Z3827,(R (R (R Z6254 u34 34) u75 75) u98 98)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6652,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1376,(R u118 Z2776 118),Z5108⟩,⟨⟨Z344,(R Z7119 u99 99),Z344,Z344⟩,(R u96 Z1604 96),Z3222,Z5537⟩,⟨⟨(R u77 Z764 77),(R (R (R (R Z7588 u34 34) u83 83) u98 98) u99 99),(R u77 Z764 77),(R u77 Z764 77)⟩,(R (R Z2024 u99 99) u119 119),Z3560,Z5858⟩,⟨⟨(R u118 Z1137 118),(R (R (R Z7766 u34 34) u98 98) u123 123),(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2303,Z3869,(R (R (R Z6410 u34 34) u83 83) u98 98)⟩⟩,⟨⟨⟨Z175,(R (R (R Z6839 u34 34) u98 98) u99 99),Z175,Z175⟩,(R u96 Z1444 96),(R u118 (R u116 Z2879 116) 118),Z5189⟩,⟨⟨Z404,(R Z7167 u119 119),Z404,Z404⟩,(R u96 Z1650 96),Z3319,Z5575⟩,⟨⟨(R u50 Z898 50),(R Z7641 u123 123),(R u50 Z898 50),(R u50 Z898 50)⟩,(R u112 Z2071 112),Z3647,Z6030⟩,⟨(R (R Z1196 u83 83) u119 119),(R u48 Z2349 48),Z4736,(R (R Z6454 u34 34) u98 98)⟩⟩,⟨⟨⟨Z247,(R (R (R Z6961 u34 34) u83 83) u98 98),Z247,Z247⟩,(R u77 Z1504 77),(R (R Z2997 u114 114) u121 121),Z5309⟩,⟨⟨Z513,(R (R (R (R Z7353 u34 34) u75 75) u98 98) u99 99),Z513,Z513⟩,(R u116 Z1863 116),Z3388,Z5684⟩,⟨⟨Z992,(R (R Z7690 u34 34) u98 98),Z992,Z992⟩,(R u74 Z2172 74),Z3704,Z6128⟩,⟨(R u96 Z1242 96),(R u48 Z2411 48),Z4847,(R Z6500 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6592 u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1342,(R u112 Z2479 112),Z5001⟩,⟨⟨Z314,(R (R (R Z7058 u34 34) u75 75) u98 98),Z314,Z314⟩,(R u32 Z1576 32),Z3141,Z5406⟩,⟨⟨Z671,(R (R Z7535 u99 99) u119 119),Z671,Z671⟩,(R Z1972 u98 98),Z3503,Z5788⟩,⟨⟨Z1100,(R (R Z7741 u34 34) u98 98),Z1100,Z1100⟩,(R u48 Z2253 48),Z3831,(R Z6268 u75 75)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6704 u123 123),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1408 u83 83) u123 123),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z5130⟩,⟨⟨(R Z349 u69 69),(R (R Z7129 u34 34) u98 98),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1608 96),Z3235,Z5541⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7594 u34 34) u83 83) u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R Z2029 u99 99) u119 119),Z3575,Z5865⟩,⟨⟨(R u118 Z1141 118),(R (R Z7774 u99 99) u123 123),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R Z2318 u13 13),Z3874,(R (R Z6416 u83 83) u99 99)⟩⟩,⟨⟨⟨Z188,(R (R Z6845 u34 34) u98 98),Z188,Z188⟩,(R u96 Z1452 96),Z2959,Z5202⟩,⟨⟨(R u1 Z426 1),(R (R Z7307 u75 75) u83 83),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1654 96),Z3325,Z5583⟩,⟨⟨(R u50 Z903 50),(R (R (R Z7648 u34 34) u98 98) u119 119),(R u50 Z903 50),(R u50 Z903 50)⟩,(R (R Z2107 u33 33) u57 57),Z3656,Z6058⟩,⟨Z1201,(R u48 Z2364 48),Z4760,(R Z6460 u99 99)⟩⟩,⟨⟨⟨Z260,(R (R Z6982 u34 34) u98 98),Z260,Z260⟩,Z1510,Z3009,Z5339⟩,⟨⟨Z525,(R (R (R Z7359 u34 34) u75 75) u98 98),Z525,Z525⟩,Z1886,Z3424,Z5691⟩,⟨⟨Z1029,(R (R Z7696 u34 34) u98 98),Z1029,Z1029⟩,Z2189,Z3733,Z6138⟩,⟨Z1266,(R u112 Z2431 112),Z4881,Z6524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6614 u119 119),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u74 Z1350 74),(R u112 Z2483 112),Z5061⟩,⟨⟨Z323,(R Z7091 u119 119),Z323,Z323⟩,(R u32 Z1580 32),(R (R Z3156 u117 117) u121 121),Z5417⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z7551,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,Z1989,Z3519,Z5834⟩,⟨⟨(R u118 Z1125 118),(R (R Z7747 u34 34) u98 98),(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u48 Z2261 48),Z3855,(R (R Z6288 u75 75) u123 123)⟩⟩,⟨⟨⟨Z141,(R (R Z6766 u75 75) u83 83),Z141,Z141⟩,(R (R (R Z1412 u75 75) u83 83) u123 123),Z2797,Z5137⟩,⟨⟨Z377,(R (R (R Z7135 u34 34) u98 98) u123 123),Z377,Z377⟩,(R u32 Z1642 32),Z3264,Z5561⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7610 u83 83) u123 123),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2038 48),Z3613,(R Z5938 u119 119)⟩,⟨⟨Z1159,(R (R Z7793 u99 99) u119 119),Z1159,Z1159⟩,Z2335,Z3880,(R Z6424 u83 83)⟩⟩,⟨⟨⟨Z192,(R (R Z6891 u34 34) u98 98),Z192,Z192⟩,Z1477,(R u50 Z2963 50),Z5251⟩,⟨⟨(R u74 Z501 74),(R (R (R (R Z7322 u34 34) u75 75) u83 83) u98 98),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1658 96),Z3331,Z5616⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z7652 u99 99),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R (R Z2131 u73 73) u97 97),Z3665,Z6074⟩,⟨(R u32 Z1218 32),Z2401,Z4769,Z6468⟩⟩,⟨⟨⟨Z265,(R (R Z6994 u34 34) u98 98),Z265,Z265⟩,(R u32 Z1520 32),Z3075,Z5361⟩,⟨⟨Z565,(R (R Z7381 u75 75) u123 123),Z565,Z565⟩,Z1899,Z3434,Z5695⟩,⟨⟨(R Z1036 u83 83),(R Z7708 u119 119),(R Z1036 u83 83),(R Z1036 u83 83)⟩,Z2204,Z3761,(R Z6162 u123 123)⟩,⟨(R (R Z1280 u17 17) u57 57),(R u112 Z2435 112),Z4900,(R (R Z6538 u34 34) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17867 ok17867)
