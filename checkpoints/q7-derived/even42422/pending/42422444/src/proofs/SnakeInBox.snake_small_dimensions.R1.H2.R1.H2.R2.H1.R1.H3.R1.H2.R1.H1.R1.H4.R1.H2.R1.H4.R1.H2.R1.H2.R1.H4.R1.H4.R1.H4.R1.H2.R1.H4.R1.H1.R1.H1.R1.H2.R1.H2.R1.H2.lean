import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s34824 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3342667) (lf 891797395863027738) (lf 2113540)) (node (lf 1384489) (lf 7895918118056491204636) (lf 1384489) (lf 1384489)) (node (lf 113263121064070) (lf 725164211931660302) (lf 113263121064070) (lf 113263121064070)) (node (lf 1925323) (lf 891789696731086860) (lf 1925323) (lf 1925323))) (node (node (lf 9887797121271134789636) (lf 3539325) (lf 7748542329347709157414) (lf 9887797121271134789636)) (node (lf 11879702671) (lf 8043555122140730982430) (lf 11879702671) (lf 11879702671)) (node (lf 5436448841) (lf 137449758998550) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 78066802130958) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645553156100) (lf 8043744265628499492880) (lf 9224480037820018114642) (lf 10182981059645553156100)) (node (lf 12819292327) (lf 8855401020266358947884) (lf 12819292327) (lf 12819292327)) (node (lf 1777753) (lf 1157559257941311558) (lf 1777753) (lf 1777753)) (node (lf 1153060609204125884) (lf 135247849242644) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 103914386186381) (lf 9150368770466037219352) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091037) (lf 9372026973210245202010) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 74774038626312) (lf 16980353237) (lf 16980353237)) (node (lf 3195163) (lf 765702099425329174) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 6272640672762163413028) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 6862972507520915324956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399305) (lf 1125988427059118094) (lf 14027399305) (lf 14027399305)) (node (lf 16175161519) (lf 1107962482066112524) (lf 16175161519) (lf 16175161519))) (node (node (lf 1216014783430770703) (lf 6420169578360718196752) (lf 891806191956049962) (lf 1216014783430770703)) (node (lf 3288670225) (lf 7896044219945569435678) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 1098966830100152346) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050661371592886) (lf 1125977980355657742) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 84628054252200188107210760) (lf 9371648634557661675544) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639129) (lf 9372080992216517935150) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 1098993766457311314) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 945846087204503572) (lf 2105599) (lf 2105599))) (node (node (lf 86441664369572614550798350) (lf 8043600154838469885976) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 88519813021704) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 7748371176069194350600) (lf 14967070935) (lf 14967070935)) (node (lf 3162407) (lf 891806189405683734) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083657170948) (lf 3285391) (lf 7748524313849688014884) (lf 9740205152083657170948)) (node (lf 24741897609229) (lf 9150422815860589019164) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 111061479538708) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132188794928) (lf 9076536751577721241612) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7600842271574514024582) (lf 7527028265980833103888) (lf 9076897056040585953322) (lf 7600842271574514024582)) (node (lf 16308986037) (lf 9298140884738121613342) (lf 16308986037) (lf 16308986037)) (node (lf 102762974726248130400632852) (lf 1157560355171254308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827243499579) (lf 7748380186566983991310) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 87421711769747) (lf 9371657641756916432920) (lf 87421711769747) (lf 87421711769747)) (node (lf 94905178124558541550600218) (lf 9372062982216054931510) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139091) (lf 6051162634893771505672) (lf 138003542139091) (lf 138003542139091)) (node (lf 3416479) (lf 1098971775351734292) (lf 3416479) (lf 3416479))) (node (node (lf 1319069) (lf 9150485864056349065240) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 725157614727577612) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 9002776794681489833992) (lf 1056857) (lf 1056857)) (node (lf 3440941) (lf 1098993765584617494) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10403045515) (lf 3473785) (lf 1125990074984267812) (lf 10403045515)) (node (lf 792728653582860428) (lf 9371927859933582409756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858267791) (lf 91270269943830) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 7748524300655548481548) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059465) (lf 7896026197850478526480) (lf 9224480031222948347974) (lf 114908697059465)) (node (lf 12416622757) (lf 9372080988917983051816) (lf 12416622757) (lf 12416622757)) (node (lf 65426781003799) (lf 1157536166317735978) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 9002956941965119864846) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539944263826) (lf 6420241640352802766872) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8389107771) (lf 9372026963314640552008) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 74768267247624) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 1126015363751493652) (lf 3408145) (lf 3408145))) (node (node (lf 12081004709) (lf 9371909843336049639448) (lf 12081004709) (lf 12081004709)) (node (lf 14228750536) (lf 1157533965281181708) (lf 14228750536) (lf 14228750536)) (node (lf 9445732885817342951584) (lf 1098953083654602760) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473729) (lf 9224110711864247484442) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 9799024774) (lf 3490125) (lf 7748542322750639390746) (lf 9799024774)) (node (lf 101716168335525) (lf 9297870667660967264284) (lf 101716168335525) (lf 101716168335525)) (node (lf 1477229061658451976) (lf 1157516373229092878) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 15772246187) (lf 1098955282677137420) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552868493) (lf 3473791) (lf 945847188461338662) (lf 112711552868493)) (node (lf 12819226795) (lf 9297942726354516951070) (lf 12819226795) (lf 12819226795)) (node (lf 5436416017) (lf 747686059164614682) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 891790796242714638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447049751) (lf 9372080975723843518480) (lf 9224480056511715786868) (lf 47832447049751)) (node (lf 1107989974287311014) (lf 9298140892434703007788) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901717) (lf 1157562556476244038) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002893577273406) (lf 765696601867108372) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 990895282853224588) (lf 7379508360984463310872) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341791) (lf 88520082333708) (lf 4228341791) (lf 4228341791)) (node (lf 16980353181) (lf 6125012661583527231496) (lf 16980353181) (lf 16980353181)) (node (lf 3326235) (lf 90167201529878) (lf 3326235) (lf 3326235)))) (node (node (node (lf 22541129293829) (lf 3539291) (lf 747687705345048612) (lf 22541129293829)) (node (lf 163830319906859) (lf 6862999529118679597084) (lf 163830319906859) (lf 163830319906859)) (node (lf 181424653697099) (lf 88521021014036) (lf 181424653697099) (lf 181424653697099)) (node (lf 17114685647) (lf 7305604284502109274124) (lf 17114685647) (lf 17114685647))) (node (node (lf 113809185431687) (lf 7600761199080276983824) (lf 7748542331546732412970) (lf 113809185431687)) (node (lf 11879702697) (lf 9297996769550045495326) (lf 11879702697) (lf 11879702697)) (node (lf 185823505596499) (lf 1157562553523453978) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440393785) (lf 7748326143371455447054) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 118759605141657) (lf 6641539518842936737816) (lf 118759605141657) (lf 118759605141657)) (node (lf 16711622837) (lf 8043744285419708792884) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278219) (lf 1157562557281550418) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162371) (lf 1125990074983677972) (lf 3162371) (lf 3162371))) (node (node (lf 122608365592731) (lf 7379535382582227583000) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325167) (lf 1157516372826439688) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 9224110701968642834440) (lf 14967038159) (lf 14967038159)) (node (lf 3309863) (lf 1098971775351734294) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261111943) (lf 3457393) (lf 9224263839749136498724) (lf 110512261111943)) (node (lf 59927477723149) (lf 7600977378459460927516) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832738507) (lf 141301337702420) (lf 14832738507) (lf 14832738507)) (node (lf 16846332147) (lf 7748380185467472363532) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361898505) (lf 6862963493724590800912) (lf 9002920943954426413126) (lf 44531361898505)) (node (lf 16308953235) (lf 9298275992726942973982) (lf 16308953235) (lf 16308953235)) (node (lf 16443416787) (lf 1157518573862993958) (lf 16443416787) (lf 16443416787)) (node (lf 1702429936633724986) (lf 7748398200965493506062) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 102814874558611) (lf 6715371531134182948888) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325099) (lf 8855355991966666555450) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066907) (lf 9002641686692668473352) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 945864778902454292) (lf 3547567) (lf 3547567))) (node (node (lf 24741763391493) (lf 8043699234030272217112) (lf 24741763391493) (lf 24741763391493)) (node (lf 1548473) (lf 141296639574028) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 891787500258377736) (lf 1827025) (lf 1827025)) (node (lf 3457327) (lf 137447141638166) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624369291) (lf 3195259) (lf 7305676356389798494246) (lf 13624369291)) (node (lf 1433647) (lf 6420223629252828135454) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 108862456250390) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 909804097791148044) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 8043618164838932889616) (lf 9224317903835385970762) (lf 1269907)) (node (lf 16443154597) (lf 9371729710346070769708) (lf 16443154597) (lf 16443154597)) (node (lf 103367511432038939215151126) (lf 141298653560874) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732019261) (lf 1125977980356362254) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1286173) (lf 7895981166252251250712) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 9372062994310682837068) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 765686706262409224) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 1108019656671526932) (lf 3522833) (lf 3522833))) (node (node (lf 161631296618535) (lf 9372026936926361485336) (lf 161631296618535) (lf 161631296618535)) (node (lf 1736908) (lf 88520082161676) (lf 1736908) (lf 1736908)) (node (lf 892965) (lf 9224470989938833129480) (lf 892965) (lf 892965)) (node (lf 3211591) (lf 7748380193164053757978) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1409392645) (lf 3195219) (lf 945840591391571994) (lf 1409392645)) (node (lf 11879653543) (lf 8043537106642709839900) (lf 11879653543) (lf 11879653543)) (node (lf 13490512009) (lf 909815644944941070) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930605) (lf 738667307118805004) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891648401546) (lf 6346364587667236257808) (lf 1098969576329019430) (lf 918828891648401546)) (node (lf 12819226767) (lf 6863008537417445982238) (lf 12819226767) (lf 12819226767)) (node (lf 16174948559) (lf 891801247240732698) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 1098956382188765198) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252047979033116695) (lf 6420169582758764707864) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639543) (lf 9297996778346138517550) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 141300801044554) (lf 8120901657) (lf 8120901657)) (node (lf 17114783935) (lf 84669643309076) (lf 17114783935) (lf 17114783935))) (node (node (lf 52228882915351) (lf 8043591147639215128600) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341879) (lf 17247862817) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 693629116653715464) (lf 8523604059) (lf 8523604059)) (node (lf 3473693) (lf 765703198936973334) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134925950981) (lf 3440993) (lf 7305676355290286866468) (lf 40134925950981)) (node (lf 96218878664843) (lf 9371765730346996776988) (lf 96218878664843) (lf 96218878664843)) (node (lf 129207314800843) (lf 90168610816020) (lf 129207314800843) (lf 129207314800843)) (node (lf 139654084772046) (lf 9224065668171392303116) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 96217938911367) (lf 9371648630159615164432) (lf 9224281857446180896810) (lf 96217938911367)) (node (lf 16174686381) (lf 7600977379558972555294) (lf 16174686381) (lf 16174686381)) (node (lf 1089988771796639890) (lf 891802896977936420) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16712130805) (lf 7305649321597894688782) (lf 16712130805) (lf 16712130805))) (node (node (lf 32437673631771) (lf 7526983234382605828120) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 8043618185729653817398) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 137449758998636) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227907) (lf 945847186716147732) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627843104910) (lf 8043618169236979400728) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516153) (lf 909815644542287880) (lf 516153) (lf 516153)) (node (lf 14966972575) (lf 7748380183268449107976) (lf 14966972575) (lf 14966972575)) (node (lf 3506473) (lf 1098987168514752534) (lf 3506473) (lf 3506473)))) (node (node (node (lf 900803498022609030) (lf 3211639) (lf 9076707901557701165092) (lf 900803498022609030)) (node (lf 97318390292621) (lf 7896134290838605381660) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769868) (lf 141303619682324) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577880275) (lf 7305676342096147333132) (lf 16577880275) (lf 16577880275))) (node (node (lf 82208726765350394861289480) (lf 8043555114444149587984) (lf 9002956972751445442630) (lf 82208726765350394861289480)) (node (lf 133053122248850) (lf 9371765736944066543656) (lf 133053122248850) (lf 133053122248850)) (node (lf 1761367) (lf 1157540564095877158) (lf 1761367) (lf 1761367)) (node (lf 140204578660539) (lf 891790798793261070) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120409073885339) (lf 7600815246673852039192) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550758555) (lf 8043744288718243676218) (lf 12550758555) (lf 12550758555)) (node (lf 138003407855771) (lf 6051171642093026263048) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178765) (lf 1126008766681628692) (lf 3178765) (lf 3178765))) (node (node (lf 3557138469) (lf 7896134288639582126104) (lf 3557138469) (lf 3557138469)) (node (lf 1515697) (lf 1157509776025010188) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 7748542312855034740744) (lf 1810641) (lf 1810641)) (node (lf 3359031) (lf 6125057707475405668378) (lf 3359031) (lf 3359031)))) (node (node (node (lf 15944059559941) (lf 3309947) (lf 9002776811174164250662) (lf 15944059559941)) (node (lf 34637770743823) (lf 7379454321087469649950) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609439662223) (lf 115459526115350) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028053) (lf 945832894810177548) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29139004497941) (lf 7896125277042280857616) (lf 9076897073632771997770) (lf 29139004497941)) (node (lf 65424767508503) (lf 8043618180232095678508) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 1157560355573907498) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 90162369576980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025421) (lf 6715398552731947221016) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107373) (lf 9372026969911710318676) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 74774038609928) (lf 8389369933) (lf 8389369933)) (node (lf 3227927) (lf 747682203089190934) (lf 3227927) (lf 3227927))) (node (node (lf 96218610196615) (lf 6346391615862070296604) (lf 96218610196615) (lf 96218610196615)) (node (lf 179225630408775) (lf 1107974028415385612) (lf 179225630408775) (lf 179225630408775)) (node (lf 16174882985) (lf 7748272099076415275020) (lf 16174882985) (lf 16174882985)) (node (lf 3342663) (lf 9224119719063502241818) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 11208302727) (lf 3342675) (lf 1107970178648211482) (lf 11208302727)) (node (lf 11879653541) (lf 7895981168451274506268) (lf 11879653541) (lf 11879653541)) (node (lf 14027399305) (lf 141296774512654) (lf 14027399305) (lf 14027399305)) (node (lf 68726792233005) (lf 909804095509020684) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 8043465042451602014224) (lf 9224471006431507546150) (lf 25840603766799)) (node (lf 7583703087) (lf 7379535385880762466334) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 945844442769276954) (lf 14027432081) (lf 14027432081)) (node (lf 140204310192311) (lf 747675606019391502) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48929945346069) (lf 7600761203478323494936) (lf 48929945346069) (lf 48929945346069)) (node (lf 8120639529) (lf 8043744282121173909550) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 1126010968322555978) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 747687700647411732) (lf 1056895) (lf 1056895))) (node (node (lf 34636696838159) (lf 7527091320773662916632) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325111) (lf 725157614459142152) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 6125057697579801018376) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 91266713174038) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 9002776810074652622884) (lf 40134926082057)) (node (lf 1053937981860438154) (lf 7822257242551085383708) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1053955576194228362) (lf 93469293232148) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139653681889454) (lf 7453223273088327909388) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 7600770206283894702214) (lf 7600770206279531741200) (lf 9224317886243199926314) (lf 7600770206283894702214)) (node (lf 12550856885) (lf 8043735266125826129950) (lf 12550856885) (lf 12550856885)) (node (lf 48933972369429) (lf 909817293339967524) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 9002749776382260445198) (lf 2056315) (lf 2056315))) (node (node (lf 1270046982769180699) (lf 8043492068447412797464) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 67624193450011) (lf 8855401025763917086774) (lf 67624193450011) (lf 67624193450011)) (node (lf 104576584825608357357961290) (lf 1157562559563251828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 891806189405683732) (lf 3293443) (lf 3293443))) (node (node (lf 270365) (lf 7822320290746845429784) (lf 270365) (lf 270365)) (node (lf 1056829) (lf 1157559253780561928) (lf 1056829) (lf 1056829)) (node (lf 778321) (lf 7305676339897124077576) (lf 778321) (lf 778321)) (node (lf 3260715) (lf 1098989367538040854) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9597722763) (lf 3375481) (lf 9076743930354720194596) (lf 9597722763)) (node (lf 97318390243469) (lf 9371909845535072895004) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 88521021014038) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990867) (lf 9002776796880513089548) (lf 1990867) (lf 1990867))) (node (node (lf 82209907429036952849055752) (lf 7527055287578597376016) (lf 1107994367904022598) (lf 82209907429036952849055752)) (node (lf 64324987297813) (lf 9150485872852442087464) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907539) (lf 1157562554328760358) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372081034555501002938) (lf 909805197302775822) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 120409073901723) (lf 8855193843688383250456) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150619963546) (lf 9150566947541339553850) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 7748272096877392019464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 1107996566926999572) (lf 3326221) (lf 3326221))) (node (node (lf 99517413531813) (lf 9371873814539030609944) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105521) (lf 1157516373094875148) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 9224281838754483224584) (lf 2105561) (lf 2105561)) (node (lf 3350935) (lf 7748371185964799000602) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42333143932933) (lf 3416479) (lf 891803992932794406) (lf 42333143932933)) (node (lf 97318524510351) (lf 6862963501421172195358) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465229) (lf 17247862806) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982863572) (lf 1098955282677858316) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 46731190509573) (lf 9371864802941729341456) (lf 1108000964973789266) (lf 46731190509573)) (node (lf 11437512784544570728470) (lf 8855364991469339918380) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1108007568621101266) (lf 945864784204152902) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153060609606975708) (lf 111055640641556) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127537679366701088780) (lf 7600842268271616311320) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685058205) (lf 9150666042126304673878) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 738665108095549448) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 1098962979258581014) (lf 3424537) (lf 3424537))) (node (node (lf 100067236446375) (lf 7379409283991684235292) (lf 100067236446375) (lf 100067236446375)) (node (lf 113812943986823) (lf 88520215658510) (lf 113812943986823) (lf 113812943986823)) (node (lf 16107765928) (lf 693631310173995020) (lf 16107765928) (lf 16107765928)) (node (lf 3195211) (lf 765696606296424474) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 1138823) (lf 3375437) (lf 9002902905366661087258) (lf 1138823)) (node (lf 22542605918217) (lf 8043492070646436053020) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661167575174) (lf 1157509776159227918) (lf 117661167575174) (lf 117661167575174)) (node (lf 1925291) (lf 909804095509004300) (lf 1925291) (lf 1925291))) (node (node (lf 112710479093899) (lf 3359103) (lf 909818391442309158) (lf 112710479093899)) (node (lf 96218744414351) (lf 6862972508620426952734) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965261) (lf 141304022384662) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511255) (lf 693632409685622798) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30238650343447) (lf 9298140877041540218896) (lf 1108019656671527020) (lf 30238650343447)) (node (lf 16577454263) (lf 9150548925446248644652) (lf 16577454263) (lf 16577454263)) (node (lf 5973401685) (lf 1107994370789785670) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 137447140933652) (lf 2089087) (lf 2089087))) (node (node (lf 121506572230797) (lf 9297942723055982067736) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 9372063014101892137072) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1098953083653898248) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 891802890870751254) (lf 3244315) (lf 3244315)))) (node (node (node (lf 891803995215036551) (lf 3539287) (lf 7305658340891777351716) (lf 891803995215036551)) (node (lf 1400875) (lf 7527055294175667142684) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1157562552718147598) (lf 1663051) (lf 1663051)) (node (lf 17114734799) (lf 1125976880844029964) (lf 17114734799) (lf 17114734799))) (node (node (lf 96216999387275) (lf 6715317483540607893520) (lf 9002902914162754109482) (lf 96216999387275)) (node (lf 7583703081) (lf 8043618172535514284062) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846528083) (lf 1107974029354909722) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144050111280234678) (lf 6051225688587089690638) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 84628054252200188107194376) (lf 6198817661073102192664) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622839) (lf 9371765743541136310324) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 1108000967859552338) (lf 14564270233) (lf 14564270233)) (node (lf 2105597) (lf 90167201529876) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614550765582) (lf 9150404799263056248856) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292319) (lf 141296371154952) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 738665112927502344) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 909820588183601174) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92918464454791) (lf 3375473) (lf 891802893421166628) (lf 92918464454791)) (node (lf 59926403964965) (lf 9297996768450533867548) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249052440094493458444) (lf 111059332055060) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974481) (lf 9224110704167666089996) (lf 1974481) (lf 1974481))) (node (node (lf 1187857) (lf 7895963147455695224848) (lf 9224471008630530801706) (lf 1187857)) (node (lf 16308936851) (lf 9371927861033094037534) (lf 16308936851) (lf 16308936851)) (node (lf 12544308438262711230484) (lf 1125990077601628196) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1702429936701104218) (lf 747675610717143054) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 87421711769739) (lf 6346436649659320827928) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685107371) (lf 9372080996614564446262) (lf 12685107371) (lf 12685107371)) (node (lf 121510733373595) (lf 6124949611188743929864) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 1107978974740693012) (lf 3449251) (lf 3449251))) (node (node (lf 1319065) (lf 9298059816646293913624) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 1157503178955145228) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 9076563770976462258184) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457325) (lf 1126015363751493654) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11476787339) (lf 3506553) (lf 9076897052742051069988) (lf 11476787339)) (node (lf 846773498580123788) (lf 9372026939125384740892) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448463) (lf 141298384551958) (lf 14027448463) (lf 14027448463)) (node (lf 8121131061) (lf 891789699281633292) (lf 8121131061) (lf 8121131061))) (node (node (lf 7674638256168252850316) (lf 8043600150440423374864) (lf 945866979670638666) (lf 7674638256168252850316)) (node (lf 16443187381) (lf 7527055302971760164908) (lf 16443187381) (lf 16443187381)) (node (lf 65427317907479) (lf 945849391041364010) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727732084845) (lf 9076743918260092289038) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618172539944263818) (lf 7379472332187444281368) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094074925) (lf 9372081006510169096264) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 693629111150739464) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 134148204101652) (lf 3440913) (lf 3440913))) (node (node (lf 1368103) (lf 8855419023669752184856) (lf 1368103) (lf 1368103)) (node (lf 14228750536) (lf 909815644810723340) (lf 14228750536) (lf 14228750536)) (node (lf 1990891) (lf 1107960283043561480) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 6272640667264605274138) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 872488965) (lf 3359055) (lf 909811794372542490) (lf 872488965)) (node (lf 92919941079177) (lf 9371657643955939688476) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399367) (lf 765700456868823054) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 1107962482066096140) (lf 8389533805) (lf 8389533805))) (node (node (lf 112711552966797) (lf 3506559) (lf 9002956955159259398182) (lf 112711552966797)) (node (lf 11745452175) (lf 6862999530218191224862) (lf 11745452175) (lf 11745452175)) (node (lf 7583965201) (lf 1157516374034399258) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 909805195020632078) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1252030385236410391) (lf 5829873772398985314328) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1515577) (lf 9372026947921477763116) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 945866983227408458) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893308837950) (lf 891797393312530452) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1302559) (lf 7527082313574408159256) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 88520216551438) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 6272586614173472079880) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1098968476816801814) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133315338245) (lf 3318163) (lf 9002758795676143108132) (lf 40133315338245)) (node (lf 163831125213227) (lf 6863008536317934354460) (lf 163831125213227) (lf 163831125213227)) (node (lf 181425459003467) (lf 84671052595220) (lf 181425459003467) (lf 181425459003467)) (node (lf 17114685615) (lf 7453178237092054122508) (lf 17114685615) (lf 17114685615))) (node (node (lf 96217938927759) (lf 7895909104260166680592) (lf 909820590465564714) (lf 96217938927759)) (node (lf 11879702673) (lf 9371783745845017919518) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 765702107411333156) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445950812216) (lf 693632415188598798) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972878685320454280) (lf 6715326495137909162008) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416524441) (lf 9298122882434240004148) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978075) (lf 134151224066156) (lf 67626206978075) (lf 67626206978075)) (node (lf 3187075) (lf 765703198936973332) (lf 3187075) (lf 3187075))) (node (node (lf 855771900802187406) (lf 7527109335172172431384) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 17114325151) (lf 765700456466169864) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 6272640657369000624136) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 1107978974740693014) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261177481) (lf 3482023) (lf 7748542328248197529636) (lf 110512261177481)) (node (lf 90671650296583557193433100) (lf 8043699236229295472668) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980237) (lf 10805411860) (lf 13758980237) (lf 13758980237)) (node (lf 16443662547) (lf 747674511205515276) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175837705) (lf 7527046280379342618640) (lf 9076707920249398837318) (lf 26939175837705)) (node (lf 16308986003) (lf 9372080983420424912926) (lf 16308986003) (lf 16308986003)) (node (lf 16443449557) (lf 1157533967026012198) (lf 16443449557) (lf 16443449557)) (node (lf 140204713140459) (lf 765690009226657806) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 120407060603027) (lf 6862945483724127797272) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325083) (lf 9298077849736501100602) (lf 12819325083) (lf 12819325083)) (node (lf 122610245001371) (lf 9076428662987640897544) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 108858899480596) (lf 3383707) (lf 3383707))) (node (node (lf 3020234789) (lf 9298077831044803428376) (lf 3020234789) (lf 3020234789)) (node (lf 1548465) (lf 88520081457164) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 9002902895471056437256) (lf 2105567) (lf 2105567)) (node (lf 3522863) (lf 1108019656671526934) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13624500363) (lf 3219847) (lf 7453250308979743342630) (lf 13624500363)) (node (lf 26941189349415) (lf 6641584558137745408030) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439694991) (lf 141300532297750) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905641320629) (lf 9002920912068589207564) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161240211) (lf 9297996761853464100880) (lf 1098989367538319434) (lf 14161240211)) (node (lf 1098981675520925860) (lf 7896026213243641315372) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804250415315) (lf 1098971778372239402) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727731888189) (lf 9076897040647423164430) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 15944730714125) (lf 8043555118842196099096) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107757) (lf 9372081008709192351820) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 891787497707831304) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 1126034055449444372) (lf 3178773) (lf 3178773))) (node (node (lf 161631833489447) (lf 9372062965723380514840) (lf 161631833489447) (lf 161631833489447)) (node (lf 1630279) (lf 141296640294924) (lf 1630279) (lf 1630279)) (node (lf 958501) (lf 9224479997138087886856) (lf 958501) (lf 958501)) (node (lf 3227975) (lf 747682207786909722) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 2483134469) (lf 3227987) (lf 9002956948562189631514) (lf 2483134469)) (node (lf 12416524455) (lf 6862963500321660567580) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 945844441963970574) (lf 14027399367) (lf 14027399367)) (node (lf 62129722466349) (lf 747674506507763724) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828892453707914) (lf 7526956208386795044880) (lf 1107976775717978150) (lf 918828892453707914)) (node (lf 7010555477762724118670) (lf 7896026205547059920926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448465) (lf 1157533966220705818) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 1107963581577723918) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1253401) (lf 6862891440528599253016) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 9371783754641110941742) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 1098989370558283850) (lf 14564384981) (lf 14564384981)) (node (lf 17114587327) (lf 1098962979258581012) (lf 17114587327) (lf 17114587327))) (node (node (lf 34636696870927) (lf 9371756720948718764056) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 137449759055994) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 9002704737087451774984) (lf 6376087583) (lf 6376087583)) (node (lf 3490077) (lf 891803990382395414) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 7453250307880231714852) (lf 22541666230281)) (node (lf 129205167038635) (lf 7379535384781250838556) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416439435) (lf 141298250317844) (lf 120410416439435) (lf 120410416439435)) (node (lf 139654084772014) (lf 6125057699778824273932) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 113810124955783) (lf 6346391609265000529936) (lf 945849387484594218) (lf 113810124955783)) (node (lf 11879653521) (lf 7896134291938117009438) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970819895442) (lf 891802894830452772) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16712130777) (lf 7453223274187839537166) (lf 16712130777) (lf 16712130777))) (node (node (lf 50029859676187) (lf 7600770210677578252312) (lf 50029859676187) (lf 50029859676187)) (node (lf 67624059232299) (lf 9371864823832450269238) (lf 67624059232299) (lf 67624059232299)) (node (lf 50033349713947) (lf 141304022384748) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 91266713174036) (lf 3252619) (lf 3252619))) (node (node (lf 999903581619609742) (lf 9297996766251510611992) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 516145) (lf 945844441561317384) (lf 516145) (lf 516145)) (node (lf 17114587295) (lf 747672312182259720) (lf 17114587295) (lf 17114587295)) (node (lf 3162411) (lf 1126008766681628694) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900812294115631238) (lf 3252619) (lf 9224281854147646013476) (lf 900812294115631238)) (node (lf 103915460059301) (lf 8043708243428550230044) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 135250735710228) (lf 1695823) (lf 1695823)) (node (lf 2023667) (lf 7453250294686092181516) (lf 2023667) (lf 2023667))) (node (node (lf 82209907356971112272592904) (lf 9150359758868735950864) (lf 9076743949046417866822) (lf 82209907356971112272592904)) (node (lf 133053390684306) (lf 8043618178033072422952) (lf 133053390684306) (lf 133053390684306)) (node (lf 48934106587207) (lf 141298385125414) (lf 48934106587207) (lf 48934106587207)) (node (lf 138004481663163) (lf 9002902898769591320590) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 102815008776339) (lf 7822176175558769311768) (lf 102815008776339) (lf 102815008776339)) (node (lf 16845856939) (lf 9298122885732774887482) (lf 16845856939) (lf 16845856939)) (node (lf 138003407790235) (lf 6124958618387998687240) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195149) (lf 945866977925742612) (lf 3195149) (lf 3195149))) (node (node (lf 3020201989) (lf 8043708241229526974488) (lf 3020201989) (lf 3020201989)) (node (lf 1515681) (lf 738678858970333196) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 909801898767892488) (lf 2105565) (lf 2105565)) (node (lf 3359035) (lf 6272631660065350516762) (lf 3359035) (lf 3359035)))) (node (node (node (lf 24740957921293) (lf 3342715) (lf 9224137740059081523238) (lf 24740957921293)) (node (lf 34637770711055) (lf 7527028273677414498334) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893165199) (lf 141301337702422) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028021) (lf 9002956940865608237068) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46731190542357) (lf 8043699229632225706000) (lf 9224471026222716846154) (lf 46731190542357)) (node (lf 34638307581975) (lf 7600977387255553949740) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1125993376136511530) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672121417788) (lf 91262015422484) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069837) (lf 6862972505321892069400) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107357) (lf 9372081013107238862932) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 1098953083653881864) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 765696601867108374) (lf 3277079) (lf 3277079))) (node (node (lf 100616656707719) (lf 6420178592157042720796) (lf 100616656707719) (lf 100616656707719)) (node (lf 179226167279687) (lf 1157560353560641548) (lf 179226167279687) (lf 179226167279687)) (node (lf 16711753897) (lf 639588120148426764) (lf 16711753897) (lf 16711753897)) (node (lf 3424585) (lf 7305676349792728727578) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 13355786375) (lf 3391829) (lf 1125984577426128922) (lf 13355786375)) (node (lf 101716168319113) (lf 8043555121041219354652) (lf 101716168319113) (lf 101716168319113)) (node (lf 1777865) (lf 1098966829294845966) (lf 1777865) (lf 1777865)) (node (lf 13429788193594314162220) (lf 945832893064855564) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 43432789811215) (lf 9297843639466133225488) (lf 9224480013630762303526) (lf 43432789811215)) (node (lf 3288703017) (lf 7527109338470707314718) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 1157540563290570778) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371822294) (lf 909805195020648462) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 48929945346057) (lf 7895909108658213191704) (lf 48929945346057) (lf 48929945346057)) (node (lf 8120639513) (lf 9371927869829187059758) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 115459526328402) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 765702099425329172) (lf 1056893) (lf 1056893))) (node (node (lf 52228882882575) (lf 7600878297068635340824) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 1157503178686709768) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 6272631650169745866760) (lf 8523604047) (lf 8523604047)) (node (lf 3490079) (lf 1098969576328445974) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061028098951421956) (lf 3178861) (lf 9076563786369625047076) (lf 9740061028098951421956)) (node (lf 1053944578930204810) (lf 7896044218846057807900) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1053962173263995018) (lf 141298653020180) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1974385) (lf 7748371178268217606156) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 7895918111459421437968) (lf 1098971775352274986) (lf 7600842263877932630150)) (node (lf 12282405011) (lf 8043744273325080887326) (lf 12282405011) (lf 12282405011)) (node (lf 51132995624981) (lf 1157536165915082788) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827377979483) (lf 9076536752677232869390) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1270064574955225115) (lf 8855148807692109463576) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 67623924883483) (lf 9298122883533751631926) (lf 67623924883483) (lf 67623924883483)) (node (lf 104576584825608357357961242) (lf 1126035157578367094) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 909820588183601172) (lf 3318163) (lf 3318163))) (node (node (lf 270361) (lf 7896107267041817853976) (lf 270361) (lf 270361)) (node (lf 466993) (lf 1107974028146950152) (lf 466993) (lf 466993)) (node (lf 1056863) (lf 7453250292487068925960) (lf 1056863) (lf 1056863)) (node (lf 3309867) (lf 1107996566926999574) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10403029131) (lf 3408249) (lf 9224317882944665042980) (lf 10403029131)) (node (lf 103915460010125) (lf 8855419025868775440412) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322848423588720623686) (lf 141297579147286) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 2007157) (lf 9076563773175485513740) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 7895990169053459496976) (lf 1126008766681940038) (lf 79724190736521)) (node (lf 11363464596172608667668) (lf 9298059825442386935848) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 52232641470487) (lf 891806195512819754) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372081034554964132026) (lf 9002920913168100835342) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120409073868939) (lf 9150341748868272947224) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548349) (lf 9298140900131284402234) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 639585921125171208) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 1126010965704917012) (lf 3211535) (lf 3211535))) (node (node (lf 98967590600869) (lf 7896161310237346398232) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105505) (lf 765700456734605324) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 945830695786921992) (lf 1777825) (lf 1777825)) (node (lf 3375425) (lf 738675008532152346) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217805837) (lf 3441021) (lf 9002902911963730853926) (lf 42334217805837)) (node (lf 11879702699) (lf 7527046288075924013086) (lf 11879702699) (lf 11879702699)) (node (lf 5436465225) (lf 134151224066070) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982863540) (lf 9076897039547911536652) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10182836931263069331460) (lf 7896134284241535614992) (lf 1126015363751706706) (lf 10182836931263069331460)) (node (lf 12416639143) (lf 9298086849239174463532) (lf 12416639143) (lf 12416639143)) (node (lf 1108004270019068102) (lf 1157540566243360838) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609606975676) (lf 115454224023572) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663781805736280084) (lf 7822203197156533583896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 9372026971011221946454) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 747672307484508168) (lf 16980353243) (lf 16980353243)) (node (lf 3473689) (lf 1107970178647539734) (lf 3473689) (lf 3473689))) (node (node (lf 95668787273862) (lf 7526983236581629083676) (lf 95668787273862) (lf 95668787273862)) (node (lf 118210990497927) (lf 141296773791758) (lf 118210990497927) (lf 118210990497927)) (node (lf 16644636840) (lf 738667307118788620) (lf 16644636840) (lf 16644636840)) (node (lf 3244363) (lf 9076563780872066908186) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 1204359) (lf 3391821) (lf 9076689881661633511450) (lf 1204359)) (node (lf 10920724719606218129416) (lf 8855148809891132719132) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 117661570228358) (lf 738678859104550926) (lf 117661570228358) (lf 117661570228358)) (node (lf 16846250187) (lf 945832893064839180) (lf 16846250187) (lf 16846250187))) (node (node (lf 112711552835723) (lf 3383707) (lf 9002920926362240368678) (lf 112711552835723)) (node (lf 11745452199) (lf 7379481342685233922078) (lf 11745452199) (lf 11745452199)) (node (lf 5436448785) (lf 738678859909857306) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511223) (lf 738668406630416398) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47830836387863) (lf 9371927853336512643088) (lf 1126034055449444460) (lf 47830836387863)) (node (lf 16577388711) (lf 9298122878036193493036) (lf 16577388711) (lf 16577388711)) (node (lf 8120901719) (lf 1157560357452955718) (lf 8120901719) (lf 8120901719)) (node (lf 14093889002893577470014) (lf 738675003700232212) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 990895282853224602) (lf 9371729699350954491928) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228341815) (lf 9372081028500401651824) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 1107960283042856968) (lf 16980353229) (lf 16980353229)) (node (lf 3277083) (lf 909817289648668694) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3359067) (lf 7453232293481722200100) (lf 1122313)) (node (lf 32438747504683) (lf 7600842270470639566876) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 10804707348) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114734767) (lf 6051225687487578062860) (lf 17114734767) (lf 17114734767))) (node (node (lf 87420906365063) (lf 6862891436130552741904) (lf 9076689890457726533674) (lf 87420906365063)) (node (lf 7583703057) (lf 8855274911780210950174) (lf 7583703057) (lf 7583703057)) (node (lf 185823237144659) (lf 1157560354500165658) (lf 185823237144659) (lf 185823237144659)) (node (lf 2039929) (lf 7305604285601620901902) (lf 2039929) (lf 2039929))) (node (node (lf 101165808427144) (lf 6346391613663047041048) (lf 101165808427144) (lf 101165808427144)) (node (lf 12416622761) (lf 8043618184630142189620) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 1157560358258262098) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 1098968476816801812) (lf 2105593) (lf 2105593))) (node (node (lf 105014032031887) (lf 9297978751853001097240) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325175) (lf 725164211529007112) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 9002749773083725561864) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 945849385739436054) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110510650499207) (lf 3408241) (lf 9002902910864219226148) (lf 110510650499207)) (node (lf 59926403964941) (lf 9371783744745506291740) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124504285802504204) (lf 141300800765972) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1974449) (lf 6272640659568023879692) (lf 1974449) (lf 1974449))) (node (node (lf 9346855575561) (lf 6420241635954756255760) (lf 7748542346939895201862) (lf 9346855575561)) (node (lf 12550856851) (lf 9298239963929923944478) (lf 12550856851) (lf 12550856851)) (node (lf 14564368595) (lf 1157562554194542628) (lf 14564368595) (lf 14564368595)) (node (lf 1702429936701104186) (lf 9002758783581515202574) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 102815008792731) (lf 6420223625954293252120) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107355) (lf 8043681238323460374586) (lf 12685107355) (lf 12685107355)) (node (lf 122610245066955) (lf 7748263089678137262088) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 1125993373518610452) (lf 3482023) (lf 3482023))) (node (node (lf 1319057) (lf 9371846792941266337816) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 88520081440780) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 9224137723566407106568) (lf 1827037) (lf 1827037)) (node (lf 3506477) (lf 134148204101654) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13624270987) (lf 3539321) (lf 9224471005331995918372) (lf 13624270987)) (node (lf 846771849111306380) (lf 9372080982320913285148) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122609439695047) (lf 93469293232150) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528305913909) (lf 9076689873965052117004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850312) (lf 9371765723749927010320) (lf 9002956974950468698186) (lf 7674638256168252850312)) (node (lf 12685058213) (lf 8855220876281263800364) (lf 12685058213) (lf 12685058213)) (node (lf 65426780905495) (lf 1157540564364312618) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732084829) (lf 9224317870850037137422) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8043618171440365453450) (lf 7527046284777389129752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094074909) (lf 8043744298613848326220) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 738665108095533064) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 135247849947156) (lf 3457297) (lf 3457297))) (node (node (lf 30239724216359) (lf 9298140881439586730008) (lf 30239724216359) (lf 30239724216359)) (node (lf 1671368) (lf 945844441829752844) (lf 1671368) (lf 1671368)) (node (lf 1982698) (lf 1125974681821478920) (lf 1982698) (lf 1982698)) (node (lf 3522881) (lf 7305658335394219212826) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1409359877) (lf 3457359) (lf 9002920919765170602010) (lf 1409359877)) (node (lf 11342766245) (lf 6862945485923151052828) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 891801246435426318) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 1125976880844013580) (lf 7584194605) (lf 7584194605))) (node (node (lf 774704907479523466) (lf 3539327) (lf 9076743931454231822374) (lf 774704907479523466)) (node (lf 12819226791) (lf 8043591150937750011934) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 765700457674129434) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 945833992576466958) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1252047977422454807) (lf 6198808653873847435288) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825655861) (lf 9372080991117006307372) (lf 3825655861) (lf 3825655861)) (node (lf 8120901705) (lf 1157540566511796298) (lf 8120901705) (lf 8120901705)) (node (lf 17114816759) (lf 909811792090447892) (lf 17114816759) (lf 17114816759))) (node (node (lf 17044242358287) (lf 7600869289869380583448) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 88521021857818) (lf 4228309039) (lf 4228309039)) (node (lf 6376087639) (lf 7305604282303086018568) (lf 6376087639) (lf 6376087639)) (node (lf 3391773) (lf 1107975676205760534) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666164741) (lf 3375457) (lf 9076545771971115532324) (lf 22541666164741)) (node (lf 163831125229611) (lf 7896026204447548293148) (lf 163831125229611) (lf 163831125229611)) (node (lf 181425459019851) (lf 141297579147284) (lf 181425459019851) (lf 181425459019851)) (node (lf 15772278959) (lf 7748326142271943819276) (lf 15772278959) (lf 15772278959))) (node (node (lf 113810124955787) (lf 8043483056850111528976) (lf 9002920928561263624234) (lf 113810124955787)) (node (lf 11879686313) (lf 7527172388865490616350) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954121427) (lf 1157518573728776228) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13872528070710259286072) (lf 9002704740385986658318) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 972878685320454280) (lf 6862900447727854010392) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622825) (lf 9372026952319524274228) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905947) (lf 141303619682412) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 891803990382395412) (lf 3195139) (lf 3195139))) (node (node (lf 999887088878043278) (lf 7600896311467144855576) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 9371806279240076607646) (lf 891801246032773128) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967038111) (lf 7305658325498614562824) (lf 14967038111) (lf 14967038111)) (node (lf 3424553) (lf 909835981346619414) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261243017) (lf 3506545) (lf 909817291930681380) (lf 110512261243017)) (node (lf 90673421238059478307602444) (lf 9298077833243826683932) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432077) (lf 17247862804) (lf 14027432077) (lf 14027432077)) (node (lf 2007283) (lf 9002758782482003574796) (lf 2007283) (lf 2007283))) (node (node (lf 44531361882121) (lf 7600833256674315042832) (lf 9224281872839343685702) (lf 44531361882121)) (node (lf 102266796671122) (lf 7379508369780556333096) (lf 102266796671122) (lf 102266796671122)) (node (lf 16443482325) (lf 909818394999078950) (lf 16443482325) (lf 16443482325)) (node (lf 139105067163835) (lf 7453376396575170412558) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 102814874558603) (lf 7379454317788934766616) (lf 102814874558603) (lf 102814874558603)) (node (lf 16845889723) (lf 8043708259921224646714) (lf 16845889723) (lf 16845889723)) (node (lf 138003407855819) (lf 639585915219591176) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178761) (lf 1098987168514752532) (lf 3178761) (lf 3178761))) (node (node (lf 3557105701) (lf 9371864807339775852568) (lf 3557105701) (lf 3557105701)) (node (lf 1548449) (lf 141296639590412) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 9076689871766028861448) (lf 1826977) (lf 1826977)) (node (lf 3391797) (lf 1126034055449444374) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7453250302387237781643) (lf 3244411) (lf 7748398214159633039398) (lf 7453250302387237781643)) (node (lf 34637770743847) (lf 6715371534432717832222) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893197967) (lf 111061479538710) (lf 13893197967) (lf 13893197967)) (node (lf 139104664576213) (lf 9076707888363561631756) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1728659) (lf 9371783738148436525072) (lf 1107996566927278154) (lf 1728659)) (node (lf 1499191) (lf 9371765739143089799212) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 1157559256062263338) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727329366109) (lf 9224480000436622770190) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537051025429) (lf 9150359763266782461976) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107741) (lf 9372026966613175435342) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 909801896485748744) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 1126035154961088532) (lf 3277077) (lf 3277077))) (node (node (lf 161631833538599) (lf 9372080980121890029592) (lf 161631833538599) (lf 161631833538599)) (node (lf 47834058006599) (lf 1098966829160628236) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712081609) (lf 639588114242846732) (lf 16712081609) (lf 16712081609)) (node (lf 3260743) (lf 9002758790178584969242) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 2483200005) (lf 3277139) (lf 9076743924857162055706) (lf 2483200005)) (node (lf 11342766217) (lf 7527046286976412385308) (lf 11342766217) (lf 11342766217)) (node (lf 13490512009) (lf 1157540562485264398) (lf 13490512009) (lf 13490512009)) (node (lf 8389500973) (lf 765688905285681164) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828892453732493) (lf 7600743184681767469072) (lf 1125991174495895590) (lf 918828892453732493)) (node (lf 3288719405) (lf 8043600158137004769310) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 909815645750247450) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 1125977980355641358) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 13745439023113) (lf 7379400274593406222360) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639541) (lf 9298077843139431333934) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 1157559258209747018) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 1107970178647539732) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52228882915343) (lf 6863008534118911098904) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 725156514947497992) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 9076491713382424199176) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 909818389160312854) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 7748398213060121411620) (lf 40133852274697)) (node (lf 837765199746654346) (lf 7527109337371195686940) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1053962173398221003) (lf 91270269943828) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131957100495022) (lf 6272631652368769122316) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 113811198697607) (lf 6862900443329807499280) (lf 9002956957358282653738) (lf 113811198697607)) (node (lf 16174686377) (lf 8043708244528061857822) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970954113170) (lf 1157533966891794468) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130745) (lf 7748371179367729233934) (lf 16712130745) (lf 16712130745))) (node (node (lf 50031738724379) (lf 7822131139562495524888) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232283) (lf 9371900852629469298742) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072694811) (lf 1108019657409740916) (lf 67626072694811) (lf 67626072694811)) (node (lf 3260675) (lf 1098969576328445972) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 9371783742546483036184) (lf 1318945) (lf 1318945)) (node (lf 499769) (lf 88519813726216) (lf 499769) (lf 499769)) (node (lf 778333) (lf 9002758780282980319240) (lf 778333) (lf 778333)) (node (lf 3195179) (lf 945866977925742614) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900812294652502150) (lf 3309943) (lf 945846088949710884) (lf 900812294652502150)) (node (lf 95119232770189) (lf 8043744272225569259548) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523139655) (lf 141303753916436) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 7748398199865981878284) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 9297933711458680799248) (lf 9224317901636362715206) (lf 82209907429036952849072140)) (node (lf 133053390700690) (lf 7822320299542938452008) (lf 133053390700690) (lf 133053390700690)) (node (lf 48934106587159) (lf 1157559255793827878) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372081034555501134042) (lf 9224263827654508593166) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 120407194820755) (lf 7895963151853741735960) (lf 120407194820755) (lf 120407194820755)) (node (lf 16845856923) (lf 9371909862027747311674) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029675210) (lf 7305550239107557474312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 111057922768916) (lf 3244301) (lf 3244301))) (node (node (lf 3557072901) (lf 9150512885654113337368) (lf 3557072901) (lf 3557072901)) (node (lf 2105529) (lf 1157515273583230988) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 9002920909869565952008) (lf 1810593) (lf 1810593)) (node (lf 3506491) (lf 7305649328194964455450) (lf 3506491) (lf 3506491)))) (node (node (node (lf 42333143965709) (lf 3375485) (lf 7453376409769309945894) (lf 42333143965709)) (node (lf 11142112670088899641358) (lf 7895963155152276619294) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972559) (lf 7248027670) (lf 14966972559) (lf 14966972559)) (node (lf 136905641074869) (lf 9076743917160580661260) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801155093) (lf 9150503874056812068880) (lf 9224480033421971603530) (lf 46732801155093)) (node (lf 65425170161687) (lf 8043699245025388494892) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076798002144061571270) (lf 1157562554597195818) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792886373586534460) (lf 93461307113492) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 7379481339386699038744) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 9298140915524447191126) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 1107960283042840584) (lf 8389369885) (lf 8389369885)) (node (lf 3326231) (lf 909811792090447894) (lf 3326231) (lf 3326231))) (node (node (lf 100617059360903) (lf 6641539521041959993372) (lf 100617059360903) (lf 100617059360903)) (node (lf 179226167328839) (lf 1125988426924900364) (lf 179226167328839) (lf 179226167328839)) (node (lf 16644964552) (lf 9002650696090946486284) (lf 16644964552) (lf 16644964552)) (node (lf 3457353) (lf 7453250302382673575962) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 11208351879) (lf 3424597) (lf 9076897047244492931098) (lf 11208351879)) (node (lf 12416524453) (lf 9371720694350722990108) (lf 12416524453) (lf 12416524453)) (node (lf 14564270217) (lf 1107974028549603342) (lf 14564270217) (lf 14564270217)) (node (lf 17114734827) (lf 76973061881868) (lf 17114734827) (lf 17114734827))) (node (node (lf 43433863553039) (lf 5829873768000938803216) (lf 7453376411968333201450) (lf 43433863553039)) (node (lf 3288702993) (lf 7600896314765679738910) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 88521021685786) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371822262) (lf 78072573509646) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 31337759285257) (lf 8043483061248158040088) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639157) (lf 9298239972726016966702) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 141301337915474) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 891802890870751252) (lf 1056889) (lf 1056889))) (node (node (lf 86441664234464075638292494) (lf 7822239225953552613400) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819325087) (lf 88519813005320) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 7305649318299359805448) (lf 6375989279) (lf 6375989279)) (node (lf 3522847) (lf 1107976775717404694) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205143287027277828) (lf 3309933) (lf 9224137738959569895460) (lf 9740205143287027277828)) (node (lf 1053944579064422538) (lf 8043618171436002656284) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1053962173398212746) (lf 108862456250388) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13577380161132188794928) (lf 738667311950757900) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7600842271574581174410) (lf 8043492064049366286352) (lf 1107978974741233706) (lf 7600842271574581174410)) (node (lf 16308953269) (lf 8855419026968287068190) (lf 16308953269) (lf 16308953269)) (node (lf 64327135158293) (lf 1157540563961659428) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979451) (lf 9224110705267177717774) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1270064576834273307) (lf 9150296712871999160344) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 11585104751533025091626) (lf 9371909859828724056118) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 104576584825608357357895706) (lf 1157562559697469558) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326211) (lf 945849385739436052) (lf 3326211) (lf 3326211))) (node (node (lf 270353) (lf 8043681219631762702360) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 1157560353292206088) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 7748398197666958622728) (lf 761945) (lf 761945)) (node (lf 3326251) (lf 1126010965704917014) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11476770955) (lf 3424633) (lf 1098968476817391652) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 9150566931048665137180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322848423588720590862) (lf 90170758299670) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8389599349) (lf 9224137725765430362124) (lf 8389599349) (lf 8389599349))) (node (node (lf 97316511015053) (lf 8043564121643404345360) (lf 9076897071433748742214) (lf 97316511015053)) (node (lf 11363716799950966136868) (lf 7896134297435675148328) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426781003847) (lf 1157533967294447658) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298289549712696230074) (lf 9224281842053018107918) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6862900449933387776138) (lf 9297915701458217795608) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094124085) (lf 9371927876426256826426) (lf 4094124085) (lf 4094124085)) (node (lf 9224362949183415074970) (lf 9002650693891923230728) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 115455969345556) (lf 3244303) (lf 3244303))) (node (node (lf 11544101029) (lf 8043744270026546003992) (lf 11544101029) (lf 11544101029)) (node (lf 9445588753034933305504) (lf 1157518572118163468) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 9002956938666584981512) (lf 2105553) (lf 2105553)) (node (lf 3408193) (lf 9002749782979330211866) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9887652997286160605188) (lf 3473789) (lf 9076689888258703278118) (lf 9887652997286160605188)) (node (lf 97318524477583) (lf 7600833264370896437278) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965263) (lf 135250735710230) (lf 7583965263) (lf 7583965263)) (node (lf 1117027414004367540) (lf 9224470992137856385036) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10182981046451145187332) (lf 8043708236831480463376) (lf 9076897078030818508882) (lf 10182981046451145187332)) (node (lf 16577405111) (lf 9371873825534146887724) (lf 16577405111) (lf 16577405111)) (node (lf 1108007568621101254) (lf 108862456561734) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445872513900345000124) (lf 7247937556) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736280076) (lf 7895990173451506008088) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 9372081014206750490710) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 891787497707847688) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 1125984577425457174) (lf 3490073) (lf 3490073))) (node (node (lf 100066833784966) (lf 7600770212876601507868) (lf 100066833784966) (lf 100066833784966)) (node (lf 118211393151111) (lf 88520215674894) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355549610152) (lf 747674506507747340) (lf 136355549610152) (lf 136355549610152)) (node (lf 3260747) (lf 7453376403172240179226) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 1204363) (lf 3457357) (lf 9224263834251578359834) (lf 1204363)) (node (lf 97318121824421) (lf 9150296715071022415900) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 1157515273717448718) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 76973061865484) (lf 16846250155) (lf 16846250155))) (node (node (lf 95118293082253) (lf 3441023) (lf 9224281855247157641254) (lf 95118293082253)) (node (lf 105015105904783) (lf 8043564129339985739806) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965257) (lf 1157515274522755098) (lf 7583965257) (lf 7583965257)) (node (lf 66528440148023) (lf 747675606019375118) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447000599) (lf 9372026932528314974224) (lf 1126035154961088620) (lf 47832447000599)) (node (lf 135802505322663) (lf 9371909854331165917228) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401625) (lf 1126008769299300422) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186634616894) (lf 747682203089190932) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8117414157133615939724) (lf 6715425574329711493144) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 9372081032898448162936) (lf 4228341807) (lf 4228341807)) (node (lf 14832738461) (lf 6051225685288554807304) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 945846087204503574) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 7748380198661611896868) (lf 13745036271621)) (node (lf 1342104577880981547) (lf 8043564128240474112028) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486237360290627659) (lf 17247158292) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16174932143) (lf 6125012663782550487052) (lf 16174932143) (lf 16174932143))) (node (node (lf 96216999387271) (lf 7526974222785304559632) (lf 9224263843047671382058) (lf 96216999387271)) (node (lf 11879702701) (lf 9150422816960100646942) (lf 11879702701) (lf 11879702701)) (node (lf 185823505580115) (lf 1125988427864424474) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440393817) (lf 7453178238191565750286) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 118757994471560) (lf 6420178589958019465240) (lf 118757994471560) (lf 118757994471560)) (node (lf 12416622745) (lf 9371864822732938641460) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 1126015366369067090) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 1107975676205760532) (lf 2105585) (lf 2105585))) (node (node (lf 122606218076303) (lf 9371765728147973521432) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 738678858701897736) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 9076536749378697986056) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 93465736462358) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187370119) (lf 3441009) (lf 9076689887159191650340) (lf 110511187370119)) (node (lf 59926403915789) (lf 8043681221830785957916) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432139) (lf 115459526115348) (lf 14027432139) (lf 14027432139)) (node (lf 16577896691) (lf 7305658327697637818380) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 6715389541134645952528) (lf 909835983628353606) (lf 26939175854089)) (node (lf 16308986039) (lf 9372026940224896368670) (lf 16308986039) (lf 16308986039)) (node (lf 14832804051) (lf 765703206922960934) (lf 14832804051) (lf 14832804051)) (node (lf 1702428837122097210) (lf 9076545759876487626766) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 120407194837147) (lf 6641584554839210524696) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399583387) (lf 8043699252721969889338) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003676356819) (lf 630578721870413832) (lf 138003676356819) (lf 138003676356819)) (node (lf 3514795) (lf 909835981346619412) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 7600977376260437671960) (lf 1351717) (lf 1351717)) (node (lf 2105535) (lf 76974471151628) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 7453376393276635529224) (lf 1827033) (lf 1827033)) (node (lf 3440943) (lf 135247849947158) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11476885643) (lf 3187075) (lf 9224480012531250675748) (lf 11476885643)) (node (lf 846773498580074636) (lf 6346436652957855711262) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893198023) (lf 141298653020182) (lf 13893198023) (lf 13893198023)) (node (lf 8389566517) (lf 7748542315054057996300) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638256168252833928) (lf 7527109330774125920272) (lf 9076743951245441122378) (lf 7674638256168252833928)) (node (lf 16443220149) (lf 9297942734051098345516) (lf 16443220149) (lf 16443220149)) (node (lf 103367511432038939215151174) (lf 93469293772842) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727732019293) (lf 1098956382189486094) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8043618172539877081226) (lf 7600833261072361553944) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107765) (lf 9372026965513663807564) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 747672307484491784) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 137447141638164) (lf 3490065) (lf 3490065))) (node (node (lf 1324087980348211239) (lf 9371927857734559154200) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1736904) (lf 1157540562351046668) (lf 1736904) (lf 1736904)) (node (lf 958573) (lf 9076897037348888281096) (lf 958573) (lf 958573)) (node (lf 3547567) (lf 7453232287984164061210) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 2483101701) (lf 3162451) (lf 9076707896060143026202) (lf 2483101701)) (node (lf 97318121824393) (lf 7379454319987958022172) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646791) (lf 1157533965415399438) (lf 1646791) (lf 1646791)) (node (lf 68727060930637) (lf 693631310174011404) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918820095555379338) (lf 5756068777307456864272) (lf 9224317884044176670758) (lf 918820095555379338)) (node (lf 11745419407) (lf 8855247890182446678046) (lf 11745419407) (lf 11745419407)) (node (lf 14027448521) (lf 1157518573057687578) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672243) (lf 78072573493262) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1252047979033067543) (lf 6346382606463792283672) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825655833) (lf 8043618181331607306286) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 111061479817290) (lf 5973286937) (lf 5973286937)) (node (lf 17114783967) (lf 945840589646282772) (lf 17114783967) (lf 17114783967))) (node (node (lf 34636696870935) (lf 7896017195049270280216) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 108862456733766) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 7453178234893030866952) (lf 6376087631) (lf 6376087631)) (node (lf 3440925) (lf 1125990074983677974) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852209157) (lf 3408225) (lf 9224119724561060380708) (lf 40133852209157)) (node (lf 102816082665643) (lf 8043600157037493141532) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 90170758299668) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114456239) (lf 9076491715581447454732) (lf 17114456239) (lf 17114456239))) (node (node (lf 113811198697611) (lf 9297861653864642740240) (lf 9076707904856236048426) (lf 113811198697611)) (node (lf 11879686289) (lf 8043681222930297585694) (lf 11879686289) (lf 11879686289)) (node (lf 981902380739747986) (lf 891802890870751265) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 13872528070710125068344) (lf 9224065669270903930894) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1269787) (lf 7379409281792660979736) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9372080995515052818484) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195803) (lf 141303753916524) (lf 67626341195803) (lf 67626341195803)) (node (lf 3219847) (lf 909818389160312852) (lf 3219847) (lf 3219847))) (node (node (lf 999903581619609754) (lf 7896044216647034552344) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 516157) (lf 1157533965012746248) (lf 516157) (lf 516157)) (node (lf 17114587343) (lf 7453232278088559411208) (lf 17114587343) (lf 17114587343)) (node (lf 3457321) (lf 108858899480598) (lf 3457321) (lf 3457321)))) (node (node (node (lf 756688309946753158) (lf 3539313) (lf 9002920925262728740900) (lf 756688309946753158)) (node (lf 97318390292645) (lf 9371864809538799108124) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738445) (lf 134151224066068) (lf 14832738445) (lf 14832738445)) (node (lf 16846348531) (lf 9224119711366920847372) (lf 16846348531) (lf 16846348531))) (node (node (lf 44533509398537) (lf 7895981161854204739600) (lf 945864780647383110) (lf 44533509398537)) (node (lf 133053390700724) (lf 7379517376979811090472) (lf 133053390700724) (lf 133053390700724)) (node (lf 1098999269854716114) (lf 945847192018108454) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204578791611) (lf 7748524301755060109326) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 120407060603019) (lf 7527028270378879615000) (lf 120407060603019) (lf 120407060603019)) (node (lf 105015911211163) (lf 8043735281518988918842) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 5682236760618164142088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 1107994367903711252) (lf 3211529) (lf 3211529))) (node (node (lf 2751766533) (lf 7822347312344609701912) (lf 2751766533) (lf 2751766533)) (node (lf 2105533) (lf 725164211797442572) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 9224263824355973709832) (lf 1810649) (lf 1810649)) (node (lf 3424565) (lf 1126035154961088534) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155085) (lf 3277179) (lf 765703203366191142) (lf 1155085)) (node (lf 25841409253391) (lf 6862945487022662680606) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966972615) (lf 141300800765974) (lf 14966972615) (lf 14966972615)) (node (lf 139104664576181) (lf 9224281840953506480140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15944596496389) (lf 7600977371862391160848) (lf 1126010965705195594) (lf 15944596496389)) (node (lf 31339772698647) (lf 7527109346167288709164) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068499) (lf 1107978977626996778) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727329366077) (lf 84664140349460) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237069845) (lf 6641611576436974796824) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107381) (lf 9372081009808703979598) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 945830694041583624) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 738675003700232214) (lf 3211543) (lf 3211543))) (node (node (lf 100617059377319) (lf 6198817663272125448220) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757857351) (lf 1157559254048997388) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16712081577) (lf 6051171644292049518604) (lf 16712081577) (lf 16712081577)) (node (lf 3293511) (lf 9076545766473557393434) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 9597689991) (lf 3293523) (lf 1098962979259252762) (lf 9597689991)) (node (lf 97318121808009) (lf 7600833263271384809500) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712329) (lf 88520216379406) (lf 1712329) (lf 1712329)) (node (lf 7315497005) (lf 891789696731103244) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 7895891089861657165840) (lf 9076897053841562697766) (lf 1171471)) (node (lf 3288719377) (lf 9297978755151535980574) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 1157536165243994138) (lf 16174948557) (lf 16174948557)) (node (lf 135805995245751) (lf 738668406630432782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31337759301653) (lf 7526974227183351070744) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825541145) (lf 8043708253324154880046) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 1107996569813041226) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 1125984577425457172) (lf 2105473) (lf 2105473))) (node (node (lf 52231030431771) (lf 7379517368183718068248) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 1157502079175065608) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 9224065665972369047560) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 945847186716147734) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 765702103854563364) (lf 40134926016521)) (node (lf 1053944579064430763) (lf 7600896313666168111132) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 981897982156300426) (lf 141298384551956) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139654084542638) (lf 7305649320498383061004) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 6420178585566483398790) (lf 7526983229984559317008) (lf 9076743933653255077930) (lf 6420178585566483398790)) (node (lf 16174686353) (lf 9298086841542593069086) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 909817295487451172) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 738668411462385678) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738740763) (lf 7895918115857467949080) (lf 50031738740763) (lf 50031738740763)) (node (lf 67624193450027) (lf 8043744286519220420662) (lf 67624193450027) (lf 67624193450027)) (node (lf 67626072629275) (lf 1126034058066739316) (lf 67626072629275) (lf 67626072629275)) (node (lf 3285391) (lf 1125991174495322132) (lf 3285391) (lf 3285391))) (node (node (lf 270367) (lf 7600959361861928157208) (lf 270367) (lf 270367)) (node (lf 499761) (lf 141296371859464) (lf 499761) (lf 499761)) (node (lf 778329) (lf 9224119709167897591816) (lf 778329) (lf 778329)) (node (lf 3244331) (lf 111057922768918) (lf 3244331) (lf 3244331)))) (node (node (node (lf 900812294652559497) (lf 3342711) (lf 9002956954059747770404) (lf 900812294652559497)) (node (lf 103915460059277) (lf 9298122869240100470812) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232104534087) (lf 137449758998548) (lf 52232104534087) (lf 52232104534087)) (node (lf 2056435) (lf 765688909715030028) (lf 2056435) (lf 2056435))) (node (node (lf 82209907429036952849072136) (lf 9371720687753653223440) (lf 1098987168515063878) (lf 82209907429036952849072136)) (node (lf 1482805) (lf 7896107275837910876200) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1125991177113255974) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372081034555501134010) (lf 7748542316153569624078) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 102815008776331) (lf 8043537104443686584344) (lf 102815008776331) (lf 102815008776331)) (node (lf 138001260044443) (lf 8855419042361449857082) (lf 138001260044443) (lf 138001260044443)) (node (lf 8191345281055680184474) (lf 7453124191697502322696) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293453) (lf 1098989367538040852) (lf 3293453) (lf 3293453))) (node (node (lf 10773132750418941878276) (lf 9298086838244058185752) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1450145) (lf 747686058225090572) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 9076707886164538376200) (lf 1777873) (lf 1777873)) (node (lf 3522875) (lf 7453223280784909303834) (lf 3522875) (lf 3522875)))) (node (node (node (lf 42334217707533) (lf 3391869) (lf 7748524314949199642662) (lf 42334217707533)) (node (lf 11142112669538808283150) (lf 8043537107742221467678) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8191291231262545068174) (lf 10805411862) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664330421) (lf 9224317869750525509644) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29139004465157) (lf 9298077826646756917264) (lf 1098993765584830546) (lf 29139004465157)) (node (lf 65424633159703) (lf 9371864818334892130348) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962176198) (lf 909835987185123398) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139105067245757) (lf 108856348950548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85835946946058649289785356) (lf 7527055291976643887128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685058221) (lf 9371927891819419615318) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 1125974681820758024) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 84669643309078) (lf 3408153) (lf 3408153))) (node (node (lf 819750800968704134) (lf 6862900449926877265948) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211393167559) (lf 1157562552583929868) (lf 118211393167559) (lf 118211393167559)) (node (lf 16644964520) (lf 76967290503180) (lf 16644964520) (lf 16644964520)) (node (lf 3539273) (lf 7748398207562563272730) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 13355835527) (lf 3359063) (lf 9224480007033692536858) (lf 13355835527)) (node (lf 11342749833) (lf 6715398554930970476572) (lf 11342749833) (lf 11342749833)) (node (lf 1646729) (lf 1157560353694859278) (lf 1646729) (lf 1646729)) (node (lf 16175161551) (lf 1098955282677153804) (lf 16175161551) (lf 16175161551))) (node (node (lf 43433863667727) (lf 6346382602065745772560) (lf 7748524317148222898218) (lf 43433863667727)) (node (lf 7583703085) (lf 7822257243650597011486) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 141297579819034) (lf 1728595) (lf 1728595)) (node (lf 1117028513516011702) (lf 1098956382188781582) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 84628054252200188107210772) (lf 9297861658262689251352) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639145) (lf 9372026949020989390894) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 1098993765584617505) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 909817289648668692) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550798358) (lf 7896026202248525037592) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 141296371138568) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 7453223270889304653832) (lf 8523603999) (lf 8523603999)) (node (lf 3309861) (lf 1125991174495322134) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083120300036) (lf 3342701) (lf 7453376408669798318116) (lf 9740205152083120300036)) (node (lf 1417261) (lf 8855274910680699322396) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 141300532297748) (lf 1679437) (lf 1679437)) (node (lf 1657395039200477232) (lf 9002749775282748817420) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7600842271574581174406) (lf 9297870661063897497616) (lf 1125993373519151146) (lf 7600842271574581174406)) (node (lf 12550840467) (lf 9150566932148176764958) (lf 12550840467) (lf 12550840467)) (node (lf 12544200349672429731860) (lf 141298250907684) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 68727731871803) (lf 7305658328797149446158) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1270064576834289691) (lf 9297870665461944008728) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 11585104751533025091610) (lf 9372026953419035902006) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510733439179) (lf 630578716099051528) (lf 121510733439179) (lf 121510733439179)) (node (lf 3350935) (lf 93465736462356) (lf 3350935) (lf 3350935))) (node (node (lf 1319071) (lf 8855337958876459368472) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 1125988426656464904) (lf 1564861) (lf 1564861)) (node (lf 1056861) (lf 765686710691774472) (lf 1056861) (lf 1056861)) (node (lf 3391789) (lf 115455969345558) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13624254603) (lf 3449251) (lf 1107975676206350372) (lf 13624254603)) (node (lf 846773498580123812) (lf 9298140883638609985564) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912858300559) (lf 141298250317846) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867093) (lf 7453376395475658784780) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059469) (lf 7527091316375616405520) (lf 9224471024023693590598) (lf 114908697059469)) (node (lf 93091568025198314593222676) (lf 9372026945722454507560) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 47834326425623) (lf 909820594022334506) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372076526007534436538) (lf 945833994321805326) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8043492070650799079562) (lf 9371702677753190219800) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124061) (lf 9372026955618059157562) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 9224011622776840503304) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375377) (lf 1098993765584617492) (lf 3375377) (lf 3375377))) (node (node (lf 12080971941) (lf 9150548914451132366872) (lf 12080971941) (lf 12080971941)) (node (lf 14295867593) (lf 891801246301208588) (lf 14295867593) (lf 14295867593)) (node (lf 1712289) (lf 9224317867551502254088) (lf 1712289) (lf 1712289)) (node (lf 3440961) (lf 9076536759274302636058) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9887797121270329483268) (lf 3506557) (lf 9224263840848648126502) (lf 9887797121270329483268)) (node (lf 11879702695) (lf 7895981169550786134046) (lf 11879702695) (lf 11879702695)) (node (lf 5436465169) (lf 141303753916438) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982617780) (lf 9224479999337111142412) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10182981059645284720644) (lf 9298113855443775946768) (lf 9224471030620763357266) (lf 10182981059645284720644)) (node (lf 135802102669479) (lf 8043744281021662281772) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 141300532609094) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606779068) (lf 134148203397140) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736230924) (lf 8043564126041450856472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091053) (lf 9298239996915272777818) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 909801896485765128) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 747687700647411734) (lf 3522841) (lf 3522841))) (node (node (lf 100067236438150) (lf 7822131141761518780444) (lf 100067236438150) (lf 100067236438150)) (node (lf 117661570236615) (lf 141296773808142) (lf 117661570236615) (lf 117661570236615)) (node (lf 2056427) (lf 765688905285664780) (lf 2056427) (lf 2056427)) (node (lf 3293515) (lf 7748524308352129875994) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p34824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c00451a58dc644928d1d15b0f45464e215915fa2b2204a892c13f0d8e1e1c41588708e57194c36245b589be457c1f94273801600342da8029004e063439582731bfe4494362518f8c1217928c6c42d235a1fe4198872f05aa1dbc176810aa24b194c70547a186da46e2362c6030bc91b0e429875c8b7718048cf43b98cae18142f242ef8c1210f2139c029004e063439585b502d2031c0de80c3012e0ee41348273013a16ec36287a1001a002c8d6842d06be1fe43fe872f0e6e1dbc437810d02160bbc8c791b90e961b0c44187190b2e1c2a3d0c027037a1e84216480b89b613542e147a1801a002c3fc87fd0e5e1cdc3b787850f411b1629385330a6e1b1402e880a8d8b00a4013872b03c6030c006800f004a0234362880a90770fc43f4881f8e5e1fe421446c584aa1b14273905b20ce1944004881f0045139e30384e6903f13c425a480b801a1e9e8c18f448f4304fc085835f067a463c3b9c8850fa51cae17b91a48b7705a4006800f235216ea362c0ed1e4116ee046808f0b7609542258f1e8b77112c79d44e786a608f222dc5ff0bc90ee6014818d237e44940148027031a463417b82ed0b6a05a4061800d001e114c1dc91b108b214dc0f487a70e6e1dcc08684d108b6000c02e84052141116e0468f3f04aa417c83086530d890ee601483b910761cac3d043b988a6139c1b683b9224a04d4293800f001600340de80c70b6a00a4013818d231a46cc17b82ed02d2030c22d842508b214cc29b861b0c76179c0f487a70e6e1dcc08684d10b76001c02e880b0c9a195c861480b896a42e485b86c58e1a1a8a2ddc08d0b760954362919b000a03b4401c40520811b1611782330c6916ee8d58f3888b715a4007800b001a06f40638029004e46348d982f305ee07a401380c7019206f400587a30f4e1cbc39b88690ee60434362858f08b6202c3a588031086470431f861a89cf44942b4800f001600340de80c70b6a00a4013818d231a46cc17982ef02d246e48c7817f0e961e343c8881f0e821d143ee8807234600a40c691bf0e3e17042dd8029004e06348c682f70192030c006800b001e47043d0872b1076186c8d884e723260432273c4590a66139a3d0c7a103d147062128442a24b00a40c69125237f02843ae87330f4a07a28d8d1a9011a023c8d88255089641328d4c05d00be3cea892c029031a44941af91a8a24b16d4014818d2352002c00681bd018e00a4013918d231e1d2c44187d305de0bcc8dc833d231a0bcc17b91bd0d86449443451bd8e32166c38551a9a35204fa8ddc7190e15463e3c587db231d46e638d8575077a05fc3ee91b790f21e328dac71f0c7e0ef4424884b0fc146ce1b4824b0f7e1f0c3a087450fba1e448c7d18f234546c622590aaa35f194425a51ad827e1e1439b87fd085921b6409853990a621b226bc4df09ae14e42e18825110a20b28d5c40f07fd1b162ca84df08b2135c2e1882d0e96209444185390e161b128d4d1250f01469e02e82550119469608587730e6e1e9c0f551a385de0bcc1de51a19bf60ba4704519f8ca617928cec885103d466e16a86530cae3db28ccc8671075465e899842aa32b017c225808e8b6b16d401485bf84de449c11445b58052009c0c6826f231a0bcc17782f705da05a406381bd001a002c007823f06d216d40bf878d0f221d043a287dd0f860ef41268bc70bce09bc01480c3011a001c2df82d5066234d6893917e8b7f19343298d348b6b0634013802904de463417682f705de0bcc8ca810d06d2003c006800b037a031c11f8169018616fc2b483bd0fba1d043df824d03d21e8c3978781102204fc198833b0b6a137c2f391992336465a8ccd19905aa466e32686570cb243fa8ccc0ed1c0916d62b485bf077a1f6c3a5881f0ade16f42da84a709cd465e046800705a94656137802923271dcc39b87a703d146463e687cf0e821d0c3ee878f077a463e2df817ea31b079c085918b8f4e46264208772a30f174c2e580ed01d215628c2c53522c5460e2ff9154a30320ac3f7517f84de08b28bec017017145ee008913fa29a000489f87828e7f1cfc3de51798f761ce6000873b0e7145de2169133045945d639f87aaa2e71eac1fa91718e7e1fc28b7c7270e4a17d42fb840704020fc40f487ef10561ea28b6c4b707d1443e88783f0a2d71fa439787f9085945a68ae83f4a2cf17fc8b2c7270e4218c28b1c4dd22c30fd48afc4a922bb1fa48adc86b1021456642987faa2af103c20151558cae17928a9c44b07d1454665685e919d1453e1ec83cf00be112c12f80928ed7219c3b5514d82d604f28a5c82b102d452621783e8a28f210440a5145881e17d2080c16b002204023a8c8670ea1450e215914180021fec89fc8530e6144f602280e4a277036c00b8059017544e62f38d009a2b179c68a513780b244ba89ac7250e460ba433d4b1da26210b2572c7270e462c7457251338f7644c641587fea25f007c004512d885a44ae1fa91190ff144a611f8228963b1c9c39186130c322c72572cae70c1e2b92893c7b5224b1cbc3d181e8a22b44546805123802a091c220816b0101448602c911f802e002288ec0590011446e393872507b20f542fa85f7083e088288cc86b0fd1445e42987b6a22b179c67f5113848a110457a511189ee1a6a887c4070be9443643587a2a2171c9c39082850c65) (ReplayFast.packedGroup 6 0x29c4664c523024d32e6537832b125931263c983bd0e8e1f8a61acc35186e0f7256dc5850e012ab64ae91d115b52a162f3906e9007331c66483dc89af2a148e8892683ef09cc0b480c3001a003c0fb805d011a09547948f19050a139a113d0650bce41820fbc27302d2063401380c3001a135c1138005000e03b4046808f047e200c0fb86530cae2ab2401c43f000a00340078f1b1e32112c78f842b0ff21ffc397873b0ede1eec085822905da09a40ff41f7887e08fc0c6802700520034012825b04b2200c21587f90ffa1ffc39787370e761dbc3c287bb021604fc1768331059e0ba417081d9188608a413481f71e6e30d461b844f024a0f7438085ff12460eac36b4c439e7e179c7a04803801a200a113c4d7031a009c00682270ca6195c32c8aad9eda3d84270810d0f4f12a43add15b0edd14b63c288410f71089e26b827302d2063401380970a5a089c621812f004e00a4061800f155a0bb4085876f0e5e1e043da87f9027e0cc4169875b063a08fc1bb8229204232ac656830103561e9c1ee4aad81860b54198813f0f0a1cdc3dc87fd0eb60cc4006800f047e2ab2113c52d09ae09cc0b4818d004e025c1138c43813a4632113c0270186003411382ed02161dbc39787810f6a1fe409f833105a60c74172875b047e096411491331e55089e09780290186003416a82d106624704170813f0f0a1cdc3dc87fd044e1d6e04a843f0855089e1b78331047e09640ec822714d20e6c61d452d801e14b43ad805f14e7003478f481f8bce41323d3c2a7055a29a23adc52d02d2030c047800f08963382296c27302d2063409780970a5a000c02f881f001a09a46218cb904b609643ad87a6903f009c0068025103e078462491cb05a9207e006800f04b609648e391cd0eb70cc453982d28a5b030c006808d0a5a023a26bc27302d2030c006813509ae09a404e875b000a001c076808d011e08fc21f881f1006195c16481ff1e6d207e299906b1e79200e225845b1eb51d6e006875b0a66200c3ad853309ae027409a852704e605a40c6812f012e207c0018f2f013a09a401380c3001a003c78d91bf05da042c3b7872f0f6a1fe48e151bf83fe3c62797c18d02d209cc09a84d7013a1d6c01380c31e5e0bb4085876f0e5e1ed43fc91bea38708ac214823f087e02528dfd1bf012a10fc21451bf801a08fc12d825904563cac17d9133860230ee61c8c3b07b93cbe04b812f031a05a41398527026a135c04e875b0a66207c00180270052030c00680251e5e025421f826908521fe4397876f021a134425a81ff1e61207e061800d001e0234047823f087e207c78d906b885244cc115481f8186023c21f808d004e00a400680251e5e0bb4085881f0edd3cbe16a82d1238247223adc169018600343ad86571e5e017c7ad4f2f811e195c2258f5a8eb7135c134813504e60634006800f0eb6000c02f87a71972338622d90529973310c624c1e103ba0c741728f2f188a310418091d498870b54168836f05c23cbc7ad8c451882470c0fb47a7804e0034007823f238e0bb4085876f0e5e1ed4624823f04b60964115906b19be338417d87a68eb7135c09a827302d2063401380c3001e0234047823f0eb6310c176810b0ede1cbc3da844b189308ac8194c4385aa0dc4134844b204a097c15681f88eb705a4061808d011e09cc006852d84b60964296844b0eb629ce18e8f2f188a31043d3c30107b91d6e53982d28a5b112c8e244d78ad204d40b480c3001a1e9c002800701da0234047823f09ae14cc8c18f6089af063401380c9037a00342258f5318863cec29682270f6a1cbc3ad876f0142043422984d109ae10147a34a7388963cbc7ad8c451882077c1a6820907b91e9e0068cb90a661e9c401c6570cb23d823d3c135031a009c006880305da042c3b7872f0f6a08b43d34803997214cc8df8003026a149c1398169031a04bc01380c3012e003400782d505a247045398095087e312478d822d23621ed422984590e5e1dbc08684d1096a200a624c00d05a20b8416a836f03ba474c11687b50e5e1dbc08684d1096a3d847988c471892470a8eac20707b9474e16882e105aa0dbc7958c3918763d148e1c207238529ce293802b004e00a4006800f004a08fc04291c914e61094050875b0e5e1ed4556c2271e3529ce5398931155a0c948e8c1c30a4604aa8e4c2e12392076425984b51246144c8e7c1c3025532e68df805f026a063400691cd1972195c7ad51cd804e0bb4085876f0e5e1ed4006822d1e7532e68df805f000615a409a818d025e009c06481bd012e0034007802505aa0b448e391cb206632e411687b50e5e1d6c3b780a1021a114c2c784d109ae101481f51cb86de0b847ad8c45188204941a681ab07ba07741548926a38f471478f51bf8ad204d41398169031a009c06481bd01860034007808d011e08fc8df82270f6a1cbc3ad876f0142043408582ed09a2163c29380090896471c29984592396195c32c908f004243528e5c4b505aa0b448e49027004241028e4c37104b20b847b08c471892470a8e3d1c7238a194c32b865921ea138487451c585aa471416851c7a04a32e401084d7207d47161b8825905c23d6c6228c4123870d341ee51bf887e112c8df8008a38306fc1ce81aaa37f003479d8f2b004246c422c91b3a306429a8d8c0a108521d6c43587f8a353)) (q (ReplayFast.packedGroup 6 0xa406481bd001a002c007920913d6055c4a3890d12b6255c4aa83650edd055e04b915b01d2055a4f5c7190e3a27aa4c5c007240d1dbe2b481770a0a1e02212c7491071055e007800b001a030c355809722b606fc0d985cb02ae03240638029004e06ac90485b30b62169c2e485c5031606f40b2805b00ce01a48ec8dfb178e37fc701823f055a0f741ad837f08a210944d98a67131605dc176878d02161d043b787dd0e5e1ed4114822b013a0e1c4ea8315077926ce1068292931706f45368c3114ce0c341da8391237226ca212c991131a10944c55209812e06fc0d985b30b5a169c2e585c50b1606f49048947121a257c4ab895506ca05dc38c85690f161e3425f874b0e82254c412882f101614ec35c86c10d76252c4ae8375241f19c437e5209812e06fc0d985a70b9617242e2915b0186055c0749208a41b1c64905c99713120ed44d4520982ca016c03484510be60f920abc1bf02ae481c156837107b9481e04691d88d5706fc04b80250d560f040d985c7024d481635692038e862172624c1790f03170c3c68879105d1aae0df8124897f158c25f41f7989205da0d5c02b004e00a406380c9037a025c006800f025e06340fb81ab07820f241e9915b0d56242c4918325063e0cb4494892b127a1c741da81390f021cbc3b7810d030a48062b0857d0b0624e449a84bf8b1a12fa8efc3df01210ed61c283b4a39708bc0f882928d570f4c01291ca85eb1c7416f87cd0e821f7442d83bd05ea1aaa0d5c1f7031a04bc0138025237e06ac48581c123be0efc0c291ff8b0647f62c383e8a3f717c431951f98382161c0458186897f140c25085c3097e47de41791f590f2206a41ac747106a170a8f8c39b23e224b28f9c5af075947c61c183a1075224ac4a091ef8e320ed28efc18d004e0094007800b0192031c014812f03ee46fc0d5890b0382248c8ef8379030a160c2c3858923d224c449f892523db0dac3e251eb87f2008a3e0c7230e4a1c9c49f893d127615b41b5865f0a121844261824d103a217c3e051e9a3ae479e04583e8a3bf0094007800b001a06f406480c70052009c015812f031a07dc8df81ab125e248c485892923be47a41ad837d0702249449f87c512620f7c49a866903c2479c79251e9838206141ee85870b120ab4498893f124a0d9c3e251e78be619fa404c5010a2a148428d8937127a24d418a86650ada09ca3e2c5710c32093422287c5106e20228f2c3bd2376478e3ed91e1910a220a8efc00d001e1c5c39087230e4a250449f893d06ce198418a82df0f9a1d043ee83bd07160e4409c810b0f024776435876ea3931c5c39087230e4a250449f893d072a46b61b3831509c7198427141ab804a009c09781f7237e025c0df81ab035a0e9c1df85c50b62061453351a992ea02744db51918d0a1a244ef5133a0b614cc829408394d6020c1f443b586ba0c341de83b505b530c64c2809d13b129b64b8809d133529ae106840f235129a64b7809d1319299e488809d1231138e16f83bd076b1f3443c87dc84e71c74261881b0e8220bc42d85c309c61aaa0fbc18d025e009c01480c7037a025c006800b001e07dc35c827306160f041e4915b076a248c192831f125224ac1b291c719720d6411182db0f9e46443a1838d0f82249c125822f12490ed61e483c106160c9c1958321239229bc5368a6b06b20d9411182db0f9e46443a1838d0f8229a4125822f14cd09ce139818d004e00a4006800b001e009489991bf12460ed48ef47a1827e1e0e409867790a61e0a1dac025004e44cc0c6802b001e002c00681bd019200a40fb91bf125e248c13980c7235a0e0c1df83c323ba47841108c3105d617cc32d8301127a24ac18883b50f4224d433b893ea3c3030c0de818d226646fc491892f02d2076404a892507be0da449a856f02fe1e343c887410e8a21143e1824b067624b41cf89410e3217c431f893aa3bb003c005800d037a031c0138029124600ac49783c7077e0e0c35c892906ca17cc49e83150f42464416f893f0cb6199437e858112690ed6284856f0986206c40e87410e86216c3c786af076a05fa8d6c025004e44cc01489230d7205a4061800d001e46b48f091dd06ee0dbc046892d00ba0cec78d51e1924605a48d382e523c946b6013802b125e00a449186b90186003400791e323ba103c78e91e1012a0234225805d1e3e3c6c29b8459067646b28f0c25706e2478478d51dd985e30cc1ee82ad056a0254492893b089e3c8c37f91dca3c7469c0f082ad04b6478a8f2c6b9025e0d648f1892d040e0cec79551e38d7204bc61d835923c30cec49641f784e60634097802b004e00a404b800d0016003c01281f723c20f048ad91e3124637ec1048dfca3c70f4c8e551e183ee09cc0c6802700520034005800f004a44cc8df892323bf37ec1068dfca3bb184449f51db8be624f28ecc1e11bf5475e156837703b22f545e983dca38f0d948e351d5998633141ee51d38386473c2ec83dca39b05fc16f878f10be1f3a327c64f0bc9472e1958ce0a31b181c2f25133825e025c0df81ab025e44cc09a918ca3930d7c185832706560c845358a6d238f0e148e2d19105b5470e1bb82ad07b946fe0e18124a31b0f1404b81ad074e171c2d385b1239e25fc04e89d2a2b706fc0d55133878a025c0d6839d074e171c2d891cf1e5f26b404e897299c3) (ReplayFast.packedGroup 6 0xeb4198840f04563c2c3de917107e1468624785af242d02161f4808514d5466e005800d018e009c355880b035630ac3e1839b07420b324d9c10913351f0e1c181bd14ce29a41b281770f1a1d043ee83bd05e30c54914424b85520da40bb878b0f1a1e443a587410e8a220c3ee87c30496088c14981ef0c5e265c4e2871923760bc41de480b8d5605040d5802b004e00a4061800d0016003c012880b1366114c6148f05185a37e48e191a7011a0254784805f087e3c3421487f90e5e1e8c17283dd040e3c1c8adc26f03d126d624792230bc125c6495809912e126ce061880b012e30a47828c2d1bf2470c8d38f0913660aa41038f0704de26d24d9c3dd13660dbc72d4f2f89be274272dc76f1e5e08944dac4d7013625e2405cc291e0a30b46fc81e1055a1f4e12d83dc8d5700948df41a9895e12c432a855a82af07640464143811a07847124141835600ac0138029018e03240de8097001a002c00781bf0d56055c18583c122b606cc2c585a70b5a16c42d981a9028a05040a187d3129a257c4ab895512961c641c586c110160c8c18e895b128e1a0c1ae89938e0e262e8f183bc9017257c38c8955097e254c360838b12921a241da8707128e220c194874b12b620b428283df0b8615944a747d387a20f040de8097064a0c7c196920d13d61f4c00481f10526180c2f886308fa706f45348a6d076a3cba0d4c097037e0f040d985b30b5a169c2e2858b07aa0f240de81a9121a257c4ab89550e3215a425f817912a61e2c3c6874b0e82209441785c31016141429d895b0d721aec907895c8353025c0df83c1036616cc2d885ad0b4e456c18581bd01860c9418f81a9063e0cb435089eb064a0f441e087d302a6262c4c989b52322267c34189a2936b3c9c70582551365264e4c989b5076a269a3e9c3d107821f4c02d8067136637ea3e9c32507a20f040b29207045e084c14941a9837a30c45338a6914da0d941c891c482af1aac0df802b004e00a404b802502ae0e8c1d387d3035225344a2809d12a216c40d681410286488400481f9004506a63e9815707560e9c1d1839d078e0efc1c186ab037e00ac01380c7019206f404b800d035216c40d681410286051c72d89c51352265c4de87190d8246848d885e123f62704342919aa3f7147428b89b9097e26ea8d8c5910e3212444df87092353220c3a588430c7d46862c1858707c5396e247922108ee18048fd41a98fa6055c1df81bf1cb617140d481848107020c7ef4e5b804e1aac0ab83a7001e00340de80c7073a3cbc1d18a6d075630c438c83b514d200ac8d480250fa60f1c0df818b0186025c00581ad0282050c0a391a10a2a148428d91910d42471c21f8e5b01161dbc11a840d22a63d0c7a78f59044a11648d84e5b8a3614547978e41081a07642578e650ede08d473a8e5b09be08944be51a1986229b406180970be6468490f9215092a1a148e352158d421a74328800907f613da8e3cf271c16076404851a18bc2060c8d047d382ae0eac1d383a3073a0f1c1c186ab037e06ac01580270052031c0de800d0016471c4a6890d12be252c4a489450e320d7c04e817712a21e2c3c685b1091e1d2c3a087d30fba0ef4188895b067e148436086bd0bc2255c2bd895ca38f055c1d583a3073a0f1c1df83830d5606fc0d5802b004e031c0de8097001a002c8e386fd244a16c490a81aca44b0eac1d383a3073a0e0c91646fd922a27144d489970e320d7c0bb878b0f1a1d2c3a087d30fba0ef418889c1067e1ae436086bd137a270c339857b0df9485690a80e90a36489c9125215891e48542f052198c8e1a7290ac0c3001a002c0078025243203a490a5219891e4862916c1bd14da46a46188f2f14ce1c641af817724571e343a087dd077a0c44914c5f3243f275404e8980a38f055c1d583a707460e74355802b004e031c0de8097001a002c00791c7241a16c490f520da41a2712913c48f00d2488a912c48f02ca4524911c40d08ed48861fc8008a43f123c2f8840f243b11dc90dc6010c6548660349217881e11da90ac1650af2023c8d051c7837a29b47978a6714d2060618691c682af1aac0df802b004e00a406380c9037a030c04b800d0016003c012915b036617142e585a70b5a16c42d981570282050c0a2818106f20f7490a894d12be255c4aa89510e3212fc04e8953128a0a9c8ef8188a42b0de41ee82a9235248542f982bd0d360844184521585523cbc618837914da17cc8c8919b85aa466c32686570d821af437e89e4830306f40c0894712be25444a580090e3202741da8945129207d4909c3090ca60b4a0c0d213037a060490a920a830306f404b8181055229a479783b514da48561698653001207cc184418187ba06048d0ca6b1bf5055e04b81bf036616cc2d685a70b9617142c586ab0356009c01480c9037a00340058157234224344af895712aa1c642b484bf02f2254c3c5878d0e961d04412882f0b86202c282853b12b61ae436086bb0cea252c4ae836f0df9484e38c89eb0be627128d0c00f00160034063802703561aac0ab80c3012e456c0df81b30b96470c8dc85b1037a484c1548a670ede0da40bb87910e8a1f0c126800d0016003c2f391a0a4270f74006800b001e48461728dfaa41303a40b251b980b602323b7c961013a259a0abc097037e06cc2d985ad0b4e162c35581ab004e))) (q (q (ReplayFast.packedGroup 6 0x220c0fb835f06ca0da44a5894712860c74194822f12920a4c084862f12aa07f428a85a907ee13f400180052429220e38e871f12b617b44ac418187a633220bcc08507aa0f4c1e883c1061605040d58027018e06f404b800d0016003c192831f06560cb40bc8883122237ec10481e103020a4a488c32b063e0c941ea83d3037a030c04b91b912220606117818102c124461e883c907820a4c104825e910706f44b8888301320e34485892905e624f2441c927122225bc4c086ab83320bce1b2871d03ed092e04e809b124d05e6195831f064a0f441e0830b037a030c04b8f051bf208248d38f071e120a4c1378971122225bc1798365238902160a081ab0056009c01480c9037a00340058025010a05e44a68a71141e473c0cd85010a3e149456a8ad90ade1c746244179810a05040d58027005206f40618097001a002c007802523a2248c48680990332066c04d894512a205e41258bc91bf62f140ef81dd0f7a0ddc15381610a870e6c1ee424b801e002c006802523a2248c486895102f2123c02d808f04960f141e3839b074205844a485a30af204242f0851512a912be32485e4849746e4153805b011e150c533417998523c146168c2b03be07743de82a706ee255c1ee856907520e6c1d0817912be252c4a4878b0d8204243a58955110614542d483f709fa1a043834143854e098a042c141035600ac01380c7037a030c04b800d0016003c3558085028624bc48a80990332066c04d8975136e29a45e48bc71bf62f1412583bf095d092e154824b15b60f744b1825306e20a4c0f7920a94d303a45344adb8496475c4b14a698552016c8dc800902ba10361cd91ca828702140a0809702860f141e3840d0f7a0d2c0b0440d801600340a08085028629a4355802b004e00940ab83a907360e840b086fd01d205740348e0315b61454290840d0d423804705845909ca274256dc027001a002c1e383c5082e103c2f08e010b42152422c8f2f1c0929b63f483f294d3016c1a58a6781d205720b1c5a30bc1050e0a180850d560504015802701860034005800f004a058c4da91b917922f140ab8a6705520f72533c143001e002c00680c3010a26d48dc921082af055c40549b5855a26d20b1c143010a050401480c3012e0034005800f02c60f5c1ec82ad237237ec10387bd1bfa058419883511bfe27961378d3482c726d48dc8bc9178a0f741b787bd02c3058c00381608f7b123c3de49b583b20ddc17849198b4217823e9cbe90bce2fb23e7c2a914d600240f882208f1f168c1e383c50f9d06063e986fd01360604247878e8fff312c2f38c4e830324644c689ad0302266a3e9c90b125624b40c089288f1f168c3c747cf8af21f0e21789b48287050c07480848f7b168c37e878f8f7a26d22a1c43f047e0034007833106e20bc48d38c3b20d6150c1ee844b1889150e2258c4082af027404d84d682871aac04281410356009c06381bd001a002c007814302ae09a41cd816102ba149c02d806700d247646ff8e03047e08a43dd873b0ffe1f4c2164157878e0f1404b815700b601a45e387c306961e3c0b04157878e0f1404b815f02ba0e7c0ab848f2442168c23b85430f7b452428d85e082af1f0c38c8c3082871aac04281410356009c06381bd0186025c006800b001e00940a182690552055c02d806700d22f245e391d9178a37fc1498e03047e0f740f78371045205843dd85270e761ffc216809b125624b41da892882af0aa40ae920706e229ac1784143812e055c02d8069179247645e282ad07ba0dc40b081430f1f168c4da86fd8aee15e41f4414397922f141ee835b037a299c53481770f1e1d0c3e7814282af030c0ae920706e20ab40ab82f1986630bc1ee42db892a48842d1842f08ed055e04b8a6a82870bc416d40858d5605040d5802b004e031c0de80c3001a002c0078085000e1ef4497809912ea055c154800702861bf44bcc3a907360e8490647bd810a001c0d580c3001a002c00787bd02af3c140ab8df8901724cc04c89788f7b202c1e383c5010a001c3558141035600ac0138029018e030c04b800d0016003c0a1823f1e0a37e461591a7011e3c2421f844b089e3c344f287c308a626d421485af0ff21ef4106872f05da3c1c3d1826f03cd279601380c7037a0034007826904521eec39d87ff08521f4e04d91f112511dbe3ee83bc8dfb30a47828c2d0fa637e2042c6ab028206ac0158027018e06f4006800b001e202c1c183bf078e0214497809912ea12be1d4839b07421bf4906408590160f1c1e281ab0056030c04b800d0016003c0428f051bf20764046809500be10fc22783df1e1a1dbc22989b50852168c2d487f9095e1cbc78787e913ca103c78549e589be0fba3b7c1ab001a002c6fc80c3010a003c78281d9012a023402f844f234e3c24012880b078e0efc35581410056009c063876f07360e847888f0d05aa0ba432b86591e262b6c78b8f0f0aba1b8c29889e48edf07646158383037a299c3b78e5b06d20e640bb922b14d90216012880b0356030c04b800d0016003c7828df9234e0784784823f233602140d5800d0056468413482290f6a1cbc3f4840f08a60fc478551a1804a025c00681ab091e003c7828a6b001637e402f91a1028200ac3de91b10b8a485a8d8c3990a3646c28e1c5e30d3546c616986590c9a133a3dec453001a) (ReplayFast.packedGroup 6 0x46b44e0415792f20aa41b9837d0702270c38d920b03de060414980070c5a08ea041c025001e002c00680c9018e009c0158141010a04940e081ab037a030c04b81f706f2020c0cc819b01360bcc28085c70b9e176428a85210a36055c154896107ba0ea41cd83a10d4224641c1899f13c226bc8c889a513ba24543c7830c87070ea41d086a113d60de408487cf134e268c48a878f0d060c361c1814f238d055e04c81bd012e055c4be898112f6042438e8971097e25fc48a854285e7026c0cd8199037a030c04b82f30f821c5c3918725061a20243b889d513ae273c1c8c509072124c68fb85c29013202439287210d4224c44cf89e123223152498c7250e4204244d38973134524664ce810913b50c361e38bc9061a30b23e0c2a906f207041ee83a907360e842f989eb0f821dc44ec89ad133627543428311130a273c28489a513a615f42d085e1092a271c2b587dd8b86481441847c186f2070415483dd07520e6c1d085f313d6258424781630f821f3c4cf89df13c226bc4ed89dd0a1246444d247cf8212267425f89a08f830de40e08583030a062402d84e381d2059a179c19b013206f404b815709ae25f408489710fba25ec28182f30e2e1c8c392898313020e4632f856d0b8647dc26142f3891e058c4bf84bf0e3a17cc4c0408386f206f4061809705e6020c2e385cf0a2a148428d8937127a24d438e84bf127224544bb83838382061c0bc805f0f9d020e404892b010624cc3b889370be624f434384e3125624dc49e86870e3a123c154837903820f740b183a912721a8425f87c11269020e404892b01061c5c39087250e4e250449e893b0b360e4434291a92375020e404892b05520de40e083dd07060ea41cd8941125a166c04185f3127a1a144c289350a1224c44d289390afa24624d2c7190ac61b044c9c5c312de1c1a4c2c3790382160c3e081850312016c07492150b42059a041c37903820aa41ee83a912821c64404892b126e1a242f986a10f8224d425f89390afa24540418977829e1f3a041c3790382020c0c349318b361c6424a89310ad6170c8dd896fa3c220b23e0c3790382160c0c2818900b60f7c8e342f3837a030c04b815705e6176428a85210a3624dc49e89350e3a12fc3e089388a87150c0a7843302f124561bc81c1029606123e0c1c10f790bce24784d7126e0bcc2f9893d0e3a1f7449a84bf1272058c1e387c123d224923eec3790382160c0c2818900b60aec2a1d221001207cc01142f389ae24dc49585f3127a1a1c17984e38e421a8462a42f39256135c49b85f3127a1a1c38e848f06f207040b18939097e24d42c182f3030a0624186c9b500b6477a0b1c1c102c50bce24781c10b06178448891f283ef0094007800d0192031c013802b0282021409281bd012e07dc0cc819b01360bcc27185010bb21454290851b122a258440482a903821f744cf89df13b60c3438e8665076a0bd44d7835b0a851f7615481c10212268c4ce871d062a1f7433284bf07ba09cc4d0856b0f1e26624b0c9d1101226ca271c2a912c2138c24785f30ee220240e0896f133e277c38e83b5135e0dcc1cd83dd0e421a844f0868518a925be08489a30fba25bc39089a70d4225ce3418c5492df07041ee83a90736269c4ca86830d5626840b1c57d02c51f7618a871d06b60e041de89a50fba19843a087cd05bd138e15481c11012266c186896f0be6275438e83b5135a0dcc1ee872309c6275a4b7c3a9073627648f789ac92c326343b88915931e04244c38809874220223b8c5a907ee13dc27e86510c5a1792179c099038206f404b815712de0bcc28085c70b9e176428a85210a3625f44c0897b0e3a0c5433284bf04e625fc2b587c312ed0bce2478099033606640de80970be6260438e831509ae25f408489710ee20bcc391898309c70d9c27142f383820bcc2f047718afa160c4bf84bf12f50bce28283150e3a168c2d7897f130a1a0c355897305e60ab44b083630ebb0ef490287de8d570c5438e86aa89af123c2d483f7035211dc3908727243507de012800f001a03240638027005605040428125037a025c49481f704d20aa48f888091256476c04281c10282009c06381bd001a003c38e8315076a135c49680a106e61d741ee87330e461dc449f810d06ce198428282f490130aa40f782930e560c2226bc3150e3a07041da892d06e60f743908723128224fc1c8868506ce0b6e4c591bc83ef24a40e081bd012e055c26b81f70a02173c28a85210a36202449b893d126a24fc38e83150cca12fc1c08273127206142b5814b029e0b6c49841f79252472424781c1035224dc48a85f3127a1c740fb4915835224dc494892b0be624f438e8687076a24b4900891186e6123c0e081850bc205240a685af0d4229ac793490da3f224c20fbc1f7240217820fbc3150e3a162c2d185af12722504341839503ee0bcc49686ab86ba1b044c942f383820dcc1cc83dc83ef0e5418a871d055a24941b191e48353123c0e085a923fe1782092c1c1024906061d081ef242505e60d48556810b05040d5802b004e00a406381bd001a002c042830b02f206044a68a71141e0c9c1978199159a0bcc56c418186160c94195832d131224bc48a86ab138105e604283d107820c2c0a081ab004e00a406381bd012e0034005802502f20604491890d0132066404d894512a2)) (q (ReplayFast.packedGroup 6 0x28c68e825d01560c2c3998812815705340bc8ce9014634742e985cb22ce34cc2aa80ab018d0c462ff8630861712a468e42f586aa057212ec4d103ee34bc2708c7881570164037809717221c9c39087170f6e1fec116822908560cc435e847916362e04074829f02ce18f4055884d120a1d1c3b380d483ef1c9c3928721238618c2063c6b919d22e4439387250e421c5c1e783c7193e0d6419d822d16ba2d645ab8b470f6e1ee42cd847d0ae21ccc39b88130f0a12a409f8683018e0e5c4b7870a82f3028c68e87270e42174c2e58c1908b233fc31886370bfe05e46998555080a100429884d103ee104412e4273a22e204a12ecd3307b2347467485dd07b603941f484b70946204c39987b7045a08a419d823f0303060464f41f79a66306439085dd07b60f641e783c717d6098c0718415176e031448288f311a21af403d88e9115a05241ac41db90ce1d320d5ccff19a60f641ea83cf078e005c0538c79176e474c0d540a38e4e1c9439083d907aa0f3c1e386310c6e178c63c80a302f233fc22c8c19003a005c0538cd3176e474c0d58d2f0d361a7426882ed03da1ea439d87ef07e6101c1f241ab8bb2172c1ea83c70d02139417b84fd0612267c0f688e1006a06a63d5917107e505e61ec83c70042007c14940a38e4e1c8431886370bfe028c67f8163881e1002051c4591832028c0abc0ed0011028e6748d330ba6172c1ed83d9079e0f1c02c806101462fac1318187193e0d642ad8537067628f4474807315e105460308008829f14c4253414d8e4e1c840a0c6030c61049e67f84591831049639085af0bc1032615681d90441031e38e85050b2e170a042c5050e3a0c441c686870eb9020e2e58721243900ae1e385cb036100a601580270052031c06481bd012e00340078025028202140e0808306160f5409281271246253404c81990336026c4a28951110605344a981db0a02171c2e785150a4225544ad8109097e25244ab831d128e1994139856b0f86253a0a6c48f07aa07042c1851b0bc2058c2d785a912ae257c4aa810912920c8c18e895b128e1a0c355894b070605240a64127824a0c2c0de80c3012e0c9418f832d024e05440cc819b0136053c4cb89b713122704084871d1376482c2a18149029a26e4284866505ea0d9c4e1858902ad05362c18156829305340a4800882af0f24186414f865a0c7c19283d50616053c0d48179035624644cf898f13be142433282f506c625a40ab835d045e26ba0abc3d107920f040ab41ab8a2a1dc20bcc32d063e0c941e883c907820c2c4c6899b13aa273c38e85090cca0ed417a89ad06c605e44b341a98382134408489191336261c4d185090cca09cc38e85610ad61f3c4cc85a30f85053e196831f064a0f441e4851b035206ac3b8899f131e277c38e83b5029e26ba0d5c32d063e0c941e883c9131a266c4ea871d076a053c4d641a98a36160c196831f064a0f541e883c9038204244cd89871346123c0b185e1134216bc4d386830d56053c4ca4151812e0cb418f832507a20f241e0830b037a24bc494892b127a1c741da8cb902a224d4284866505ea0d8c4928179845e055e149820923ce09720a8c09707a20f24061814f8b0607040c28189029a0524004840d23bd049e18f8125012e092c4b8880b024e0264084897512fa145426b4127824a092c405831f12e20cb419283d507920c2c0de892f125224f438e83b51972049c49a85090cca0bd41b18925029e145449b84bf04e624e42b581511219053e24781a902c624dc25f8938824f092c405848f063e25c419683d50382025c2c1851b0bc206a42d7893712821a24488412583820cac190814f024a2b3c0848ad70a32049a0a7c32b03823382092c1c11991020e0428141035600ac0138029018e03240de80c3012e0034005800f004a020c0928923129a02640cc819b013625144a88157029e1c5c3918725155a256c0bc839112a505e6393895907be253c3078c4c829f0de40e0888303ee254c0ed85c70b9e14544aa8109097e25244ab83a1122a0f741538179029e00241c1c1f523d505e60e08179030e10cc217809083ef0de424781c10b06146c2f08185031216a402d8955021225241d083dd054e477a0abc94702ae1c5c3918725155a46b44ad4157928e25340e0888302ae254c0ed85010a2a14844aa895b02120c54332894904e60e842b6895d07020f74316827f0bca194c18441db92a6123c0b181db12ae12fc4aa4157929a146c0ab41db891e07042d491fd0bc1055e4a6848f0382160c2f085a912aa04244a483a102ae0f7415381db0b06070478283df0312060602d809082af25341ad837d0702250c55687c507be253a041c085038205040158027018e03240de8097001a003c0128125010624bc04c81990336026c4ba89b70552055c1bc81f707ba06041d4839b074214042e789c51352265c08489bb0a26145c4dc89c10d0a26944de89150706053c004854387fa07c401143838b9e0de4186c1c1030907de39389bf0e46270c1e389b512c61844626418186f20aa40e083dd07520e6c1d089c51352265c08489bb0b5206044e08685061a26e428489a5137a07dc0b1430d8382160c2f082f3891a0f920c0c18107cd07de24683e883030de40e085830cea061435b80e90ca60b520abc2a9038226244bc815707ba1c5c39187251386) (q (ReplayFast.packedGroup 6 0x1c9c483800500061c945c1825d13d20c6c28881bb0e2e0b7c341848508fe12240d58b6d16c248843c78adf0066048c5cf877d003224523c7c7270e42000c00292210e462e143928b830092219c1ef80b516e2197c319878f18a10b7e39087250e4e2e0c12e89e9063614440dd8717052e0a8414e8b1f15be2c2c0f882df02462e7c3be801b122b1d1c613886311ca1a0435646838e421c9c48380030e4a2e0c12e89e9063614440378723170a0f641ea8911004a00d40198b6115be246411082df01221a0c32f83df16e11a0e0a68c5085bf00941ea83d90e421c9c0198adf123208840e3872517060c6c2888723170a1c5c48a80c9165a198434182de92331c9c39085cb07b60f1c00e81f117f606cc58f8099158d245639187210e4e2e142e983db07aa0f3c1b6836706c2298c5968b5f030a03240a2801d03e22b1c5fd8099163d24460dd812301b224363bc885f0ec5239639387210bb2172c1ea83c709fa0c24441cb7b020e0a7a1fec53717010fee39387210bba0f6c1ec83fd00360fec5b680e516c2241c01a809b1735219e39087270bba0f641ed80e5120e172c23f848516da06ac22584768fa322143e84851837204cc2c987818f0205f240ac8370ef9190614c8640900f019440348098e4e1c841478632900f0074004417f86da05fa282c6610a091fee2fa80490bed1fd63bc885f10611fbe3a287648f9f17642e583db07aa0f1c8e7801703651f363ca81a08f8722143ca47c190d621423dfc05b00551406309850100111ede10f81de8e9b33fc68e84dd1a5d184e39387230e421d343098b848f1f178c33c477f81ce241a343c68716f51dc639287230e422e1c3438b7c8c27184c586474d8e4e1c843a647618e4e1c942fe474d8c1e186458546838d5e1f3443c885a83571c9c3908b670e462dac30581ab0c7b107c1f242dd8e4e1c9410a85f683572edc39083d907aa0f3c1e38c7923a6273408a8c4c810f021c393872116ce1c8c5b583cf07b2099c57b82dd11f211140d58a4e85bb021c393872116ce1c8c5b583cf07b2099c57b8611061617741ed80e701c6018c00b80090e4206ac527872716ce1c8c5b583cf07b2021c1338af70c222fac626816b01d2327a126c7490ed1021e35583e50c7a01bc0e387210e462dac3938b67010e009402588f9037a0a9424580d90ec21d043df82dd164e076457b861106d6093216ec721010e01344e6872516d21c8c5b5866105b9021e390872516d21c8c5b5872716ce17641ed83d5010e198459381d90ee1021e31e806f038e1c943908b690e462dac2ee85d907b60f641ea874d11f2039402c8087149e024c2ba836d03b22c9c18a877f01e21a0a3bfc1b92399021e1ed863d0e421c8c5b5872716ce17641ea80870ee32bdc3088bb7025a31344e6811518f11d3631e85d307b60f3c061874d03b20254048805b03091d3639085d907b60f54593868305bb1c943908b69062a1c8c5b58367038e14443a687410f9a0b723aec3bd0fbe1d0c42e86ae8e9b1c943908b69062a1c5c39dc85b0d5d1cde301910a8e1717741ed83d90096039a31ec7210ba60f6c1e786ab0c7a062452746ab8e4e1c942fb4683825a273231ec7210c7a2c9c3918b6b0e4e2d9c2ee83db07b2076410f8af701ce111447c467f8e4e1c9410685f68c7b1c943908b690e462dac330863d029a34b231ec7210e462dac393860b16cd16be3c688790eed15c63a288488adb0f541e7865b05d514061ec83cf04ce017412f444582d208fc3088073012a2faa206c6af076f1024430884b0fe90e460e382ea8547087c0ee429f8e4a1c9c2fa87210e4e2cfc2068b3309061c8c5a1860f0ae21c945a0871707aa0f3c1c8806f088a201440387410e8a211443e8641076e0a7c15186f515da2b4432d86611646076417543918e4210345998391004a17741ed83d901ce16bc472440d881a140469683df0e421c9439185d90b9619e4323864b1a5e34742078cff09ea137459e45018e421c945a087231686197c1ef8b34881b1c843938b3f0e462d0c3088aed081a0e44012872516821c5c2ec85d307b60f541e783df166a197c284856d0d5e216c3a0881b098604b44d380f30a0116be3908727167e1c8c5a1860f17d601d40d58a30897f01a40044391881a1a0c1c8440d8e421c945a085d907b60f5418d86ab097d0e46390872516822cd428487231686197c3938b3f0c7a183c599861115da1c5c1ec83cf0d5e21743a18763083e10345dc88e5054a19fc2d7839104cd16be037808911ca06f42d746ab86320c6c568804d134d1a0e3908727167e1c8c5a183df1666183c31ec41f176d16be24580d88a8714dc686450586ce1bd2280ca310116062226bc87910ed12fe09689a6881b17741ed83d90112039a1dac7490efd0e460ec85f6870703a41ac430b99d22fac1208cbe84bb17641ed83d5025106ae2e983db079e06220bcc65706aa03a416a414d8c9a44d2063c7b70ff608a430c842a815701840b340a39a22053405187270e4217642e985cb07b20f3c68e817904ba0c2c0558beb04c6459c6998555018e18dc14781ab03ee13dc00f8401082a2edc005836389520c46000881510821cd20d5cbeb0bb2172c0d5801f09f210120d5cd2f0e4217642e584f503562ddc57f8b650d7a01ec5a8814914a90c2e39387210a620c4469940ab829a) (ReplayFast.packedGroup 6 0x2dec14f84438d2e179216fc10313d105260638bcd02921c8439380c7079e0f6416f82671616091c62f41498e421c9c16f81490e8221dc3918b8506da15d43928b830e2e141437a856d16590d9e00b83fc808b031c39387210bba0f6c1ec83cf00ea01ec02242df85be107c1b34045920e2c2c071804504c60ff6031800886cf0b7c10f876085bf1c9c39081490e820c545b8878d07fa0b7c390872707b60f542ec812d13d203c459685dd07b2031c073890716c21d841b381d900e62c2a1fec7210e4e17741ec83db018e039c4838723170a15d40dc817f00ea021c1ef8b610e421c9c2ee83d907b6031c07389070bb20f540968b9f006a27a218ac7210e4e206c3918b850aea1c945c1865f0a12130c39387210bb20f6c1ea80f306290d9e39087270bba0f641ed80c701ce241c2ec83d5172e00d418ac12d13d10b7e39087270bba0f641ed80c701ce241c0a48741100a1e343918b8506da15d40dc85d30b960f7c0d58075090a05f4221812f2306108c5fb855b07f9052639187210e4e2e141b681b9018e1c945c185dd07b60f643bb885b02922cb412e89e90a220c6c090811f004a03cc0738b71120e00cc01a8adf16c20b7c0e381d9161601cc14e83df035612143e242df8e2e0f541e782eb0cb61aba0a4c7770e421c9c3928b83029209744f4414b8e2e1aba0a4c31503721444078811e818f1c8c3908727170a1c945c1806f04ba27a40dd851106361a1c59680c70efa031c39087270e762b1c16f825d13d206ec2e983db079e0614097805b02920d9c0048b5f10ea052c1c4874b17021e542c9819e86cf1c8c3908727170a1c945c18687165a19841b382df0e2e016c0a4800916be052c5c085670d7e1bc2063c7270e4209744f4873b158e04145bd8687165a031c16f85d90ba6172c1ed83cf0fbe13e4076800900b2016c3c780f1185a06345fd47df8e4a1c84182875d8ca61a72343c0c707aa0f3c33f82eb018e19fc39087250e4e09744f487230c9a19e416e85f50f9a0f7c43382bb0eba0a7c3ef868690cf0b7c2ee85d307b60f641e78009223a017402d80e5030a097c04a47af90961eba3efc7250e424862343c7210e4a1c9c5c185d90b9631fc27c86868f9b1c9439184c90c9619e23dfc05b00111de642f87788e771cec16f80090f47172c1ed83c701d206ba3beca630aea03c40bf85af023d1d1e3ef83bc8e770f6c02c87be81a31d0439d40c78e421c9c12e89e9018e03443a382df00121c8c5c287251706174c1ed83cf0eba2cb4330877d18a203c4074878f830a298a3bec25d018e1c8439389e901a21d1c16f80090eba1c94391867b0e4e1c842ec85cb07aa0f1c323864b061213e4441475d8e4e1c842e583db078e0aec074829f035e040c56347478e461c843938b850ba6172c1e783c700ba016402d805f23060d642ad8c2316be1afc5c040d1818e0b7c390872704ba27a42e583db078e025c0d98ac70206063414f87470012017402d8c8f01a2322a3a3c7270e42174c1ed83cf057603a45968185185a03c45314733882a0142063c0c70d571c9c392914481a31c9c39083d9078e025c1378293163d031e63187270e420f641e380c717fe034414986ab18cd034616f87210e4a1c9c5c1825d13d20c6c28881bb0e462e1438b85d90ba601740688025024200243be874710c61abc32d865f16e21cbe07684ce81a3017439087270b960f1c1ed80c703662b1c5ff8c6b18c617741ec80e50f1e241c134809b22dd031e068828b18ce09a46318c6b0e4e1c843918b850e4a17dc8b7820108a607a431887a30f4a18042ff872f0e6631e46378c830f6a031c35f822c81a3016463187210e4a1c9c5c1825d13d20c6c28881bb0e462e1438b8b1f01a21e3c633826d04d618cc2ff8c7919061b8c374875c81a3025c39087250e4e2e0c12e89e9063614440dd806f004a036c09089070ef20a5c3a1876301a11e3e16f878f04aa00240f082bf04691e3e5d18c630e4e1c841ec83d50442317c1018ade85bf1c8439382df0e8a029c05486368e8b1c9439385dd07b60f640728045008617f2355c26f163d0b7e39387250d560b7c02485f4871b1c9c39085dd010618da16fc2df06d71c9c39285f485bf1aac16f87210e4e241c3928b8304ba27a418d851103761c8c5c287170ba60f6c1ea83cf0f1e025c00e874516da11fc1c68b1f01622b1c2ce836b07660a7458580c9165a198407886af14c621640c2874b025e1f321b5c7210e4a1c9c5c1825d13d20c6c28881bb00de1c5c1ea83c701aa1d8c1b58743071e219a1c6c7210e4a1c9c5c1825d13d20c6c28881bb00de1c5c1ea83c7052e03543b1836b0e860e34433c85d053e1ab434083088e8b1e3c00e80970d561c84393825d13d2241c16f872517060c6c28881bb00de1c8c5c28717016602d45638b1f07260a5c1b580d501a216e424281150356068c1ef879516e21d2c32f88590d5d0dae39087250e4e2e0c18d851103761c8c5c2871707aa1d8c3b287430e8a21743f086af077a19841b58b2d01922c2a3c7c7210e4e09744f489070d560fec2ee80030b960f641ea83c70f1e11dc041844b03e20a4c048825504411e3e35587210e4e1a0e31b81418e4e1c841ec83c703e2050414943fb800a000c39387210e4a172c1ed83c7003e06cc56383fb0bea2dec910810516da026c5ff42df8e42))))) (q (q (q (ReplayFast.packedGroup 6 0x17642e583d5078e04ac0d989ed1596026c5cd80330c6e0504570447d808a11f439087230906242415281bd0e2e0f6c2e583c7004a06cc565809b0c7e035c4268613906e1d9a241c3db0bba0f6489e43158e461c843928b87008a1c5c32d831504ba27b418d85110d5e217442f884709061d1448482a50c25120e241806f0e461c843928b870cb60c5412e89ed06361c5c28886af10ba217c42387630376011404b86871212029c0548b2116de0a6423e863e8d0f0a9424580d489071c8439183150906242402282a50e2e1c8c3908725170e196c12e89ed06361444357885d10be211c309c48b0c7d120e1ed85dd07b2039c00b80e2862b0c5420f84828a03041427e8b7c89070f54391872107b61764241812913d9120e18a87250e461c845b180250cb62e1c02287170636103218ac36b081e0dac39187210e4a2e1c32d83db07aa176409689ed06361c5c28886af10ba217c42380450e4e172c1e387cd09ee0534326867b0cf20f7c5b584830b5e0c545a18309057617dc0f78b210a0219022d7c7250e421a6a206c4870a1a10322b6c2210bed1426350831483571c9c39285dd0b9611dc1fc85f482ef06f404d859d01aa1d7c3b2888510961e543c881a1075e05da043c087035514160748008890b10441f243158e461c843b8831516f9110e41b879287f7191c2f24315820e31fa0bdc17b14c2291409b8a0a82f705ec555813316b90a7e3a4879c829306ac309814882f704d40988ac282970cec11541498e420f641e78beb04c6034606888b100f6235a068c07500ee2872063c40f07cd011639387210ba60f6c1e780c7008a06245314045818e1c8439385dd07b60f641ea83cf078e052402280e723a6241c4f48315035601d45cb81151791021e3098bea808b034406385dd0ba6021c02281b90e461c843938b850aea0db4012817b16e20a7c0a5817d018e0f641e7807b16160534133404583721c8c3908727170a15d41b6802502f62dc414f814b02fa17642e984cf01da0c540d5804507c90c562e980d1018e1774228414b81a2031c2ee85d30296021e228808682971c84393802502f62dc42ec85d30296196c26780ed018e10fc1f28315008a2faa18ac7210e4e1c8c5c2802502f62dc414f85d90ba6196c1e7843f07ca133c07680d1018e0f64371861305be01141318bf70c0e0d442a886da82971e343a0885b0e421c9c12e89e90e4a2e0c288831b02950b7e64b844117a10a7e06887270e4217642e985cb07b60f541e3812f035e2b1c098813316be2e042ad86d30de905ee06887230e421c9c5c2836d0aea1c945c187170bb2174c2e583db07aa0f1c32f850902f604bc0d78ac702662e042ad85570d72127c378887b0e86207426080f30d0d05ee39087250e4e2e0c3918b8506da15d42ec83db07aa1a1c28481b9063603cc09185af02f5034606882df0e4e1c8414f8b810a9e01a40a483150e4e1c842ec85cb07b60f541e38009002e006c0d984f7158e2dec0828686862b154c8c340d185be1c9c390829f1702154c8c387270e4a17d4393872101a22dc422187270e420b7c09783fb0e4a2e0c1ec83c7079e0f540a491d313d20c6c288829f1702153c3918b8506da15d40dc87170bb2172c08a817b0f1a1d0442d86af0d5a19843408b2d09f20af444140d18e421c943938b8307b20f1c1e783d523a627a418d85110e462e1438b865f01a20c521fdc7210e4e0f641e383cf07aa05248e989e90bba0f6c06380e7120e0b7c14f8b810a9e01a42ec85cb00120fec27b848516f6041456344438e421c9c2ee83d907b6031c0738907172e01d41ef8086853f0b7c03487210e4e17642e583db078e0a7c2c785930b1a2db45638b7b036602cc23484f701d6002214fc52705be01a40b492090a4e0b7c034812f029205a439387210bb2172c1ed83d5078e03a40af81b30252110c4f480f1165a0ae4160829f020e2dec39287210bb2172c34e912f09f912162e583c707b606cc39387250e4217643e7801f003a27a427b869b11c9110e06387270e4217641ed83d502522f2422189e885bf052406387270e461c842e583db078e06bc56382df170204cc2c98bd104ba27a4081829f088603c459684851952181415c86da890b1c8c3908727170a1afc15c8b5e88871c84392872717060c6c2888723170a0db42ba81b9018e1c5c2ee83db07b205ec3c687410eee20bc09185c3004a03343bf42df8e421c9c2ec83db07aa1a1c16f87210e4e0f1c2e5814907b606bc56387230bb2174c082810316f60a7c221848516e212ac2ac84f90c0a1a5c36b44438e421c9c16f850508862dc4242c0f318590b7e3908727078e172c1ed81af158e0f3c0988b5f0a0a0b7c39d8b7104ba27a4079856d0d720d6403584848e771c8439383c70b960f6c0d78ac702622d7c28285d907aa1bd62218687825227a2242c4850011110e3908727078e172c0a483db035e2b1c2ec810502062dec14f84ab088613e216fc7210e4e0f1c2e5814907b606bc563813105be2d7a2b6c7230e421c9c5c2836d0aea1c945c187170cbe1424378887b0e86207426142df8e4e1c842ec83db07aa0b1414f812905bd14161e783c70c1218141ac44858e421c9c1e385cb07b606bc5638149031a031c2428bc302d62fea242c7270e420f641ea83cf078e005c00f801d23a627a4082810311ca) (ReplayFast.packedGroup 6 0xa0c00e81fe89eb018c060402b8e6e180c01584f507f6128a27ac6030e421c9c31884530c6609a4015916f07f64452015c6030e6e00ac2f2864d0947334c2f38cd480571c8439386030c660a2c01585dd0c62172c23b806b04d2114c39285d90d420d44074823b0bee17948b782010c9a19646828d091a0233ec27a81e90f521eac41587d9102e215c43b82cd05da128c2f3874c89471c8c3a2868b0a4e128c332865f165521de0ec85eb1969207629a84a68ec30bb426887608057180c01583db8cb21792015c7250e4217642e5802b0ca64442015c7210e4e180c318863305161a841ed802b04d2114c39b88770bb2172c27a85d30ab21e3c40e8d251a7a31fc652818d11b121de6078c03182a308c8c28c1e8d431c8c39086570d4120763c783d5078e0c242ec85cb09ee220c43b881d19b1220e6498c6b10f6063454948778ec2220c43b48e58a6a12a2470ca9301362382398c731000123762a7843c90df210443748d98a6a2aea458c8b119e1235e1e783c723060d62458cce509ba3372441c2f718e6461462d487b99960bdc635487799b20bdc641454390ee150c64d48778a6a14c464b48758ba6172c2ad886781d6155242ec7270e4601145bf86bd16ad1d1639187210e8a011c5aa86bb16a521262988847a28210b240eccd1230a322a40dc53322c5201629b842c8e8b1c8c390874516a11fde22987708f9f07b43e2c7390f511e3e3c787cf1a091e3e3e2878e8feb1c9c3928b790d0a2ce23e7ccfb09c231aa3e2c4dd09ca31ca3d1c001045a445c398479d89be1dc23cac4530f2709a431b478f9a4a137c63f478d8d9221b4254477f98c6137c668477d89ca1dc23bbc2ed05a91dc61fa876980021fa4435872c8ecf21ac53647658d7a1aec8bb4761a2e607b23a2cb750d7a2dda023c6c10d7e011a3a1cbd9048a334a222c441048a1cba112c4230ba60f3c1ed81870462177422887270e46172c1e383590ab61d94112874305be239c51a8b49088a2d2a16fc42305be14dc39d47438e4e1c8c3a142258eca177421185d308a21c8c1128761162a1af43a247658846174c2e5855b0e461d9416f873b0a6e1d023b2c4230ba6172c2ad85dd08a21d243a2476188460b7c19d873a8e97082c0ee474995de1b0457a47458846174c2e5855b0bba11445fb8ca91a66444c1228aef026e29ea3a1cb57147a2d6c22288e885bf0b7c64f474195e21af4584473b97ee1104699472fa32e08aa37ac01100fd1bce46c88ef013e22da350c3530dad19b631f88bd013e237231fc09b013a2a1a2d7c1b901e60c5c091450d8cda1792284c2af01c50e061c086fe8a0312542bc85e0890f1c7c31f44838e460ca433986b6831307040c4447d855e098a206c65307f303b425a43b786da1bca1b5c7c310e90c662e285c908a10c5628a85a9091e17820c2c31b0a22170c3fa811e8257017c21b4047808e0f6c2ee85d307b20f3c095805900c2018c0328187030a039c118c5dd0ba60f641e7826308a205220c2c41f025b11441f2412b825a0024390872307b60f5402385d9002e04ac4f6801d0d561c9c39283c7030a0bb418486530bee17d42d78201080e134411883150352318c08a8ba8862b31ac08a8bae846330dc61f81a9835207aa0c2c7210e460f6c1ea80470bb2005c09589ed0d561c945a185090e4a1c842ec85cb09ee13f432c869c825b061418a87230e421c945c383db0bb20f541188c51083e04b44f6831916e6199459782bb0f462d0c61381031595061600287230e420f6c2ec85d307aa0f3c118841f025a27b418c8b7301e629940c2818886330c542ec85d30e5d08c618a85d90ba61cbc1f34087850608f2023c6ab008d020e02e800880930c641024047808e0c54391872107b617742ec85d307b20f541e7804901ca2424041812d031227b453283b701e62dcc1b583df099e2dac07680750012021c1c6823102850ede5e48b9f018a2fea041c7230e420f6c2e583c7010606cc56540838e461c841db806f0bba0f641ed804901ca24243928b87008a17642e583d5025a27b41fc8b63081a00cc570808317f630fc04c809b16de45bc23b8c370e6e19fc8a7440d80921c8439185dd07b20f6c0728909076e17640228725170e01bc1ea812d13da0fe45b18727173e020c2fb43f98a22122c15281bd006a036420487690fce1fda1dbc047030b0f6c2e983cf030a097602d8504828303ac3df4083862a1c8c39083d5079e299407980f116e62cbc1ef82eb03b20252024c41f0e421c8c12e89ed16c6009439387250bfa087c02487230e421c945c3831b062a011438b83d5079e0bac597808308190126390872304ba27b42e583c707b606cc5658b63004a012462f40838e461c842e583c707b606cc56582d9184e012639187210e4a2e1c2868045090e1c5c2ec85cb063604145be84fd0d020edc356404786d61c9c39187210bba172c24189090282114c1fc8477008e11f4041404782820fe402287210e46120c484848b054a06f43928b870e2e0f6c2ec85cb078e0094024804703662b844f68acb0632144431f8849109621843bd86ad02421a04280447d84d2120c393872507b20f541e385f703e20884149847d0d421bd48b78ba9018a2f6237acbaf018a2f82350c00304aa1a5e225809088fb303c8b78c0882831c8c3908b6f08fa120c484872707b6)) (q (ReplayFast.packedGroup 6 0x90c6604b71831609a40604b6f803200225b6c0690a9e10ea548caa11522041c4964b6b80d608ea5b4c22316aa0cec64f8243190d2d9e035823c96cb017c225843896c7097c0464b61880e20ea5afc6ef084920ee22c883a8ebb1c94390875c96bb09540ee4b5587b20f541e783c71a6647541218cf496a70164131430b86162d4c656824517a92d4e121824717b91e060dc836900f61e0236ac7270e4210a42158453008e1b5431b4b4ba2b2210e42187958e4e1c84114879508592d263f78798968f002c8bc4981930210a25a1c5d90b9603b427c4383879e0f1c1c146318e4e1c841ec83c7052611b43184b418e4e1c842338630967f006c2014b3da26210aa59cc01b00112cd602580e49667135c3f14843808e08aa375c35104791906010822085330a643208843109a213c8f08925106a1bac3844b2f8a62205a596c7c503d52cae88c83f0964f002c39c4b2385720782590c57111112c7e00c81fa877706f4417882d0fde1de406b83bb02452c6e2bb855a962b01940044b0d86fa098a585c02103fd0136026832b239d2c2628d851307fd1da63b483f095ef030405c8aed8556039a570c229125e1eea56fc4e5001a1dc256dc4e112911d663ac880095b345e41154ad7848a2b56008816b01021d563aa873095a303b488e4acf848a00445324955847e2552429c85304552b361568262958f1a843c2813a955b01840b249cd86ee0a9c1ee46d78dbe1b5c2bd89cc94e32f9c5f283dc94db326c64c83dc94d70ba40f04a698bce3282532d1790451278627289e094c70c9c530c51f0251293e11f895503d5291617481de946301842824a1d834a0c22507c4e105ee0442505c4dd07e527b62bf84508923124420049eb841a07ea4c5c98b0e1127a627089e185ee25224efc2e905a1276e24c850893b3091403f49d78992270a4c0c981100127562728948939f03b416a46d584d208b21bac6df0daa0dd438049cd86f61c02191c3230d6d271e07682d2906f116441b49c58856270e21f83e8938303b4259499b895a13444cd4837906e0fc24dfc26903d926f62f38f8a9377195422d49b989920f9a4dbc4c9018d26d619686b6936715042a385e0935f103c1f249ad89920fa24d4c6550969269e10981fa934b003435049a3885a26868af84a6933f179c75c499d8e7a206425284b70e7a1fc44cdc3f31333101c1f34997896e261a4cac5e72089263e13f898d842207ea0c1c15f0382060c2f04989897a1292442c5331109261e18884a4930b00848ab4983883e0f9a4c0c73f04511b6e205840087c3103c1f046d98db6178c36c497d928a20024bdc2f703d9205e40b842a92f3114c4bbc18b01811f56299880b1022204c88c915907e620cc215479b8f361f52406c26f03d9117622e880d105d25d62f3902a92e70f9c1f285130afe17824b8c5f90bea0cb44b7c5170d6d259e2f4902292c712944b0c407096e0f9a3bbc3310eed257e008873892bb09bc114495b90821c224acd14b2262255e299891492ab08040ee49538e7209a43dd822892a311648958428929f101c25b894d87e6252e8ae84a492930454006810f23121a824a3c73d100210a24a2c00d0e79250e24c80e492831cfc198822a90b7216c26b86f0840f09fc10381fa927b113c1f44935874606ca497c00d0e7124ae26e84e11f0524a6381863891bb10b42688453080922c629984010806114c2688885885a457c40548798a66464c40547578eae1eea435c28f03f5217e062800b0e621d5403f4853847e0782428c5ff095d212e1b88262908320d4445483981d20b4a41bc4291067101c21f83e48ecf1d9c39648318822006c028482b888210a2405c5330951089622c83f48377088c112417788fe05da0c2c1bb0309028e22980a28feb15a4428424b8496202a3f3c06911b91f6601588b08b5f142c2d746418e3e1902022c7f500890ede38d83b682ff06e40bf46af8e3a1aba356c71d0d5905f60dc817c8e0f1c6438347098e321c22382c7190e09034e0de80d281b306f406c40d5837a0352091c1bb0245047e0dd811e824306ec09046f18e361bc23ebc7e70fad1f2e3f387ca8f3720dc3cd473d8fb21cf23c4c7d90f111dd63ec87748eb31f643ac478790561e1a3abc82b0ead2036425880c8f93212c3e4482190be20823f9c85f0fe5209e43c8826904b2214412478590821e123b6c8410ed91d5642987548e9f21ac3a745c39072170a417c8330b8520b641885c28fc720bc2e147e1905a170a1dec7e307791ca63f083bc80031ca4000473d8e7a0002396c72d000106760db819c833f06dc0cf41a1836e068206bc1bd01ad068e0db81a287031c8c1c04509838a1422343c1bd0d0d032619280c881cf071407340e5838a0392071c1c501c5061e0e08186836706fc0d941af837e06ba094c1c302511c0639187008d6f1c9435b41ad837e06b20d8c1bf03611c5639087148dff1c8c37f46fb8e461bea37cc7230df10bbe03582ee8fcb00ac66e47ad90be1eb2212c3bd0b8610943f247db8fb60ef2492c3bd0fce1f92491c473003e101248cc05901b6024248ac42b094e241e21f916c91b3036c05c4883896e149c2534877885a205e8af84a88fd3137429891608f5719442f2474d90d61fa4887470ba23a1c2a39bc06305060074060408780c6021a39ac6550bc91a8639a80008ccb) (q (ReplayFast.packedGroup 6 0x33fc3f28d0919260cec29b8b5b045a21743dd860f1679028e05a8269230601148b78cff0146342205ac7270e420a6439387250bea101c05780ad16fa05240518cff016a327a0a4cb7d008a460c05780ad0e4e1c942fa84070056235c2fb82010e42342465486330bc60fc43f587f122b245d421681eb0a660bb44e78d2881472df48c180af015a1c9c39285f5080e05242e985cb0ab6028c3f5802b11ae1c8c0c0833b0a6e2d6c305885c83030fc464940a396fa460c05780ad01464564214842d05be2b442a1414980561f9467a8c8f016b0fc429b916a815f01140f1802b0e4e1c842ee85cb07b20f1c23b82930c6d02b603080a30a0901168c1804519b234cc33f85e9198901160c080450e4e1c942fa85f70bba172c05a84770056028c1ec83cf0d7202b433f870b04be44740a885dd0ba6114435c8b7d0e46172c1e783c706b2156c0c381490e920b7c3a040ad83021c9c39285f50bee17742e580b508ee00ac0518b7d07b20f541e783c710061c2c88e800904c602b405780610375060602287250e4e17dc0158b7d07b20f541e783c70302200c88d821f1752460c66c8c35001a1ce439887bb169506062ee85cb016a11dc1ec83d5079e0f1c33f88090bfe060469985e923a9060601585dd0b9602d423b88090bfe0e0c43a85e301da17642e584f716ea06a2022c0b50302011433f802b0bba172c23b88090bfe0e0c43a8b550fbe03b45a181a98f1e1d12022c1810e4e1c942fa84070bee080488d821f008906062ee85cb016a11dc01580a307b20f541e783c70302200c88e8742830300ac33f911d0615049e1348980816b00ac05187270e4a0f641ea83cf078e17dc2fa8201080e02d4401911b043e049c3a18181223a01160768ccb0bb2172c27b877f008906060158230824f02d439287270bee0f1c1ea83cf07b200ac401911b043e2ea409382290f761ce40068c34824f1c9c3908792816b1c9c39285f5080e17dc015872105ba19fc31b91650bfe09a414781ef0bc61a748a885dd07b2039401583cf04be2df4093830b16aa2dcc05a824319fe306422c883b16f610fc0c040b581462df465a80b50fd22dec65e8141190d049e01583cf07b2097c5be81270e4e1c8c390898115f22bf457d860f16ed049e5be80b50bd2049a05accb508b2301a059c5e91969028e393872507b20f541e783c7014602cc05a802b100600740f840b58e4e1c942fb801f0e4e1c840d5868281671aac39387250bea101c2fb8201014600ac3f28c67015233c45c2875d09a20bb40d440a989ca0bdc0d440a794ea2b7404d88c281471aac05380a3071a02a413480b522ca178c11f82290f6a443411183cf07b2097c39387250e4617dc10081d90cf607a425140a9871a088c1e783d90146097c11f8b7d0e4e1c9439187210ada183431986370bc602cc05486410fd61a142fb81d90cf644e2342c7270e4a443a320c22307b20f3c0518263047e2df400280030ba6445c8ac822b0f2a10a41988527087e02ac186808e8c1b1c9c39082988adb1c9c3908cff05321c9c39285f5080e1c841f887eb0c6617fc88b9159108634ca1c6c0a7044608c61ec83c705260e32053c223079e0f64051867f04bd028e053802101461c9c39281f18bee07c41c640a7814e1c9c39287fb0461029e35581dd043e008c051c0a30e4e1c9439085d90b96007400f80170462077410080a70bea101c02284fd09ee194434e82ed128101161ea83c7170a0c242b680450d0a19043068cd28d0b0f541e38b85061201143918cff10f6184459d464183520bdc3068c788adb2ef468283f30fe2251462a42318e4e1c941ec83d50ad9029e053801f0e4e1c9400185f5003a13445c2878f01462df411180050e42174c1e786330c6e178c22980a9096212d41ef8527012210b40c487430ff208c488686410d1207aa320cd2f048a2fca14cc4530c6d029e00f801d09a22e143c787270e4a000c2fa83d5078e0c24051800504d202d405391650bc612c41ef80910e86273c19891270459028e5be800500061c9c39283d5078e19040ee8201170e007400f80170bea0a6413480b50162029c11491650f6a1eec3dc85e30bfe4434898886f0d0a13440fb83090f1e12c425a87cd07be149c048842d0856273c39d83310d8e028c3718b788d0b17641ea91cf0e4a1c842e587170d3a13f453f8b07160625a457581030d0a31fa38bc2ed03ce1c5a14ccb87002e007c2ec87270e4a19040ee85f5080e0f548e7801d04022df400287210eca18cc31b85e30bfe114c05980a905321a7434d82ed09a2250638b81a918d62ebc4a48c3e8e2f0f641ea83cf078e318c5d4894918690a662ec85cb07aa0f1c27e830905321e3c25a8527085a273c4a0880085331c9c39287230e421c5c53f88cf160e2c145818b0112d22bac0db83970b3e122c1528511063646d408182990dd2320a3b2cb7d0e422ba43918ae70e4e18cc31b85ff08a626043b28ae51a652e1e3558b868c831c9c39283d907aa190400e80170ad919063938725170e19042fb4b8784461c9c39283d9078e0e3414981f10bed2e1639287210ca61a6a5c1c6ab00552e0632685e496ff2d6c0988a5e96fb344468a8d11029a17a465d44e380ce138a5bdc537067645da5bcc44117dd2dde3b28d328c830f641ea801b0c812dd639287210bb2172c8884b739a5e) (ReplayFast.packedGroup 6 0x2e1614181fa9707214438a4b7d8b5a06ba3bfc6090efd022e04587de855f0abc0734b79899613340594b778c060a2c11e47a191ca14d43d04b3f8876123421e441188222cfa2d9c5b30e2921ee2bc83e7092a21ea3f3c0eb0fce153c5bac5e3096909e6143827901592dce07482d3063a0b525b5c44b086d0dd63028374886710c4217843310e919be1cc81e10cde077a5b4c4c507cd2d8e300843c96ab14c4436c4a710da1b1a5a5c2fd05c60b3a3cdc01f01710d061c483410f3606825a1c40f0bf10bd607482f4968308342fc4b3d838a07040474b3b841a07f259ac1c503820f341eb8b629667137426f8c7c9643101c10085fa962731ec588c5e718ed2c1e0e281bf22f92c0e0e281bf003e11a405c470b81d21c2a580cba10406317257ec6b10cf52bee67385e719d52be60df81c102be3162575c7790e8d2ba61b686f095cf1ac42fd4ae58c9a0b4256ec45301712b463a7872c94ff0c840fe40bf864a0c740fe40bd817a000c05f4a79868a02b253ac15d0afa062220ac41500361002335c5f70bf21484194866b0ca61ada132ce85031a3c12130c261079609924e8c4590ee1273618e81de921b0a94245848689ff0c6c2888121121a035a27dc4ff0b8e13ea4d9c44b07c9268e2f181ff03fa0b4416a839b05520c9417380ac9327146c289840284b3096412d80ac9303019423484388bb3101431a86370bfe1762435c01d10d525ce300846d08711d2e26f84a48417082c00c89eb03be1d2c4a0c1fd07420c7401547e58af61bfa1eac255047208ec1ea87e48da31694368871491f7148428e83e691c318241d0839916cd1b7e36c86df0c921c0246dc06b0c121f340f081dd04760dbc3fd48d7874a1c52461c06b0c1221d43bf487b8b4202cc28a851307cd21de16e85a907ce144c059487587d210ec1f2851b0b4615dc24780b28617168418547e584aa2d743de87e503c1217629889a290872ccc37847e586de1f92404c60304711fee304873b04720e6c3f2c2a901591f7e2c381888fb3160c0c447cd83c20c940ee421b8436077a3dec25516ba0c940f047a58a2613f23c4c78910011e5600e828f03fd1e4e0ee837703bd1e3e10681dc8eff01ac21c47758a6212a23b2c37903c11d7604c803a8eaf045402047438a6221da043c063050600743018743010d1d4e2a689a88e9b08f41b882388e93085458f47458c0618e2185c51506151d0e0fd8239073219be18f87268363180c142874103620e740d941b18c060a143a0866f047a0e8c0d847418b6216cc31c41b180ce06c239dc60916d51c9e156837101591c9610685fa8e470c642aa4697803a1a5a390cc5d17421b560e281c300321b5238bcc2502d63162385c1bf03820d440ae46d58416013a355c1c5037e1a5e14180b68d13137c8b04685879a0f5c12f40a7887e023a016c1c511f606fc45d809f11b61a0c08188e1022a0f4c1e2830903de07d40538405005a00e439e87f107e630f2341c1c5037e070c4e88897013624da33fc659096119be142823d000607fa320c11107ea1dd43f8407f80fe00fc3a787528c67153421d4631873a169c0ac81ae8c1b0ba416745e180b2036c48c808f0bbb0df418644ab8a2612ac27c45d98b560e9434c87148ba7193417382ce8a4b149409445cb8dfe15b62ff8543895e1c02280c24513b21d5c11443dd8cde0dec2f285ff0dfd0f6620d85fa87ab017411c839b04750f3e049808f055e03921e3c21305fe07f2015c02b13990e0e0158972830700ac0c14315805626ca185c02b0a010b760158314845b00ac3de40b380561782056c02b07b9011e1bc80e9061900ae01583b9005602b416e85e317062d048b284530166011c11687e5061633c43288ce522c22e0c11682dd061633c43288ce50bc600ac5a087e509be319a185c02b05ba178c8b28b83045a2d043f280ad0166011c2298681078e33943ec9160845b08b45c183cf07b200ac16e85e30e4e1c8431986310cfe097c8b2846d0e4a17d42fb838301662da418580690d2d08b616e87270e4a17d4203802b0bc62e0c39086330c6219fc134916508a62d0411487b5223208b41f88cb4845b17a401582dd0bc62e0c39387210c6618c432683d51a5902ce01582dd0bc62e0c39387210c6618c42a185e9045a19fc059422d80560b742f18b830e4e1c8431986310cfe32b2059c54305ba178c0158b4101660b742f187270e4218cc134916508a61c94116454385ba178c39387210c6609a4015916508a62d045c1872519d233fc116c22d0e9a1ed2251c52708a610f21eac67f0bd632fa1e3c65905b90e365bf8ac0870717741ec8b3485bf04cc52142dd80560a6630085e484632c4458986bb161d05365908486815b34cc0568d3307b20f541e783c70bd205348ea41f7889618f2093c453024d07c612282288377167c1cb8992835726948c4810a83532804081891a830327c4540813514f1052604d8099130102d606d8050815f181c1ab823a815b179c69c40a382fa1a1c3f7879080571aac01540458a72445c11586190d8d00ae0579183008a00ac5be87270e4a174c2e585f70bea02b4100840711ae156c05a82690146114c0a481e90f521e948c09131222e0fcc26881f7030234f40548c82830300ac0c08ce9193e061e19d822c830300ac2f381810fb21f3467641818452185c36a41498e46)))) (q (q (ReplayFast.packedGroup 6 0x18fe0df83170be629da2cbc5db07a606fc44688810e0e1a0435b865b0ce21dca241c5db0b9a0f4c1e2869107632e0c35b433d837e07041c2838b152a182c0bd4123837e034c09881c5117a0d7c1dd80cf07a606d40e083cd067a29dc01982a1062e0ec40bd8483157a1c7c2458597070a2a543058abf0246244406c80f10ec62a3490187ad0d5e012432d839082470c5c1508033037e07041e683d700de01cc0b581810246099c3bd81c70f5e01222cbc317054200cc1de86e90c261c12241c1c5037e22f40da86230c4a2ad405e8a8708fe18fc1c38b8b0e510ec61dd8317038a06fc09888bd054200cc1af81b50e320e2c3748925077a05ac446861301b216e4384433d837e034c09881c5117a0eec06781b503820f342ea86ed067a0ec4187831b06262a5455f8a8d0bde2af4245860b02f6120c34086951576165c383888b106a1974410c6730e01120e0df8131038a22f41af85db09060c8c32e8ac10cb61bc443e85718ae22432305c5db0b9a0f143498b8306450cf60698131037e033c0e0833d070e0e2c543817b0c4a2af43bc8ac10c56182c3edc5cd078a14bc38a460b8e1a182c6984779879a175437f86dd8a561c022cdc6070db90cf606981310dda07140df88bd019e06d40e083cd0baa0cf414b82a5150e2af431085f10c4e18945578ab502f61b7c244859b0dfe1c2432e8840867b034c09886ed038a06fc45e835f077606d43a383bd0ef2184c3f08aaf067a17cc55f47738de22b0219ec0d3026206fc1dd81c5117a06d4376835f0e8e1de41de86130fc22abc2f88abd0fb61dcc492888110ca0f342ea833d0e02196c357433d81a60d7c09880cf037e07041e683d70cba2b041db86f10cc21844546818103b2097c111833c8fc300d424487d182461c160b580d88ddb06fc38f871d157a17bc55f46e980660a84575812281a707040698a5f0dcf17541e685ca8a5717341e286cb07f62e0a069c1bf0382280c1c483bb06c2034c52e831b0a2214ac356c6e10d1f17fc297c6570db914ae0e081bf019e17341e28d310a561c540bd81bf0382280c2cf871b038a22b40da852f14b60a942458925084a219437686ae8a5f06fc0e08a030b3e1c6c0e288ad036a1c24443888b111a480c49286af052e1bb451388350c4e11fc529452b8e3607040e288ad019e06fc0da86810d5a216443291e1124a0a5c1528a2714b61894382817a89d3194c1c6c0ed05aa1a6420640d38dc20eec06986d9019e07040e288ad037e280c1188bbf006a00cc52385f3142108c61188335883e07140e180508463005c610818d1901048602b8033177d034e37085db0b9a0f4c1e280d30e2a1adc2ff86490db9034e0df81c114060eec0678693145e040c3868c80819f17340e083c50d72034c38a82310d1e1a4c34880cf02420cec1dd838d02622954517810906690e360df8a951576041c19ac6c518c904860df85d5079a1ae437f8aa316b62d44598810918ee1b8c3588c7a819f1ae42e683c50e2a1a042ea83cd0dfe06fc0da81c30a5614d4297833506720b7c38d80cf02660e345488aa10a0e20b441084e8819f1c6c0df81c5036a07044fb88a5145628ec081830f071e141c2748c771046467437483b50fb61f840678120866b06fc0e086e68463034c2ea83cd0d721bfc0df81c104620cd4373c137026a1afc50443358d7217341e287150d0207140e08599066a0e3409988a5091611fc51f8623146d0cd619a83388dcb07140df88b5054a2a922ccc1bf03822a9c0998a4085bf06fc0e082de871b07140df88b5091611fc552862315390ce60df81c10386244c099892c866b14bc29581b507190be6343816b023d08c635c85cd078a034c38a86810baa0f3437f81bf038208c419a83390dca0be452e8131157d0be61dd8681038a06d40e0871d06361444356885910c221943e88571124a1b9c1c6884f026216742cc8191115a294c52a82f9052e18bc34c8a1e909f07140df88bd121a0a5c55e8625150d1b9e0e281bf0dce04c445e890d08fe2af43118ab48dcf07140e088ad121a11fc52d862314a51b9619d85d5079a1ae437f81bf0382197452f86e50dce34ac67387dd8c060fea32ec1310aea2b021ddc1bf0382070c49c813112390e3638e831b0a221f72118c1c5037e06d40e081c3154623a45ad8a3d13622d6438d857506361444356886110c615c44868b570c462d342ce847f1069034e2ea83cd0d721bfc0e281bf036a07040e1817b0e320e345d78aa311d22d6c51e89b10b3e15d432e82a505420a5c5ab8ad3046217bc2f8862716b22d145a68511006a122404d882f07761fbc0b580d28cbb070451e85d5079a1ae437f8b5b0aea0db40df8aa30b3e0e5c0e189b1038a23a438c81b5176e2494432884f16ae19745ac85ed168a122428784248cbb17541e686b90dfe2d6c0e189b10a221974357484f836a249442781c5121a23a25dbc1bf1546167c0e189b1038a23a438c81b5062e0c6c5698b590bde2d5c24585f3090e2d14426850f10691ca606b87ef0e510e360df81c10d821af41c64baf837e070435d82df85be2aa25d4c1c503820f341eb825f04ce01740474ba3992a2f3c2208c9c973f17fc8cf4b9b88962d9421d8981045a0f924c4c4dd13112e5e2be830c84cb09947784b918afa17725c3c0e9068a0b4a0dec677027501f60dc81bd00f9) (ReplayFast.packedGroup 6 0xe2c14b831b1315009e06980cf038a06fc0da81c1079a175419c802713ee22d408f80d90b320c6c09085b9091611fc5528a9d0c46189c2e5817b15060b7c1ca829706da262a090c0d3067203642cc85110636047c0df81c1004e27dc2b481c5116a033c0da812302f6164441a85c3111609341da81210e120ecc3f0816f153200cc2f88a6e8247047c069833901b2166428881bf0382009c4fb8569036a05b42e183b5049a20d4431831b038a22d40918a9d02e618943738a830d5e0b7c14b809d0cbe1f8406a8a9f02e22a620b9c1bf004e047c069833901b2166428881c113ee15a40da816d106a213455286e5090d05be1da824d0fa105b601381bf01a6163c54e81238c46048601386e5037e2a94069833901b21664288831b038227dc2b481c5116a033c373890d05be2134422836d0c26135c0b683b70cb6197c330860f0c222a7c5458a9b02de060206cc11f037e009c06981c102460364090858d0b222a84241817a823f06fc01380cf03820f342ea87190e362e4c0bd86dd155103660df802701a60ce4285850f153e2a640b885ed0dca06fc5528123038a22d42f98a6f00660364309811e82e306fc0e288b5038227dc03a83df1535048e0df81c5116a122c2448aa50bda2a62090c0d3037e070401389f70ad2071445a8339036a20d43f185c310fe1ec48db91f5049a0ed40908aa50bde17b45378a9905420c5c3f0412181a606fc0e0802713ee15a40e288b50672033c1e685d50c760a94090865b0e020b7c1db860f0c222a6c0c08123153e05bc54583130fc20f7c54c416f837e071445a83d3079a05bc03780d900660bac0ec8a6e82df0f341eb826703b20f7c2fc4123837e071445a81c113ee0f341eb80f30cd205fc545806f04ce071c0ec8a6f00660c5c1024121837e07044fb83cd0baa2ba455487010ce22a7c07984c2804f034c19c81c5037e06d40e083cd0baa04cc2c988a5024605ec38c8121147e122c01386ff0e021b7c32d860502de16643388673147228a42b1850b01ea1f8c62091f50a6613020b7c1c101a604cc0908593037e048c0bd87190baa0f3401387010cb60ce418d85110d4a07140e088a5147e122c0da85f50d5e218c41a85650ac628d41ef8a38804f07140e080d3026622940908a3f09160a940df812302f61c6401385930672033c0da82df0db2159c698816f0b320c6c2888425106a1bbc43186ae82df07140e088a504622efc01a8033146617cc506414d829a1c22098c3cd0baa17fc36f4121837e0704091817b0e32009c0e280d3026622942c98339019e070c373870905be1b64443888b111a159c6989203026216642f785ed02422832098c1c5038222940da831b0a221abc41a86ef08fe249451b82970c4e2882091c027038a07040698133114a164c06785db07a606fc0da8123147e1894311861d0dce288451b80bd02620b7c14b809908fe305c610871b0e1a214460e86b71836166435386a916bd048e0e080d302660ce406785db0b9a0f4c1e281230b32182c515810319021c341d84123838a070409988a509160a9438f8593067206d428881230382159c3738a42826307041e685d50ace158c5218a390a1a1c02091c835023f21342434027838a07040698133114a0ce406781bf07660e5c0c9818f07260e3c0bd8a21145618943058a3f0b32122c27f8033004e1ce450687a90ef207bc0f38cd70c561c343ed40d3837e07040698aa3023e2d5c0918397072605ec3128b0e824707040698a3d037e2a8c08f8b570dce2dfc1b68575038626c40918b590a220c6c09881c511d2033c0da816f02f6167c384888b111a20d4492847f052e2d343138b0e82df071447481bf154606d43128623161e2d3414b859d08fe10920b6c85b0d5d047e0e180d31362048c5ac8511063604c40e08a3d038a23a40df8aa3036a0f342ea83d7054a122c0c28b7f0dfe1c04324816f023e0d941b4816d02e22c94578891100662b4c0ec918d04bd05be0df8aa303820e5c295817a823f064424582a5084a0ef40b781730c262054343818d023d06461528190830b0a94288831b06da06140c8c197032a06441de8613102a0be20c2c36d0aea122c1528511063610942e18193031e0934343816b0309048e09880d3038626c40e08a3d038a23a40df8aa3019e176c1e981b5079a17542cb8123062e0c3c1898ad316622c942f7860b16ae05ec245859f067a1c0435b85f316fe1a045a285750a1e06ea19ec1c31362070451e81bf154606d432d86750ce62d3c5bf856f0a16210a098c0d3037e2a8c06781c1079a175438c871b172605ec5bf86cb0a85048e06985b70b2e048c0e189b1038228f40e288e9037e2a8c06781b5079a17541eb83bd0ede1d1c3098815067a135c3d68b4507762b4c01985af169e04c43808b7f0bda15d41db820516ae071c245861101b22bc403782668777034c2db859702460eea2dbc1bf154607041cb838f02f6182c59845978382034c51e81bf15460f342ea836506da2c944108b7e8777070c4d881c1147a071447481b5077a0cf42f98b44867b2054309850f0fc104c632d867116fe15d43784123838a23a415082a515a617bc5ab40d3819e07140df81b503820eec069813106be22f409185b70b8216f428585070a1e144455c8abb155e2afc19e848302f6165c31f892505420a9453b85f11579)) (q (ReplayFast.packedGroup 6 0x300402c8033174a005c5838127016d00ce6468149180207140df803308561fe44009119221a1cfc114826901a602dc00f801d18b2324464483f107ea00dc08481ea8067323406681490b26179c65080a30c36159c019838906c21afc0d0836b0de100ce6468149180207140df81c1038641ac115845301a61ed43dd80bd221a0a3c64481e9125e00cc15081771225028e2c98b8d07a607041e683d7078a1a1c051875f0ad2158c29487c314da068426483891471033641e883f22621cfc21480d30451028e0da81c10386122c343875f0fde1f0c417819d0342046c1d783890146244a038c1c100fe07141e683d700e246541314071837e07040b0802700fe323402480cf179e035c0668a1300e22b6206bcc8d019e2f3c0e08a1b00e2035c06c8a6481af070450d8071191a300404c8a64819f07140e09194819b01242c98389084606fc0e08161004e327403f8c8d179e033460081a10f2e1e6441387ef019e036411487bb0f66466430d82a509162c9c06b40d9838a06fc134846d0179033e2b386bf0a79033601381bf038205845e78c9d018a2e942f482a31909032e0df81c102c2009c0e283e5081e101c64880cb179e465459e8c9500b220ec60040cb804e06fc0e08161193a179c65083e918520f141e683d307ae1324536863d174a00341f2840f192212dc03f8049171a06d40e1806f019a032c1318987142a259457a8aef0b1a134c0ba8569023a0e24212407f809206fc0e08161004e32740e2811f01b2033c09b85e9190a0f9431e840f234e05bc2038ba519222f3c005807f0e721cf43d487f102e60fc209bc0cf037e07040b08027023e03640e283cd0baa08fc04a8bcf026e01cc5258a3502f61ae435f86ff149905ee02480cf037e07040b08027023e03640e2823f012a2f3c09b80731496164c51a8c9d0492088c1e685d5194e0d0430386df013608dc3178a48826f06fc0e08161004e033c0e2811f01b2239c4798137038a0f342ea86b90d7e1bfc47b4137837e07040b08027026e0f342ea818082e7114c0df809b01a6300439b817183d232220b7c027037e07040b0811f192a07148d38bcf019e04dc06c8049079a17540e1817302f605bc4d589c902e2060665386070a86166a0bdc0110eaa1bd20b9c027037e07040b08c2882e30f342ea81c30d721afc37f89ca82df08040e281c300662e940278003000a005c00d8af918023244082895082db1ac42fa414d8d6217da067c1bf038205840138c9d023e07142ef85d5019e114209bc1bf03820584013864d194206fc0e08161004e048e2f38c9c8243252c1fa411f8c1206fc0e08161004e32742f2864d14d103660e281c1087e2e8c04a91a71751033e8d385e91909012602485ff0dce14ba024c1bf038205840138ca7193a01243718ca10b9a0f14067811f15462a0c35d80d91555047e2e681bf078a1afc35e8a871586036638a862b07f5033e0df81c102c2009c6538c9d00921b8c65085cd038a0f1406c86bf0d7a22f456180d30e2a033c55a40d9837e07040b08027194e327402486e3194217340e283c5154622d435d80d315562a7438a80cf8c520fea024c1bf038205840138ca70baa0f3437f80cf009217341e983d7078a2b0455486c106be2b2c38a811f01b20e1c1c2833715122a5c646862f0d3210341778a6d0a62325206cc1bf038a036445f411f838606fc49f830f06362a5c3058ac881a709a40e281bf08a6034a067c027037e07040b081c5079a175406786ff194e047c0918ac1155222fc3608acb0c4a188c09080d31511048e0df85d5079a033c37f802703820584653811f193a17341e286e3194204dc55186bb02462aaa09bc5cd037e0f1435f86bd1586048e38a861d07f5047e5528abd0d7e2b12067c131023e012401381bf038205841e685d503861ab4090893b158a033c3804121837e188c3738ab6823f009c0df81c102c21ab40988453038a06fc08f8625017a300409088bf013a2a22090c3cd0baa15b208fc1bf079a175436e8ac481a702f406940cf87ba2a3c0788c28809307040df802702c201240678a0881a7027460040cf8baa0f3437f85ff0e0207040df81c312160f7428689f513fe03d46144049837e070450189f702c2009c37086bf0d1e329a013c1c5037e070406780d3004e04dc09a889d00922814152848b023e04840bd838b0299048608f81c101a6009c09b81c5037e04d444e8049140a122c38f81b5079a1754090890d109a20d42b38563141227fc37f87010d961432090c1c1037e070c48585070a2228042418a06823f07040698027026a04dc0df83cd0baa047c1b0835d141227d41ee8700823f009c0698137026a06fc0e0859102f6163c4fe862f13e60e1c0e1890b0b1a28042418a070636071444e8049140a036624582a5036a46d2024c0d3004e04d409b81bf038201242c8858f02f6188c4fe404981a6009c09b8135023e03640df81c10dce28241b085670e36071444e81c31216033c0da8835105a21fc3d887f30de201244fc80350811012632d81bf03821b9c50481c5113a070c48583d3079a17b42f88a0713de198401982a100920e444fa411f837e070c0e0890b0a1e14444fc85ed140d036601381bf01a604dc09a81c10dce28241b0871b038a22740e1890b019e06d42dc847f091227f44fc86230c4e17b40bd89f3140e) (q (ReplayFast.packedGroup 6 0x1afe3238afc8d7324a436446ad8c8e1ac433c46ab843e2912354c653231d0ed62998f5a859300141da82c90bc91a9e29a90cc8d3703a4788469789c20d8a343c18d0f4119fe15980e48cfb09a40c3467b847e2b62339c527229919c621f83648cd313844c346618f06453232fc7c51019197608a810e827f063409f43658a6626841b2465b8e7a0d8c40088dc8c934504402463f8622207231dc533108d18ce4a288188c5314cc843462581d23dc2311c33b22fd186e0748fe88c2703a474145d98bb21a82189c4010626101227ac18d09ea1a82308c6012109183e38c895a8c1b03a47bd460b81d23c1a2f6c0e91e2917668c481108b97160c1e745c381d23f9a14fc6470b85068e8dd81a3053e22322e1c6b10cf90c4e0bd8469062626022c9c0e91e1116462c885928b830bb408e45bd84aa07822dcc6b10d3516de29b842a8b67001410681fd0576077a2d7c6b10b3b078406bc67d01ae19ea2cdc657231916664f5820d03be25040ee459785ee07aa2c9c60307a9164612a83908b1b11cc14785d90f29162630287348b0f03a47bb457b81d23dd229ec0e91edd11c607680e91d51054e0a9853c88c311c423080b28aeb10ac3c4813e8adf14cc40c880111ba202a2b6c47908b915a60618169011d159e0748ff2890f1ce4243455f81d23c122aec7c90f2113d63c2813e82a700140c0828b08e6054c27a4543a296215229ec005000e11cc0c08923051603041ce8b7c89070014003846d090514ee0768f5c8a5f03b47a9452b81da3e1a294c4bd094d149622091230a471d64215450f88b2211a285c39d035d141e22c912c89ff03b4074900889c710fc48c44d789be202a260c4c11a42347c49844d3848a0202261c245045512ae2d881ae89470edc8ae874a891712f43a5448981d23f6205ac51b0a3e02d21ddc007077610f2243c7bb12b9120e241843c867f1fc440c833e890706041458631018111fe26f87668237036c002811a884b0d4c11d440d8a660a9a08dc0b50236014a1ddc005000e036c1dd85a701710eee002800707751026182869e87f3137c1fa43dd89be45a43a543bb81b644ec05c83a7874e06ba1dbc4df07e50ed614281fe876717142e784f687630234048858706190ebe2d18b1a8757268421543a98dc62d521ccc08d1286024a1cbc37704bd0e460e081c501190e3e1b78130871b084c0fc438b860a07e21c3c3a100550e161d4869c87031774048437f803207f21bec32102510db62bd86f886d70a143a6436181da0d8216cc2d901fd0d96299842a86c30c14168435f842a01521aec0ed05a10d062bb857f08750cfe1fa84a309510cf6299914286732004215433786a220e2197c559004d0c4e185843c861f171c2ac42f982d20b7e11f809284a3094413d8238854f0c4425342a5873229e2150c5730f01060e02d8182852f017c5cd424d80d61fea124c8750871034e24680d284630c7c4e6420b803a2e12102c65907f1079e20d8b6883b319345a541bb80be2daa043c0870f29067e2d084aa833b1814319419780c61aaa0cac0630d2d064e142874483230d44271418580ce1baa0bfc57502fd036630480d881170df4045418180c62dda0bdc065160505de1d585b282eb1b54105417380ce1c2a057c067015d05c6076867e82df0cbc2924149873e1b4209bc60916cd0136291804c826319644e741278cb2271a08fc5890701047632682e90c1a0cc4429411b865604a206cc06b0875035e1bf85810dfd034e24783e4819b157c2e2855c819713941f940a3854e0a4a03fc4dd0a660d8a038c1010ed60002024c05f087500de0e281bf156a23f404c8b16806711b45b14027837e07040b081c5079a17540138c9d00fe3234019803704860124642403780fe0f341eb803704be00cc01381bf038205840e285d50093460c37f8ca7009201c405186bf0d7623b2051c8eb0d822422038c049004e06fc0e08161194e17541e686ff0b9a0f1438a86530066009c0df81c102c232742ed81c50baa070c0388ca10dc622bc44d838d1852133c07988fe80e30f4c1e683d7078a17943008c950a6229b42648679090612b2024c027037e07040b08ca70baa0f3437f8033193a071447489030d7a1b8c4828ca10c9a0ba4306860b0cf500de038806f0066009c0df81c102c201242ed85cd038a070c44888c911a2227c1c48593006e15a41af817d0d721e2c3e18825033e14ec082849f119e04c438684f880e300cc01381bf0382058403f8c8d193a07141e685df0baa0f5c5e78263048a01c42288ba3119501c60df81c102c2009c019807f07ae0f341318c9d191a2f3c12281c51192234401b86b9113e0d7c2b480490b260e24211853d10521f5c19f4037838a0f342ea86ff194e1afc46a4033804e06fc0e0816100fe32340248c9d038a070c0198037192a028c001805f00ca01c45e78c01174a091404c809b00a208a420387330f6a2cac64840a3887e180421d407180be01945e780c5180100de21f8c8d038a07042118ba3012a08fc047805907ca300404c82290f6a1eec88c913100b230042078837192100ce0df81c102c2009c64e807f191a01240e28033047e090c1228c85179e023402c805f1802325404c809b03ba10a43fc910d041a08040b84033804e06fc0e0816100fe32340248c9d038a177c2ea80cb00e23254228814900de) (ReplayFast.packedGroup 6 0x11dc29384b70daa0fe43418507104f2ec408a8c4087f32e643c48bf8805b1964076804f0d0a2914174878b06ba17940f983f9001100a601680290ee11f4610681f8809f013c1e683d704c6016c41087d108b5092e12585e49047460c41182628e6b10fc397455186aa154401346d3820a1dc21fcc15b0da62082125c5cd079a17541eb85ff04c617743f040a3837e07040748c3d02ba057c19885270e5e08ac21f87bb167a1ce40088bde809f028c02783cd07ae092c002801707f2149c39a8827175630e44a28801105a10aa413c1bf038205741988527047e0f341eb882d0e5d1cd612583f90b9a175441e43f9800a06fc0e0815f1051092e05181c5037e070405b80b90c5a092c1fc815f22aa20821fcc5cd0baa0fe441087350aad0fe60df81c102ba0f6c336424b837e17340e085d501da092c013855505ea155a125c0a3038a06fc05b80b90c5a042616585e4809f028c41381c5037e33dc0278269017a02dc2298017176231b46208005128a00343f8877107f2134468586f11a26179c687404f8146333466f91290f6a1eec88681e9040231040e281c3125e2ec400b804e814720d4608824b199a09bc11f8229106a30441258ccd04de209c67b83c501461ed43dd9119221a20340f4820102122ec44978c40821307140df81c300ae101c1f98c6d020e04244934835879a0f5c41685cd049608fc2ea88350a4e1cbc1988839107b20844dd8556907306fc0e08a66906b06fc0e08829105f03a40af482d887e2cf41314825837e0704512809913f9200e20387688497209c2e685df08ee0f1405183d3038a06fc0e083cd07ae070c66f880319b6302c22c824b11722254412808f087e25440828c64849706fc1e683d70386092c1318459038a07040e1808f087e20ec4a88429080e00d43fc8bab221a015c1008c65020e07aa413c8271053460c410c5cd079a17541e28820904f0f341eb80e91052098c11f85db0b9a07140df81c10bbe016c89b808f030605746058827182120a6074823f0bb617340e281bf03820f342ef83d7105a3334663826300b6023c4148182905b1a1411f882d18ca09bc4ae87b5221a07a41008c770bce291463d482d878a0f4c416830901d21a1411f85db0b9a07140df81c1079a177c1eb826300b61f44047818302ba0b4421f852706620ba457d895d0e5e1ed468b910d0db120b607485db0b9a07140df81c1079a177c1eb81c304c6016c0478183106210fc293882d19be30e45d5897d085520b611f882d176231040068486905b08fc0e281bf03820f341eb8b9f04c6016c04787e110530574413c43f0a4e0cc4397479b838a06fc239879a904b0f341eb8262904717342ea85550fc120861ac855b004d20566668ccf0a663222336c5cd0baa155c1aa8554806f07140df866d006d1fee2e685d50ab61f823f9c4df06c51fbe10f80568fc3009c2ed85cd037e0f342ef83c50fc11f8e8bc814a8fc30d6407481828fb707140df801d051e02da3ebc5270662009a3e8c5db0b9a06fc1e685df0baa0f1432b86590aaa009c165818306b11f2e32982d08f93005c58a474d873e0d623a5c64d13bd1c068a5874a8a3315fc267420984120b840ef439d8cb203b41ce874c8253146409446fb83be1c9c0f0438f860a0e3c1b04581840a1de428985a909f9150637d87010a8216043bc47c380ca03023d9c1fd055207fa107c20f04fa2c7a193c32706b9146628c851f09611ec615980e68bbb016c02f855a8b07160c2ee46a78f5e3ff435390c48f5f1ebc86a85371ffd1ebe2998531200d0aae15586368e5306243ef858307d117f6094851f07cd0f8e25b83e2893b12742fe4239855608e224ec49d0e511eb602e82550469085e10b81dc8e371934174871a8f4f0ab458641bd837a204a3ccc4e109491e5e3a58961076d1e461bc87d8870f00443964251863a09441c384e682a7018c0a980088f171934169478981da19644a489a505da1db416882d70de90a2620b85f884ff09fc10881f884f70a2413d47818efe3f847ec85311fad1dfe89985370a6a412a3bdc92b09be411a314c629211e3fa429b90808c5318a429a85311fcd18a63148ff08ef319644e045798af210cc58d83e88af315e4217855a8ee70b8417e835c8ebf1d7c066476f8ca60c1435141118f4e0442187c577061e133a3b1c6fd0ab11d7e2ac85790efd1d6609882d50cae03323abc0e902ba1d361d182d48e8f094c17281e0895702dc25580ba86bb19641ae47458b060c32282c0670a091cce3e5888c8e530adc071471f800a193417482d10e3719bc169470b8c96001418584b08e0f192c2594705841a077a37cc20d0c4207e237ac115001a03fa378c64b099212c2248c5770a261684059430b86160f9a092cb3f024a10f2185c3e9061612ca209c413092217d2377c53509e91bb624d82ae8593180c16446eb801a1d5a1afc01906bd163643d83e8884b00742c6436b8c060daa1b0c65106c109463038424832f01741284087810e00740cb46e98a4e059a1fec01d07f90e9e00d80db00b2248c23980b9227616b41d3427b84f602b2373c76d01f91b9629a836286ff08541bf43d580ba0f522c8c05d0b210c4e0328469003e0c4a370c45302411b7e07490048dbb03a47fe46d985ee2032368c5130d3d1b2e20383b689af0c4426b46c18c020fea241c6090905)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2de4148335000a20fc0e081c50c5a46540b980370eb2009a01bc83f02e607040e2862d232a02dc04b85cd0bbe070c414883108ee01741c885d5045e0d4c2ad8037104a07040e2862d232a0f4c1e683d7078a211400a8cb7190a14dc8ea4845988230a429b8c56907f20943168b3500060cd441440b7904a20fc412862d00b22cd414580b7105320944148845174d20a641283d3079a0f5c1e2800f001a0bc2412c1c1038a18b48ca91a7005246e4414462d8c5a20940088013185d20963168bd3002a2f12316c7ef0c5a20923f7c1c50386107c3f748b3896e128a07dc115134a1db407d40b7838a06fc00b80b68fef020426f87f6915f08042df48ad8fae223c44ec075112701ec448488f838a07040e187d7121e01dc447413981021a843c2813890fb227443e47d78382070c48b81c50386259403988928273063409c87d70e2d22760e281bf038222744fd8073116d22760e281bf038201ec03b889c914b304429b8c20914314c48a144f5810213d4685888d1a4d13d604084f50dde14cc68c489b8a6e450a446c53709e9222e0328972910307140df873d0f462004134842d08a602f243fc5310d2d21f60e281bf038229ec4f880751165219e0e281c111de2bcc0398a4890c707040e1890f00ea259242dccf9100632423f0ccab19860cec6424717831a2b1a342c0270b9a06fc0e085d50ab215540748684894f17340df81c10baa009c433815c865f14c434440f388a6211a06cc01506c5033e39c88708103222c0678081087e2c4463d85cd079a17541e289ad01d21f841ac832e819f033c6368081087e07140e080f301b231dc5d4844111190366040843f038a070406c40f398da020421f81c5038200a406cc0951796110463b40cf962231ec1e683d7019e1c5c06c82e905a621f40f040d998ba0ee44318081087e17341e685d5078a32040798559004e03641ac40f3819e218c638885b096e2f2c0df81c100d2057c0b9852718ca129c120827301e5218e5888c7b13ae020242dc9c301011c5e588864d18f503ce0df81c10456052c198815d18b102060798c6d0c0221fc5e587170102091c63b480381d6218a38bcc5d010208fc5888a6b18f502065888c7b07f631f44018bfd10fe2f2c44d81c5038622045d0883118d21cf400087f110321d44040871718e2216c4b18a0a8e2f2c4463d887f179603cc636864b0992266c2a78716910321fc42f8bca900707140df8803032a31940798c6d00ca007405b826910fe2f2c44d8880900703cc636817b18d2019443f8bcb1006226e0088c24900707140e1889b002e2c1c4018050913731845888c7b038a06fc44d8453017a09a44218201148a2c0244dcb1118f61da43b8840707f626e442d487f81e6033c63640f381e61f86588885118f503ce211888b005231945888c7b01e61f845e5889b111603cc0138331190231945888c7b0e5e14c463884c90ef103ce4458423104217340df81c10baa149c2aa842b01d6200439f887f02ba17745e580f3184921fe410802918ca0cc40ad887f0455226e1208a6b18b921fe0e281c110fe02345e5488da34e2f2a445cb1118f6221e3018b8091031ce43dd81f118ed21fe1228c7690c706fc0e0886290eb06fc0e0887490fb098c11985e490f700a48dc487580c20572431c54f00d2057a401c4531005218632b835305a9216e59983f918e1215662c84e51945214e0e281bf051602da427c4df067d21365e280c517f100fe568803e908b00545ce48438f8a07a241fcc05002a2fe2016c1bf038200b241ec01304822b6241ccc91187a05ac5ef4835a2f2061a379c8ab119e01ec47840a3838a06fc0e080a30de620d45718073144520d604c809d156120b6293842b085a114c0514825973a002c5e2482389ba202a390c00f04062cb237cc52706c51b5626780c68d0b01a40ae462d801a00445ca424b8b9a07140df85df08ee18b405b411d88820ce4222811c83eb1a7430e85f4823b30e4079c0110e79028e0e281bf014603cc08e807b1166027c462411d838a06fc0e088a1013e2272079c1bf038201dc04d807513e1028e02780751049013e0e281c1119a01ec4544029809e00a405183050f29028e02780290d0a0834051830503f9028e07986850146013c014823f038a06fc0e083cd07ae000c00281f5173e20840ae815f233e0cc429386f90c56098c5a0876f011e101c268843f04961cbc08e8c0a8497013c34280f304d21b5411f8cdf17622b84620411d88561cbc3fc8cdb223211641f740f38d0a013c106838b0051028e027802100521a141828b3a805300a402783cd07ae2d4c3ed402d80c2057a014c3cd07ae208c0278029004203b432c824b001100a60278685038e00b4014872117fa31b46128c6918e211640068b330ee100a6342804f005a176c2e684fd0bbe11dc36a81c101460fe40148bb117322ecc5ce84590d062944079812080530fe408e8c4117f21164014411d87f2045449789a50f76451c34189491816307460982ed1312047460d43f989be139469140a3975a30346818c3d19f204542708682805b08fc32c802d19b633dc8c1824b01462082016c6850bb6013c2e684fd040a00b429386d507f22c4c2728d17177630746298459001a211a1fcc5db0b9a13f4102852707f22ff42838c6c87f31a142ed804f0b9a13f40b882050bbe) (ReplayFast.packedGroup 6 0x12dc04a80fd113a2f7a091c03502e600d40e281c10246465443d4123804e03c466d8081020a00641e683d717be048c398911704c600d4401802701e206fc67e824504562a0419885530d09048e0408027020a03c400c802919ee21f439e843f067100b600c9141005903c607884d10006455a078c0f100e6048a078c4d101e1048e0148035038a07042ef85d5081e46e4096411d89a246aa078d157006a070426881bf000a057c20783ff085e0f92016c42d17c5009e01a812f004e00b408e885a805b01cc01a80271006071404081c3106204cc078802d024504ce01a8803038207148ca801907a60f341eb83c506c629c2091c035100605ec0ca80c5038a070c01a80191132154c1b1803510061a1419881c3038a0064671867b1122091468d402d822a04ca013c027005a04cc2a88034823b00641b140f1803203c2016c081004e00d400c81c5037e07040e182f50aa205e400182ed129200b441880f186c62eca016c3351759009e00c81c5038200b40138cf70e7a2004215843f00e600a404a8bdf088233f2013c02700e705cc01a402783860714418803501e203ac04085db0b9a0f4c0df83cd0bbe0f5c1e2802900e630e45ce811d004e060c5e2884d117a234444c81030482238c59182f0823b03c40398c4117f200a401a83d7078a048c5e2811d02b604e41498131060a1fea09cc019228220b208ec02902462f146208035094e0cc408e8c4a824717342ea819e80e700a40e181c5106200d407880eb010217342ea81231822209c039813917c6067e2ee83908273070c0e28831176202044138019018a225c39684f1033e1d3c4cc803c80e700d42ed85cd038a06fc0e085df0386060c48e889912d601cc5f141238102070c0e28831006a03c407580190bb617340df85df0e7a200409c81830ef212dc3c48b95024610aa09cc08100321cf440080290272045407880290032071439e8801038210ac216843f08a602540d481c50382070c48d889712d21a0c0398bc0835313c40cf83e08273070c0e28831038210ac21f8095172a048e2208bb4805b00d407880eb10ea0cc400c802d19ee22040b98cda805b03c400f9157006a01840e281bf003e02e4075802d09e2067c1fb83e681e300d42ed85cd01e213dc09180610f35048e09c85cd0baa15540918195038a070c44c81bf12721a04040819b0332026c04c89d312fe189c31789e313ce46ec2b88888832b00641b18c12827317342ea8555038607142ed80f109ee20c40df803501d207040af80030102209c3038162826700641b18c4681e317342ea85550386277404081bf1576040c59b81c114aa07144808027006a176c2e685df01e1048e01380350102176c2e681c5037e07042ef81c309f224044ee8abb14aa040c59b80f1858a0ae40b98183165200a40788aff00e62f1201ac0190102176c2e685d5045e1b5427e91830246156c10280351a061a9c34b8cf8806b02042e685d52306048c2ad822f0bb61b5427e820500320fe401a8ca7192a32642988362806b17342ea91830246156c11785db0daa13f4013820501020fe4198801909ea04e409186d50b9a17548c1855b045e176c27e83c5004e0814198801909ea02041fc882107a607140df81c1038622940ca8309006a06a4516403582461b542e685d52306156c11785db09fa0f1401382050662006427a88a51042018c4298017038a06fc0ca881507a60c2404083f9038604cc4128a93126e22ec01a82f7177504e61e291830b9a1754091855b004e208411785db0daa13f404083d3038a06fc0e081c313ba2aec52a8103166e0c2415c8195165203c45fc4123a30608bc00c81c503820f341e29195024634ec6518bf10e6219dc629813906b233bc013833b0ce504e611781c1038a46540918bf119460bbc629816b0daa04e400c87310cee176c2e684fd07a606fc1e28195061208140988527066204f2177c22f02461b5468191830b9a00642ea85591a461d643fb82ee8247048c36a81c1038a46543af8bdf0032020439886772306341c2e683c5045e1c541e685d5038620e461e86ff19fa17a465887ef175a0454490891f0d7a1aec8a6475f8102048c0e081c5232a460c2e68019079a17541e284e50ece101c3af8359004e149c2ac89b90fa61ffc1e985db045e173436a84fd0baa460c1e283cd06b2009c2ac89b90d6e149c00c8081037e07040e18c571a6e05ac89f85eb035228b43f0872506111d7e0408123003213943b384070ee2114c0e081c5232a460c2e682ef0a4e1d7c4dc87d323061ffc69b85e71a611ffe8c185d5079a1bfc3ff85cd078a08bc8c187150bb61b5427e8019038205ac89f8a590d7a295a091c22f0daa324442a91830032048c3ac8c990e7a01ac304833e824708bc36a8c9110aa00643b384071372048c650483f8662130c67e482988b210a209cc01917e23074629816b0271209600c808107f21d9a3fdc985033e031a36ac6d50bca177c2ea840f07ca180422891830c061fea36ac5db0baa193432c86d48eb30f341e283590d0918b630183da845f2e7c117460788a600644234557867a241c206422f879a0f1411780270e560d62117c5cd0baa16ec2ad40b78a6210aa01bc42b19ed006601b882900320cd201bc1c1038a18b48ca85cd07a617541e2883f016e0c240b98037004e155c2ad86070f55)) (q (ReplayFast.packedGroup 6 0x282116c4b1075e12d20f7c64b099206a20e2c3e5089a02820e1d00b0bd23f5a0e0c4590e8506a60d484b0837f0fa41f3843f16c1006600c871a836b006438f41a980320c2a0cfc01904f5049600c8124833700643854199803209420cac0190af1060e00c849082fb006437d417b803216620b9c01907a9056e00c8460827300645bc413380320a5a096c01904b1048e00c82a48233006413c4117803210ca085c0190b19041600c866e820700644d140f180320932071c0190e4d034600c88768167006446d40ad8032230a051c019049100ae00c802a814300641c1409b80320c5204cc01905b9025600c822c81030064059407b803202b203ac01900ee058c8d5800300e901de205844707c901d6248843c809f25ec8d184a4806f283c5b8897a806b0dfc1af832114c100ce0328032805b0224157402981c6142411c4027a12a179c84c4019806a07040e28019232a016c04681730051006601a801900d2175401685df08a100662ea802d0bbe114401a81bf038200641988a66803300d40b980351006006404080270e721eec01b81bf038203a40af85270fe6346c2618ce2806f00d403a8be300d2013c013c0270a4e00da027c04f17ca020426f803500ea2f8c03480190df200da03ac04f17ca00b421f80350032108c03a806117821cf40bd880110522f7a03ac423009e2f9403a817b17bd01d6040804f17ca00b421f8035003206fc0e084df0e7a27444008bc10856149c078815e809f00b421f8035003206fc0e0880301d62f8c027815f00e7149c8a1404f806a200c5f1802d087e0064001806117821cf4400842b0852149c22984590ef22f7c1ef8400805b01cc04a810b005a2f0402781230c7a2e62027cc0d003202042ed85cd182613dc26f873d1002013c09c85270329013e0e08029182204cc0ad842b00ee01d450c402d8216025400c8081009e2f7c050802d17ca137c03d89d117c500b65ef8bdb171200d400c80810b9a07140df81c10bbe070c401847717c62f1422c802d0e721cf429387bb1002058421483310f4608ac04c88951152026c08c836909021fd2050c10b009e2f7c5ed8b89012a00d40978019010217340e281bf036a07042ef81c30146200c014847717c62f1422c8ab114fa00b445c89fd0e620a741b485650d8605f40508933088609c408b83bc8147042c0278bdf012a02042ed85cd037e177c5f284f709be01ec23b8be308b22aca03dc10b17be020426f80190df204e2027c10b012a00d42ed85cd079a0f5c0278803027213dc293826300f5026e00c8081020a1cf43f883ee80f7009c00c808110fa056c04d86d30259013e04085db0b9a07140da81c10bbe0f5c1e2802908ee21f402780a30336066404d82930352040c0ad84fd0d0201ec465889f118e11e42b986950d32234c068871d0a2221048de407b8d02056c43e80810352040c0e281b5038201ec45388df06d207bc34a8699118223d447c831705361c7416d407b838a070403d83051145056e040887d035204140e281c10de5042e01a8019037e07041f580270a4e0584198813902b6042c0bd81830f46149c09c81bf038200d40cf816083070fac0138527027200a443e801901021cf440087390f7606fc0e0803502c209a404c809f014606a40828183033f337c298835519e5060e0df81c1006a0fac013852702c20cc40e181c5106202041158827038a0704214807b030622aa0bdc1bf038200d41f580270a4e05845f1853106aa2fd2085c15b07d6009c29381bf038200d40b08331038607144188019010205ec5f28bdb172a03ac5e2815f022a2694001872d0f4646243a7826904de2f5c58581fb05da08043ae810a82f7056c1f580270a4e06fc0e0803502c20cc40e181c5106200640bd822f033e2eaa117c3eb004e149c09c802902b606fc0e0803502c20cc400c8081018a06a408a8c39033f067c3d141a9838a070c3eb8893111d067e1f580270a4e04e40ad802904d2028c102818387ee0f920bdc3eb004e149c0df81c1006a058419881c3038a20c400c808119c62ecc0628ad10f4609a41378ccf004207ec100803b022a311a0adc3eb004e149c09c81c3038a20c404a8bc1173204cc0918c12827300d40348036826706fc0e080350a4e0584608853106aa3082091c035010207140e1880300522fe408a88ac812b00d403081bf0382025441740f1806a01840e281bf000a02e422980190f3a020204ac88b0a4e009c04a80f1002e0cc400c81c5037e048c22980bd04d204cc5f1888117b504ce0138095066200a40e281c310fa22b404080190e721ea401a80610fb6209c08181ed1102331a091c029038a070c016887d024622b2096c7d700ee218a091c019004e1b4c040404f8382219c027807700ea285a078c0351116149c013806107d607140df80b904960f6c4458527004e19b404ac3eb006a01842ed81c5037e07042ea815d094e001407580b907d2133c12584ae806f00d40df81c1105d009e01380f1006a00640e281bf03821cc488b80e902e6336c01b919500d22f7c41f815c806f009c0788cf7010204b426d84d500321cf44008123171e00d409781c50382070c01b8029085a10fc04a847917be223c1508075112104b600c802701e21a843b6873d1002048c2688035025e07140e081c319f2216c67b8c3d085610fc0b981710052) (q (ReplayFast.packedGroup 6 0x145e29f808089b702fc16a44818c8a17da239c3a3035d10ce16981050f9504a632c812882a7007c0a9437381d60dca200c34b0ead06562d18194877b191c2dc43b38caa0ef2125c0e904950dee2398400832f180c0cb41b1810e06c217ac6b10c8e19e41bd829e85931a7c2d5869c831f001420140b9800a001c06080b9031e10cc5764039a23200e41f942758d461a741d984db0b5a145c040402f903200bc39e42658bd2381a080c5e90201063e002800709022bda0bfc5e91d1d043e0028007051e030201cd10d23ba043c01c81ea8063179c827402f80160034408911909be44348ee8005000e157c0c7826502fe0fcc1fa8407006200bc22981e9021a09a40c5818d01820f9421f80071bda460c17a8e95165e3a2a0bfc81304ea05fc8c18f3682ff137c29c91170cee05fa13acdfd0b223caa132c18f0abe137c408812f001e003488691dd223200140038f1907e60fd4018802f08a607a4086826903160304132418f8abe002c007800d1026078c0029183059205ec26f8539222e19dc78d8f2902ff061c19d814b0a6a0f6c3d08295027a1b1c0c782750aba05fa2afc00f001a157c2d9881109be0034305800d221a477488c8005000e0fcc1fa8031005e114c0f4810d04d2062c04f80c10c25167e14a91ec8b331104450458d8b5216ac31c45858bd235c2210c42101010f2e1e5830c8af3105c2fa42a5854a15e483e84df211915e627084e520ed15de2f48f988ae7026c4d442af9de60abc778402b873600aa259c4b30a920202265c361060a132a2b8c6590d4513f6386874c875f168427e85cf0ab508ee0338351030a0ebc11d4307860e0bfc03d456585c60b9c03d45598b4e06ba21ac6050a9a10d22a9c5350cc22072149c14b06760a4a2a8c63d1306107c15187b7043e0224227ca6300ad0f66227808111f60f62200c01f0801148600b805901b612aa24dc49b07c903ee00680fa83f700840fd451d8a9606ea284c40f0bea14740634403881e100a27ac6ad053e0fa41bd84f48a03001c0f743939dee0e4c7804389872a0a541c4439389ba3bea0d1c393034513e61d1807a89eb161437f44f181d20062276c515092a13bc35685850101136e2e485d709ed135604c83e4856b111c040416d8d6205b42fd8221856a0882265c0bf026112d62648706817f1ecc0ff80bf062912ce25a84b3095f13b4253c4c70101124e2f38dc08923023c5c88090891f17a46df404f89c2013a240c48f093602e2230c3e702da125c09c445f802a35a221cc45f0871100e20180a10801110e0758549062d10ce24c83e4837b017c17a41b98afe02020dbc1b9036e14cc0de880a885f12dc063442d89ba129220ac5270a0d10466d185e71b49101600e817a87f337242f38dca87ef03b400c43dd80f604b4193c21903b90b6e85985e721690afe170802a8343460489888368307101436d818281ab03545a481a08473148435b415b8822260c24284150a2615fc2d480d30101044e20784f10ca2100c1ff8005018e056c25a4101847242ec080906f000a0f72080c0ed21663e9c002810109a2137c8ab90a0820303b48598101217a08e47d384b7094a204488c811305da194c15f84cf0afe0f94203840f064d0afe28e86d0822703b485984b7094a20448ee8fa7021e044c408910d1f4e00140f582011e7e045416d8dbe820303b4859823921763e9c25b82f709c2013c25282691022203c8ee910d0f821dac50781eb0d161a340c582010e0617ac331903703be077415f82bb05c203a479f83ad1ff204b40808e5687bb05ec2f59036847308e426490b2847308e40748ff8847308e47d3812f1e7e13342658007096e137c252914707ee42fc1dc90ab09ae0f744d2801108b236fc72b8ecb02360f7c2f043f789be14d41fb90ab1e7e0d8c00882f51cad0fde26f812f1e7e135c1ee8b2f001a004422c843f1b7e395c2f08eca87df12dc3384071802201c21bed1190d950c9e1db90a0847308e48504035883e00d44c141298252147c1be8326863b0b4c18e82d487c307840ee82d704021bd44b086ea87b7063426f87a086e7153c2258447089201a4262808106e616b42d887e686e7059c0af83730fbd0c7618e81370e76238401540558bfa01521ebcfc10bce3efa1eac7cd033e2022062c0c5088214021e9c40700810f361ab8180878b037c04743bd8a9a12ca1d7c0e905a62dcc01543378cae019c0bc8199066d0e4615a831f00f5068e2cf809f03450e268dd873304e90e0e2f4900086ff17a480b43699e26179c788432d8b4a155200cc0190e950ade196807a85570adc155435f88360f9a0d0c389034100b624c802c86731a444b74335866a0c8485082471ca10cd68218e37048a40c2190c2430482398a18bc65109de12d218ac36f073601ea185c4c50101060e8a9818303750bd6300844b01450bce17b84e5021d066e264819a85e3124c3d842ef8c0608ea16ec48f01010b6e20f8054855f080c6b042a59f263e7426e8f96854300547a1429d8bd23f1a14dc203001e210a14bc24100262992149c7bb0f0e04f213dc5eb0d5d09e62f38e6a84e317ac73c42598b0a19e20adc5a30aee13140ad8081012a0bca128c01102d61c5a126c5a70b5a0812125c35105a909268a98b65096e1b8211cc00502c6455c06380d30b5204e2117c41707c902862d483e5091a) (ReplayFast.packedGroup 6 0x13b48c186270cbf1324209464b8bd63f7a313c4851fb113b60c184998042100a212c4e10ee9102601a8d8684fb002c7124225803a09f44c6422186f610942f8886a833306644304183830610220e1c1c30449060e0c1837f09d9060e00f822109322e7c8cf86b10b0e060c2fdc3830bea17a480d84f51e2117d62f48f7689eb005429887f28307194c24f801f1fc21e047ea8f6f0b6a137c20381f50eea0bb40c14499844213d424c84848b0f056c207816c893313d45cf849906fd15ee2f48f1089eb2e7c7ec84ed0933132427a410b81da0d74085813086230c440a74221844210262048fd08443088424c8fde89e713743ba422189e608841bf451b887e18f2110c01f230613cc28d85e90442406c2988d910a2f260c28b863c8acb13744ce42218a36007c8c184f30aca080c11081eb0f52452c80d877509ba4002110c51b09e6080c00f91830aca3c4421a802505da406c2c38221080e400426e8a0b22ba1dd2110cae505c6088433a83e68acb17a40ad8d9104063c4421a8f768a3713cc1bf85010909142e2f4901a89e7460c279850b09d914665a191450a1226d2285c64d0d8a3f8400f8fd30a363f5428585188a3714c426e8f05165e0d8c21f800d0c7a361a28cc15b081e361c1bd8f051d46003432f450b85ee3dba279cfd90a0213b67ee85e71fb512ce2f5901c893317a480c437f8bd60dfa242c5e9202110c62f5901288271de41d78170881317a47f543c7a022179c80941c38a4e070a1a9cea51b1a4484714419986a6066416941c389a2081200fc4ed0386007c1c2c20d148908463588647060a1024164843103e907ee3588647004226140fd8413078e13cc108838502720bd20fdc02102c607ec3138b42870b0c1c03d838516151086329830509090c7e2b2878a803f1084805831f003e070c246c64705d216ba210cb9f003d0c7e2f3900c82db191c35883fb02da17ec18f81f482170dbc2f2848d0d62108200fc499003e042c24f87b70c7a260c2a882e90afe14642eb845089333f5c00f810b201e260c0ad84b71ffa10b440c873d002a3c3200fd00f0386363c24c900d003e3ff4786850b0215007e7f3810b018e100c25b801f1eea013c75384e104de3fd44c38591001638aa24ccd8f1fce042c00c8a451e1a15ec100843589c20bdc32e918b0b2d08862fd82210be9108635a82ea83070ffc40840578f6e260c531821f0c7a107c2a883190616126402b410b89da12cc7eb810b201205c426484208217060c08583050a35060e0e1864b021608343c781df0f2610d42fb82b10216146c18081828c97070c0859009033605ea28dc10b20120d74098851b0a3f0824015c7d100561e3a28dd00902163f5c21080ed0cb2066c08185e48a03066c280815682173f9c08584eda01a179c80543ffa23244341f98b2103d5042e804810b201e13241f484ed07cd042e804864b07fe3ff4264898302163c346c7899b0fda3dd48c482f3822a0bca259c3f72011123634e86cf0c061d321ffd00909fe1964089840f018e0f9426484c50966125c069897107fd10862f5900c820b0d740828126883b107421040518a3e146c02841258caa114426484c50c0a04941ba41b9891a06e2338c2031aed19be2d286a2813f0bdc04f411f823e0592336ca7502cd198e32182888cc317a46e445c7818e145e21f84b70856457c0a744d5848216fa24dc0eb16ea2db2248c05f098e171c26a85170936124226ac4c709a9171e2a784d5840a13540dd44cf8b8a171c26744b3898e12bc2b984b3045a0ffa185c57f061518c610281710a920c2a2a2c0bd073a06ba28bc4c50a2d0dde1bb82628a2705ac14941f9850a07e2253c513094d0d0e1a18e71048241521a1c2450a8a38ea18ec2ad109503c604c89b281c7196418e832506860d2407180f08833005c20c80e100a118be29680808c1711341f2452d898e24f2205c5d10bae133c20583e6886b0ca44b742dd856a131c21a82dd07c90ad622482b4827f0cec0c3852d027d10e603284388bbb0cec2ee4607a2ea1cfc2af45fd8bd23fe22efc4a90eb619722eec5350f19176e0088013001635922eac535067623943c688130e06445c33e86388b9f0cec377446783ba1e4c23345cd8bd239c21b7c2d506de0b422a2c2470486395228bc5450a2d172e6fb80131de101d6207807507cd119e0a18263056218d203ac60108ce01d22dcc40f06f516c61f3851907c90ade15682b68b5b1fac40987968afb1374112455fa2fe1ddc40645158ef203ac093879102c9142e00684f789ba12f44c344db88b21fa2269c4dd067d105637884b509a2105205fc01d017d121626d82d088d3012c37640898112276a232c06101810c9618f832506b9084e2f182130d6a1a7c16485fb0863145427b43f58786157a016c06b0066222c2368181051618c4404802d0179023e1378842811b0234047823f0e69051605e850b028a023a04fc5d90e7a1fc41fa809f0f9d0cb6220816b0022134a0c1c2fb00f504ce0bb815d02ce15f4196412b800a001c2259153136604cc09584851326102c23484650b960202099c005026610c40c1446b800e454c4d98b6506830d0428d846b010116a63048b8086570cac8df45a390e21b1a2d0c44b1115157e15984aa86570cac53f455d80221a82087c453021d14fe2208011067914e64d2876d0de9)))) (q (q (ReplayFast.packedGroup 6 0x6fe25b81be8c0f00bc47241c38c0e1c743f881c28f4b1de43d282049173007426540cf8676033c36448b783162b72253c417094d22d600685568827137c298841282a300740a848b3a2421af2458c43f045d0ca619482ea915b181c38b48ab801a1e4240fc81f209d18ce319848a91530fbc0c148a780223c8a452c0111e3d228e4518da89067110400889468ed31da441989469147003479448a1968e130a44fc5e72051225e44b905e913b225481b4899937a3e2244bc5e720c522562f39038912726cc8a98891880e22ca447c4df10f9223688b85ac9113137443e43c1878204c22b9c4c50ae5220600884f690fb00444ce487b9e4e419c7ef8e4110ce14d48bd48778a6a12ca43ac0111c7d219e833833b1fbd20b617e882c90c7179c7c44491889612448a9486192ea40a242dc531096e27121f1c0c7096e26bc21f873d130e2004268842908a646aa0b1d15702c61344229840f0e7a261c40083e3085121364268da090ab17ac84548538bd24222426c00d1e41212e12182ff223a3b7a04ec73d0e72000440087bb0ea20272422c5e9210521062f49024907f351c2f38d489073375c7dd89491eb120de0b580fa906314dc19d917a888b14dc19d8444905f14dc19d914c905b0b8c168482b9eb625247de48298486052a413c5e91bc9209611f83e0842b08546d447558eaa0cb208ec4530239208687885e721d9203e0088f188ea704943a9480d8676414a365c80f1019182e305808087830b441b782eb07820d6233acdfd0016359a2edc6cb0bb619d240ac8151aa200546a64815801e0034742480f801a004469f480d9ac2002c6fb4809a17e179c8614803801600347064493892636fa3ffc7fb1a9600446ba47fb8016003470547f79af2003477847f59b32003478c47ef9c86002c6d447ed9e4a179c79147eb8bce3a7a3f4ce910bce3a3a3f3cdf30bce37d23d3cf650bce3da228ccfa70bce3ea2257cf3f0a7236fa243c48712aa023a237c1df0f4e0782089c9b702261464063846f0c8612ba237c5190c8611ba2d7cde312923d920c8c35100ce06443a38a74840f0bec1808207024601ec17282d28b0f180c11d423185ae14e20f8c23106110276415844103e202744ec42dd898a0b720a2c05902890d0e32385ae85ff088c1a1421385fe084a1fac2a907e910ce329843283eb178c0fa41fb83f6161a257c4c5095d04a607681288937153c24d40e381da038a224c44907d10f6622683d888df46ac4d7846f0616031a11dc24b04760e840c247e18bd242523edc5e91e651f5e19d888c8c830634320442f8cae10ba2a1c543101502d600280b48077045401d47d3801e155a3e7c4e10b2e468c4054419883202023e2ce17224235f208dc5e91f4d02d605a811a8f6717ac77f403789c2202c442881108a6477488680368f3703a40c1479780c2447a3c8c4df1339099e32282668f17137c3ea4789850201ea3c1c40f11611dae00980151c091d9e26f89d08ec317a46f1445f801e117a3afc5e91df91ba60c586e88ebb17a42f590ba8eb717a47a54759880e05b23abcedb0bce3b62320c4e505ee19023a5d1a30b2d1cee2f48dda8e6b17ac7e047338bd643f2393c6b1077a1d8434e471f801e10f20e7c1d3039e16fa38ecb1d0abd0fbe31e83ef13051c6e39e87178fe2200441b47158a66143a385c5e921551bee2f486fa8e0f17a47df46fb8bd643da37cc5e90bd63b9a379c5e90bd643aa0ccc65703311b5e2f48ed8887b17a46e9442f8dae0b4a0cec42f0819049632a854d0c0a001c0ce81250879106e20d89b28ddf415c256c5e720a90496092844907ce026425640d38c0a034a04ac09513651bb62f48fae8dd717a485046e1933e3ada36dcda7001a3c9a36ace4100223c9a369c00308051b4603a8eb08d9f01d481846cb8bb635040068dfa8d8738d40058d9a8d7b38d40088f1a8d7738dc0088f1c8abf1ea43dd855e87970f3c1e580e487770eec89046b78bd243e2351c5e91e7d19e68c0914b0cf11a662f491028d0b17a485941258caa111c2bf854d0d0a001c09246958bd242f2348c5e91eb91a162a684b50ea60dd42534683802600546ff45ab8a0242ca1bac5ab06e919f600985e91be519ee40c87f10cf3282c4b0842c893b12740294675801e17a46a3446b8f0604f221cc44b087211aa32fc5eb0bd2435a313c0130bf717a47314341890e072c04740d381a601264d9844b16ca025402440d380be26cc8a98b6501a60d022fac5e91da1142e2f48ede89db1f144bd44858bd2433a204c063051620221c1c3e513da0f9a0fec30503fa17cc2d843238d6e0c8c19482d08383018c00e8156830713b431385fb0812060c2428035060a007c2fa87950706137c2858d970382353a285c01f001e1fcc298850a890b17ec204818302161212313cb9f081117ee2048183003e3dbc1828b9f1fc2042c7ec84f51faa137c3a1879508b23a8a27ac021031e1082085c3050ca6042a259c4dd06c50f8e21f83e28863007488e4409a3061024276801f08623f7c802901f1e2a13d47bd4431803e17ec24f801f1faa3f843c0892b1ede104e59788330b691026276918308123f7c80a865f0965102627691830306189c2048431082612dc01a85eb2006364c7bc8f130ce713943c4440989da460c0c18fd91faa104c7b784b709ca3c143c484088c4f) (ReplayFast.packedGroup 6 0x22fc721412188b20482197d067065e3e320dfcb9f112d048626e81bf02410e3626f88e486eb137c26e8fba85bb131c2a6875306ea0b72183c30707070e3403d43818a4e1fca17cc45910910aee2f582ba858b0f2c1c083ce857717a46f042838bd23d8a13dc1ef0df1095e22c8804842b005400785848377180402440f18896153c24d852d01e206ea105c015001e35aa04ac00716ca112c04a843a83ab14dc28941b78482090c70e41a38bd617a4882418b80260054701415583ce18ba0a8c155100d037606e83b0807f460c01f4123802a003c6b7410f89be3f1a081c5eb0d3103863759030810f13742a1868c807f021c01f839101d20a0c003801d0cca082c4d382c506020fd411a84ab00f6095c13d846901c20e0a043c03f031e021c01f8391051e1e5417682c506020c140a8803f09f603a40438183000e0074081833b021e048c2f490f91f7e17648674123802600540078e050a4235ba087c0cd208214ac3c0905909ca2d42081c08711c6416a079c5370b6e10fc17c4087810e063c01f4087810e0e4401f80e9003a043c353818302060a3c3ca8301060a03cc0db86ed0fa61bac09184e11b9a3d3c29085131cc903ce0799048820700fc0748391021e060c353903f219a42747a38513051e1e541768301060a040a087c1a30316043c01f80e90722060c2098557002a003c01a8d60821f14c41c8803f01d203340c1879505da0b1418284fb021e3e047c6833b12562d420c5c1a3007e03a41c8801f0a6a0754003801d042a3cec77c833b09be1fcc3d0868900261c7c0c5845311b2380a10ac391034600fc074801f0a6a075400a87f3034600fc0748391003e14d411281d5807e03a41c8801f20660a3c3ca82ed060223a20d1c215007e0e441fe80e9019a1e540c182bb060a14cc0d184fb09ba2ca40ea8556842b3ca47c7879510d6137c176894904290ff68298f5b1f7a00543c8411189c610aa087c4df0e8604440c5810e872b01142154393802a1fca1c8c155007d0be6003833b02960be409e435b8026005470641018202454a195c81d04e6052a18dc5e91f910bc626e84df1c410a562f490be82ab00741478795006611b430087c302aa1d04239427b80c60a0c00e84ab05e21ec4469873684ef1dec3a1422189ba3f2a01fc3fd044200fa0d5c1150355083e2f590f2817717a47b3403f803a1084403803f0176410486a909f1e92239c0c186a70a2610c473040bb900e00fc05d90a720623ce484e90a5002a14c434b8fa0817700fc403801d036e0a3c05d81830d4e083c7a78f511e8e3bdc2708122841f1e54180818305da0a3c00e80f30a26040c13d812309c209da091c33b0eea21e444287a110260114229818b018201644704103a1963eb472f8adb0a42371a079c5e921b502ee3ca801d051e269c403803f036e083c3ad879506020184435801d051e269c00a81030a6217ac14a90dd02460acc07980ba852b1e541808061003a0a3c4d3829509c21d0c22985e908ca02ec0bb82ab0246435a14ac7950602007414789a71f62263c091420f86020bb47a890e11f662b6c2f58dcf21be083c091427b8862385a13bc4311cc9040e00e85eb020643220dbd0471e3a0a3c3ca82ed1f062b6c3a48d9c807f0074210803e8187104c778403f807e030c0a8c6852069030e4038151007e060c0db828f0e921e540618691003a025c00a87390f76212c0a540c385da030c7e141b7900e05447ec878120b60cec790801d001201648bd8e3a807f00d44038151007e060c0db80cd052a14cc3ca82ed04ee370c7a185df1f5509de3ca82ed051e14cc00e809703c6137440588110f821a3434584fb06562c644ee83950a220c6c13b87c7240609ea14ad0af2162007c38f8876836f00fc40381511fa640cc7c084d71166234201fc80702a2033443d828f03061d2401f41a39eda3f3c00a84d6807f1e54435830105da0a3c00e832b105614cc27d820105da06dc14a81a309be0e4c00a8513007e016471041a3867614cc442887910162c642ee87a11026068c02285ae852b37ac7b685df1f9d06de29982ed09ba206c0db880b1632277422984571022204c3e091170d1a1a2c2f587030e320e54288831b0c6e1abc1c8885910ca0d6c8f089250e120a540a5482b905620e426f8fba90571c7c41585350fe60892415c4dd1056376243dc151100e1e04147887a91d3414c78f8f850676177c6cf917b0a4238e243dc749003a44742ed84b310f51766272877d12f21762061d1011ec227546ef403f908e036422983ed09ba02ec6c280c3007d08962f48fb68207089408148e7803a28c22efc4df0bbd238619088e091c717a487d45138482144a470cf4b2142398c80090db02d60c7a46fc33b11410c7e29a829282072e04081830105f6048e091831e91bb17ac2f48fc48223137c08847798e8a1de2374c4e10bb21ba434b411d8a62211c08e836291b7011440948d587de3c7445a8d9c897f03a425f48d38b9206ba37fc99520851ab61f7903e85eb24f435682f50dfd234678d800d1b35233e78e800d1b391f9626484b505ea1f9435648cd8a6e143a465c1ef006123265398d9e918f194407581a9098a07148d78549118b18bc117c44d045d071627784a70389230620388c09187260c05c48c1816a0f9a45fc0111e5122f62cc8f88914b229471c48bb90ba)) (q (ReplayFast.packedGroup 6 0x6fc0a682138a62171c4d741bf903e01d40a6c6ff0093047c01a8049029a214481381bf0c9a416c22c81a1038640d4301823b0e563f6482c86411f0d070e3dd86230912157a0dfc4692095053601a814d0092084c0e185ff07f606fa109c14d009200d40e1902f09b640b422c90291e3220cc42e8e33042312dc17a41c3806a053402481c3205a409426e8601006a0924719880f0ac9070e3609024829b01240e18851029907fe26883bc829b053409084591176419a0a6c7dd0c8e11641fd83cb034240f43d4826f22b61c9c100861d0299070e0e188510091070e02481c303fe084482890330cf21ea436c8f84842311a402441ff910e01220e1c7dd0d824134819826f1e3e2b3c71c82f5096e070c20384a31f09070e573820122b63e1438087a88093047c02486ee837f048481640498092070c09081be838701241dc881e8093070c024803503fa16ec3298211044e179c826902903fe40da108d02b2072419482781ff84de1164298841316f614f438e41fd823e1bba0e1c603233e012608f81c30c020124377889703fe07f20e1c11f038507fe2f387ed110238f20fecf25111238fa0e1c81f112e070c25684db044d070e82b84db20c9047e280811e837724bc2af411f823e044c37f419b8c021eaa08fc1f90c5a047a0c9c4c905e9047e01a811f206640dc07684151129047e08f80e3209a03b4465411fa04a03b420a88608217063489240e388b203b432c81c2806b038c0c980350a021b8201ac03501c7047c050c4f5014100d608981930376066c08580e3206203b40718f8103f240cc22c84150069066e32c81ff053240dc0fe84cb033622520fed033022640c422c8f810a0200d20ddc0ed032607f47c481bb1f0a11a44de41bb893e06ec20a89bc83fb088c10882130cb203b4089819303fa410c14c9183022640fc7ea818d20920a8419d8537234a4112109c30506c20e3c10a84ca83fb08440c981fd2306196414c80ed209a0a8401841fd8422064c4dd842301da0a840fe4211832608447c48501137908460c982110226410c28089948423064c1088305053a04c2108c6590532140440f81fd88b200d644b80350fda2b7c20841bb9f0e044c7c141b184fe01ea08fc193023e3ad40d88eb323063af424c8eb108263a5a0d8c11f032611a4370411f8326126408f905903623e1c0c9904b006a064c82084591b422b7c79041b1823e064c23486ee823f12640c9811f208e06c40dd905108b2460c83382771f1906ee0c980e9208e11a4034906316de3e346d386331e4d06c60c98499023e411c0d8905108b2460c19741b1823e064c7ef8499208e460c833806b2076219c1ed8f8c823f12640c99183023e06c410980350242367c5398790836300d40c99183209240fc2988213119e1a5a08fc193093206c423481bb113207fc8c180e900d22dbc234877b09f6047c2ed8564823f09848189043208a36748248e37066a1b8c4508b0506620db408f41b18932064c8c181b1042606c48c180350932064c0dd892b1ede3e3c6bc8e1100161b920d8d1830932064c3bd84fb03fa060c3c080cd031a12a455d8811102606c48e0911922b208445a8857d101a0fd20fed183006a12640c9806b037608440fe856484273e0c7c784db1f0908467ea9031042641220fec6c30fde084c13e8d86832707f428082110df1038e0ff80e32306064a108c1fd04220d841828131050a088c1c784cb042a0a761a582d8842b04c432c84fd053a1a72108c1fd0a0223740fe8501042a084400a84308423196414c85010bd617a4081821121d50a8608982c6850b07f4142872b05410b66265819b060a0e3c1b086590bca09fc1758307064a1ad431085f6850b0a140ff81fd0543196414c821501da1c2c20a875c850b07f416c82a1062a046c0c9c65901da044c142860306360ebc0b8822d163616940c9431b822608142c687a485430b6410a81fd0cb203b418a8183063613442728171040a08b42938b1b0b4a064c85782a10a1d0c6e316870b13a2141c00a85371e890c560fc81fc85b326ec0fe42c7896a0ebc378421583fa044c37681fd0bd20b1c00a8214858f07f42f481130cb203b401a8f4b1b9204544d2876d03de06a486b84b705b108560898f4a83f3196414c40e381c608540fc429d83360ca210ac285026e0b1c14c4213867610820ffc2850c0606120fec1fd006a08520fec1ff03fa0fac05041fd83fa142c0fe870703fe07f410986b70bd20844871421383fa11a437d421188b21df20fec1ff07d60a74050c653060a1794109827f042207f400287cb05aa0dbc18a807b07160e7c3b7869d0be617bc0508636853b07fc239829d23061b5c2f48ee90a621fcc74e429d83fe11cc24d829d10a212ac26d8767063512ae2f487911f6d126e8c181030de6136c0d144738b7611a42b2810288d3193414c44658f222372218c5e90bd63d8a14ec5e921da11643ce829c83ff07fc24c800f002a00d46b5442189c21a1a035c06b06d507fe24c81ff09090e0e2d381b283ff1264218838283fb194c2f2830503fe18ac34e86b303f90e0e24c91830bd2436c1c18faf0e7a2064863842521b10e0e300842086d70a1430186c506d608f41a482c704fe0e0a218c65f0422467a210cb810cbd0ff617686e887eb40f412b9032879f461426e84530ba90f2e22c88ba8723) (q (ReplayFast.packedGroup 6 0x34411641b9898a131c10b83e506320c2c0dc82c6842f105c2f881c50101055e2f38d9080db008c036815682cf0a04055c2ab017900e6076865903c600e402d81a90a5a041426282e505c202ac10b839d0696059c2a4841d0c1502ae16f810505c20b941ee822f0156055206ec05b06a21d1c3de824b0f5a08d41d0807a807303b408282e505c2037401c825500ba2d7404191a700860acc03d839906920a1c3d640398aa203b408282d70cb206a425b803907ee146425785e71b8214e47a04039892200e21cac0ed0cb20c0c256412d8e722b643d48a4e81bb2e5c3bc409b80b204b406e807a807300e408282e105ca196407681a9098a0fdc1ee822f069a150404d868e8073015c01c42df8226008c0a041c5852211d43898636807312d408282e105ca0b5c32c80ed0352131425b83f70226078c1ee81c506460b7c11781550072050405580228073179c1ca83ff001a3d5c7b58f691dfe3c4c17b84e50a6e0cec01c84e287ff179c6c18dd51bd2379c6c982f709ca14dc19d83ff09c71ed443484cb8296185436343958bce0e547b48eff1ae60bdc27280390e590e562f383950e7214e43dd873d1baa37a46c9814b1002185c2db43959f72360c7e68f79128a14dc19d873110020e52055c39d01da0d2c2a480aa85bf12d416f84cb09c6003474780e31ea9138e6ad80e31ba5132e32c80ed0352041417282e107ba071425a806f038e13d477e8f671eca3d546b882f709ca00e43da87f910d2132c2718f1089eb0b7c32c80ed0352041417282e107ba0fdc26281c5064612d416b84b700de071c00684c91b02374c6f182f709ca0ffc3da87f910d2132c6c884e3900a14dc19d814b030e16dc22a859f0d8d132e1ce865901da06a426284ca85bf196407681a9020a12d416b84b70226078c16f802309c6050427a8f111d1e3d9c3eb8f5489eb14e42438d5a89c73a740718fb685bf03b41fb86590352131408282e505c20f740e28323096a0b7c77e84e31ec90b7e07683f70cb206a4262810505ca0b841ee81c5064612d416b84b705be138c29c8de289c70bdc27283ff0e590b7e32c80ed035212dc08282d700b2132417282e107ba0e742628fb70e7a200416f84cb869602ac2938549085622c431742df8e8a3ddc2db833b087e0b7c56c44c99f9214e46f2421780f604b410b44b580ae0fdc0898499096a00341fc44b5822603b408282d70cb206a425b83f70d4212d43b68dc90dea3eba25ac1130bce372c29c8fb0838b071418187110ae112b61a582d489533cf40088e54889f39dc0088f608113087c15187b7083e18f44c18089089d11f67a380111cbd014e10f82a3083e1e4c23e80528767179c6a342dd801a002c7024125824a07bc32a812505ba0eca252c5e71eb9126624c8f4c8937179c7aa44998bce3d2a24bc5310a51122670484838bce381a064c0c909020dda1a3c2910f110b1e24b86368553019c0cf82c6846b093c0ee82a904690bbe0338253068e0bba239c0e7017911a619d85370e5d11263a58424887304b40ee442f8f5226fa192c3251da1108686885e7219d0b6616c90a0878b016422683c4882b375c7dd832f1cd9102e72c85e71cad09fe38b91750e7e09fc8ad43fba1ca179c87143f5a182179c85e43db833e18e21e5d0ad0bce42aa175c2eb218d0ef680185e720010e7e75685e71d550e3e6ed85e71bb90ce635a83390c6d0e2e7de8e6f065e37621b6c3cb1d950d3e33385a2865f002c3c84055843e107c00b8054864b179c769431ba13e3ffc3538292862b13743ea4307805a120c1b342eb8bce432216cc5e721450b1e1ea823d049e0d3c03d42a18016166214ec5e71f710a162f390de84ff25544ae427d83c2077c11f88ae847703a411d42498226102a113c2bb0821062e0c588a484231be437041a38346089a0fec1130f49040e0818896832303a40c8403b801a00ea0e1c6830d7906ee31386ba829b044c2c040958872025209fc6471059047e01f9026818b131c224403f807e00d2024c049018a3ad4280811e818b460c024811f018a11a475940c58092047c0628eb100923af474285311d6e06fc6a88815128a0d8c2cc881909ba37bc0a782111d7503160628851023f012437040c580923af41f586d104263aca024c0c5023e012481a88870ddd012608f80c50092460c82d4049823e03140248035204e04fc820864d1e42056c6d0800d0e72070a09fc1fd018b012401a80c5204604fc0ad87f4827f408c03a83e320490316024814d018a21444439049027e11a481f413f827e06fc467413f8c9a40c413787390f460cec7ea80e90abd03160628887029903160a6885100ea053408f80c520a640cc137813f03061e04311833b0f461eec3c3914b027a207407c8f1e827f01d4819826f00ea1934074904d1e3e2b3c71c805b167206ec6cf40c5823e01d40628781030609240ad88a311a209bc09f87f684931cf440c88011229031612480c502b6176a062c15b042640f47218da920c209bc062424981d2016c59c82490426228a124c14d0e721cf43d4881910022454298903d1f1e1b640fd9066829b012437f814d0772092440f4277897a3c9a124c14d023e17fc0ad840f135e031c32785b1087e12dc584845308521ff440091470e7a129436d84e10fed08ee1aa842e842b251440c8528837f14c428b414d844e) (ReplayFast.packedGroup 6 0x4366f485e71bc9041e209810708263bf42f38efe820f03540df807881ab00344a283111002216a03ccd810bce360a01dc04d007200ec00c82e903c208fc03c90e91ea613fc3f1800d0aa2374203cc03b05d2193402681e101ae00e403c8f611f8615446ef89e10d62440203cc03b148a0ba4326804d03c2035c12d82b7047e09f400c822f0bde17cc1f383e5027210fc0e2846908e100ee026803900760fea02bc2d7086500ee01c8041007600e402b8551071d015e1eb800d134a1cb43b6874f07c208fc1e387e304e900ee01c803b008312947af403b80720f5c13f812f00de015c006892f022a26943b4872d0f761db48c4845708aa1d3c1f0823f15b208a4135803b03ca25240d583ed01aa00f201dc115001a010401d83ed01aa043202bc0e900ae4484044405780720e3a026c03900ae00640da8a4509e208040268079020e42c479d8e53003e3e8c29a813b80221fca083c03900ae00640da84f1148a08040268079020e04ec0088f4508263bd209dc03900ae00640da84f1148a080402680790aae1e447b941079cba104c70a4079800e3cf472a90b9095242a47fb8fa502d61574421853704a219243c282691d92114c4bb813a809b015c17481e1047e13c45228201009a007c03c81eb1eb6041c77c41eb80ae0ba40f0823f009a13c400f8a45040201e40f58e6f1c32041e446814a80f300e473381eb1ea5013602b82e903c208fc2788039019a013408382df00f23c5c3c58f0280f3104c29880791ddd0b7e70684131bed041e02682e903c208fc522820109e207ac0838e0f1c46052c4ac87ba809b0ba40f0823f09e200e40268e051ec23c3c29b807988d21f8c03c8292809b0ba40f0823f148a0804278803903d639dc716853708d21f8c149843f01de03dc1f2804d132107ae00883870e7244343dd85c103d5015e02b8c4305be015c20580110f22146216fc03900ae0b6a168c4131aed015e02b801780a6005c0444291878e085c7b0844f0eaa43ea13cc5e721de374c7aa8535042904b6298821480af00e402b812d04f2007c148838b0a6a0cec8bd82ab89363d5a148cdd121d2237c871427984f20a44365873d1032155c7bc8eef092e3df2148c4df0faa104c1978d9684f30f1c10b8275a1fe179c87d4217867614dc222917b1eb905867b088371bbd04b606880a9020e383c3658556820f137c20987d51c6102a673985e71ce102666a28e0513c239d2036c1e1063a077a02bc1430072032407f80e900da015c04c816502c2018449a81b3059a0efc1e182d704c60774100821704ea04b408384b707ce101c054841521cd09d613f82750fd63a7213ac22b065e104c6af422b9dc635644f08e8c842f034413f87e6828711bc1bc872881330b041a281e1159a077a02bc06d01d200e406480ff03c606e4394805705aa05841d181f080af015c0dc803900da03a40f18331069607c416882d705c201ec04c812d0432077411f822b0f76445c4af85ad1ea504b63658ef91f763ed427b8fb8813300e404c84b707d20f9c24a84510ac204b411f832680af06e4394806d01d200e40f180d1115a1f9c030840103e20b4416b82e100ae01ec25b83e70472086424040d184f239a2036c039019203fc329806d03721ca406840ff8dfa1552036c65300da03a421982e1037200e4198834b00f603fc25b83e907ce101c24a84510ac208640ee823f04561ed488b911907e604b41fd84df0d961cc2096c4b707ce101c11587b522320fc41f985950a061eec1f4843f0e5e1154250895f094a130207fc0e908660b5c329806d007203fc0838d7f11423eda083c1071ea60cbc6b641078a7200443c88dd081ff03a421982d70ca601b401c809881a3194c07482d502ca0584181806103650326267831907d101b6074843305ae00e402b806d096e1bf439183e88133026436583d706222b641228fc8813302640648f5f042e0c447b540c9894a104c1978d76813314e4008873d0d422b6409688190eda091407f8ddb0992041c3ba406d807203a421982d700ae12dc1f483e7080e10fc04c80610fce157c41d918100da0edc70c4099896e0f9c20381b907d21f7c074843305c20fac01c81650802057c19882b900f609d410c870303ba08fc11587b50f761ee488c886f07e601b426f84a10d92388a036cd4505ba1ce202bc2df05220ecc0a185390f22381201cc659007201b40dc805706a2019c0c88b73073a08d403d405780da03b432c81a9098e015c2a7806906e608141f28099086d015e02b80ed0cb206a426283f701a20c8c08282e100da06e401c87d9098e078c06481dd043201ec1ce834b02c21524155808081a301b401c80d085bf382470f85391a910a462f38e1c842f00440058d7282870ecc006848281a319640dc810505c20e5403d80ed0352131c1fb82190c8a07742408289028618c4068833883730b945c3406d8c5a26ec03640e780f6039c14880bc80db196414c803903c6015c08282e105ca196407681a9098a0fdc0898217064603240ee821900f606e403642ab8c8615e20dcc6590532041417280ed03520aac14881b90261085e32c829900ae044c03686590532041417082e501da06a41558131060601ec10c82810c8a12041448693042e18da163c0711cf906e61e183a503710aae1ac874d07360f0c0dcc1b904c6077210bc1a9098e))))) (q (q (q (ReplayFast.packedGroup 6 0xd243018236803f00e4064800904a6093c026804101ee01ec1a4801f0c061cac0cf8181047a11dc00383db11ae0b3200fc00904a601340cf804d0012093c129807b007203dc06480ff0e5202641a480c90d8a1cac0c082bd035a0eb43818079003e021c17580d104f2208426e887d1ead021e2ab800d1006002c3fd8e0109b61fa200fc01f073e0ef438b8121128a1e9a03cc3f900f21e440a487ff1ada358c17b8086807700ec058c00900db1d1c059824f009a01ec1a4819f026d00ee004803900760134020806d007203dc21040ab8bc608cc167409986a203a4033816480db16f40b98b5d04aa017417285e307ba03741a483b10f5a0a1c33f40418bae105c2d8403b809a002401c86c50b221cac01d81df03c20864129807b071e0d2416e818107f60f5c38d822a80770024301859100720b5c17282c1055206041c782dd00760fec1eb83c7045623340b0403b8132386a004c1a7007606f400b8009188600ec03a80090b7601040a4873d05b219ec1fa4009807606f400482e90076078c0f081df055a098c03683bf0792174c36083088013005c01d8075001206ac0558d771e063d444018790815700ec05580b103be078456683bf001206ac2dd80b901cd02c60af80ab83c602ac21981df03c22b3418e83bf03e20b32055c03b0b760b841728009035600e40f180ab0162039c6bb8f6d1ea2200c2b240e78292121c76a85651dd902c6019888b08da1d8c22385a70b4a059c07340ab8b760b8417284bf022e01ec05880aa801306ac01d800902de077c0f08acd077e03a430085bb0172056413e817682df00240afc03b05860a6205cc0e9006611b42ac80b8801300240f081df055a078c0368263059a0efc1e4921282b305240da41178696045a004c03b0b7605640b782c10c020b8417281ab0072078c00480b106ee01ec0ee81170402057c4f2833b06d1057e7448e93079e3a0a004c2e50e5216ec17080650012057a0bbcded1d1e353446f8e82822f01a425f866d034a008a058c645043219aa004c0090c0219b40b28177022e008c058863882b300ec0d585bb02de078c0a482e50e520b0430082e100721cf440c815902be06d639886770e7a2064243839f064a14d419d83cf0a52453473d415f8c0200cc445846d0ec6111c23385a70432039a0acc06902ca220c0af41498022003441f40ab878607c401182d5006611b4140814902b202aa025d1531366160c0259194835701040d3c64d02df0a6401d4041808206f401d4041802e00ec03a8039008205bc01c842082bf01a4074814307d20d7c25f82b50a96057c0d3802282df00e401d838f007205bc7e089e10b7643f20b7c0390bce16ec1eb89e121f1053e16e80111a89043610b8f0e820f1f8c87d40f98a6a007a027c2e104350136170821d03bd00ee01c803b009a013c00c8a4505d20804066909f213a159c7d087cf06864292066c18f0031013e02683cb019a013c01c804d081e031c4d785b1096e10fc5848453101214c40a7915f084d0336027804d007603346dc8551002d033679c90a7025a428a027c107009b00ec01c804d009e006427882e903c208fc066818f003e3d1c86686a70fc6035e19580f90525033600c818f05d22914278864d00721ebc0f080d70be60f9c1f284b7087e0eaa027c04d019a056c086803902b616e420780c70b6212dc58485090c3e467c3ab826f02de3be40278f5882df06ac0068486821b03340b7804d0072084c20780c7135e16c4267843f07b22c24284820108a6187c2148947233e1fe4886810d001a3c0c2cb8f6c82df033407bc0c7135e09244f640cd809a00ec07b82eb0aa2033207bc03b009a03dc7a390cd219211f47d684bd0e7a20643cc881d002e432c36e8dc7046210ca07bc0170076033402640ef897a0c42066c49907f2035414290da809b00ec01c804d0032193427882e903c208fc06b816f031e43140668f4921aa3ffc3d7831b0fc603bc07b8990809b00e41fd804d007200ec21085b9081e031c4d785b1099e10fc1ec8b090a120804229861f0852467c3fc83d7221a07a42cb826f1dc5013601c803b019203fc1fd81430072010400b8039071e0f5c01c82dd009a03a40548487066205943698061064902a64d2872d15b21db43a78824809b0a44054403b807606d40268019148a13c40e290b1003e3e8c1c6802f043e36ea0e2ca4505d219340f080d70402006427886ab038a0d0c77a85930f9e3d0a0e2c201068617cc1f383e5096e10fc1b28d8b1ee610d47fd404d807601346218551036a00ec24988ab0a3106d601d804d00723cf40da8fa5091a42dc4f085511b7906d601d810780720b6a01dc04d0076041c00c864d09e20ba40f0827d01ae06d400f8551038a1ac47ad8ef91ada0dd430341c5948a0ba432681e101ae096c15b822f0d6217bc2f9837507ce04e44ce81c5001a355a0dac107148a0ba4326804d03c2035c12d82b704fa006401d81b5045e17bc2f983e707ca12dc09c843f038a0d9430941b5809a041c174827d09e200ec2a881b5001a03542ab87911ef906d652282e90c9a078406b825b056e13c411785ef0be60f9c1f284b7027210fc0e283651a9d041e01d804d020e0aac2a881ab001a1e4414e8fb6835737542f38dd2820f041c0d58f6b0bce3d9a0d5c107035600342a8810c83571e447e685e71f91) (ReplayFast.packedGroup 6 0x794198820305aa0b4c17182e7021a045c26e8a0b085a0d8c3b8868d08f6158c25c858f01f2183a08bcdeb1bae20c46ca410d80c2287433640f98a6203e2083c0090bb60bc44ce40ff8bd2002413881490406089a068c0c30f2e460c0688f611ea6043470240d18012173412081830a362b52061c48501731cec2f490f91f7e27847ae40b7808a00c405b91210b42021405c864d08b6002409480c3208e3c744f48d9c8187002409080fe8173460c2d09121017102de02280310186193414c80d1016e1e5c22d800903061e040838e371e3a40fc824882f06761e142a987fd10b5041e0048117020d02de32680d110a200242ed80970232411c78e8cb3195e40fc6ce9049128a14c44248801054e0d8c05b84bb097213642b641198012176c07fc0090aca41447c6841320cd034600480d103061e5c04240c38012011401880c30f9200cc2ed85270dde040c495836281870114018800901861e5c0c181190cae03fc07341198012060c068845b01ff00240c1878101fe1ab40048117096609dc15341178012062c18a86d4818700240968657022e030c0048119022d04b60048117025a411478e903f1b3a08542989183209104b608b845b001204662ed800902061374004873d06c61fb40d18819131214c4827411780121bba083c4b30aae4142073c009023103460048f21209638ec418845b20b5021600490591e4241047c389e11b41011632982990062011407380852242041c8c181170bd2034208bd18301ca17a43c88d811f923bf406a8fb6820f048c0964085810a12140838797001206ec8c1822303060cd42f487e321b5041e2f4918301a33d2c8638dc901aa436a042d183001202143cb80f501a217a40c187910aae3eda068c18b002a034420985ca81eb460c004876b0bd2060c17f8106810b04dc09f91bf0012176c08b875f044a06dc004822304c2460c2f4873d0e722b6470e8d811f9231d440c879f06660a5c10183110eea1ac41358b2d03ae03d4042896c822f00242ed81e3022d052641e8777165904de00485db025b1a44383800903c617a43968ddb0e9e080c08a83d302d9039e0048b9f01ce448407790411e3a40fc82480d51b3903be0048b9f03c603bc094816d11220bd2094c0091f0a3bc47c780d51af1048645187f708262322077cb9f0012078c7908da1128a1fc40b6822f05ea101c09c83f30e1e07fa073c13f0ca600245cf80e7208206ec71b903f2086166482440e780122e7c073879703060464090879101dd04860c581bf01a1046682d904b042e38ea073c009173e078c2ed91bf01ce03bc08bc75908fd03be7088f85117a3e3a073c009044609840f190551b423c848258e3b05fe3e1c220811512ca05b4358841708a20f7c12c40458062011489080c92242197c8c186fb08ca039600780150e3e0b446b040c98ca6116c05cc00901724104061d0451e3a40fc824812d1b3902e600480b90dde1e4444c40b9909a02e479480c31e3d02e60068226808b011405c80090306002406490411c6e3c7481f853f2085032632980c90e7a206422d800901fe1dfc37785290fd9032622d8009031603fc37780d10826218a022c797008a02e632f918300121bec46e81a308261bca022c0450bfe1c3411d40458012176c02280b9208241248228f1d01de40fa05cc0090fda068c377879101aa3e12018c0ed03de00c204cc2f70e7210bc2ec403183f2196401880e50132448422d80090306196411180c905da02e432c80e70bd617a40d484b71ec61cc45969117039607340a582c681cf004c00a8488817300240c180b901ce03fe00480fe8173002405c88751e4902e600485e7114e38f204cc0310cb2116c00480e50cb2088c06482ed013202e207fcf2520ca413c4188e3e81cf00243f685e70012060c3508785034638f4417904c81331c8404c40e581ca1e5c15d88dd0cbe002421889e1020503963cb80450133026400488990012040c4f087ec8063066c01840c981da0f02018cb9f006102e600482268133002437f404580121042018c0990326026401880ed2242194400488c70352060c25b81a311ba089c218833b0a7200340e88ad88063026407691210012231c0c181a301da1944004833b045e06a405c84b7040a149c0648045006103260048f231b463e2482e892f069e14e2022c33b0012179c7928da5001a1cc4022889a813303b4328800903de079c0d484c701320bb4072863d0632032204cc0ed0ca20d741b783290131039600485db0e721ea459681ed040209a43318081049a1c3c23a816708e503461ad8390819304a426384c5083101de0ad805f0896454c4d9812b00ee133491081390a3a0b1205cc4ef02a902c600680a8813319442f281f50d3e0b242534087800600140cc405585d21afc14f80550dee143436681d900f608640ef4009a306002203cc2190902191411c85f880ab195c1a68303059d007e16e814f1add002600f88870011013e25e863e809b05cc2f180dc803f007c023c089009e015200fc0b1003d00ee02e874704aa05cc2de87bd16ba178c06e83b1056601ec1a487ad050e0e841cc80e505aa1744023401f803e00ea01cc35104962dcc27c401f801200e400f825500ba05cc5ae87bd0e8e178c06e804107ba08641d880e5069204643d6401f8012007c0ee81e10f9a0b9410c807b033e)) (q (ReplayFast.packedGroup 6 0x3b12064c5eb018f17a4848408f8bd241e2046c0150e3500b6046802d006216ec385408d8e5600b4018808d011e460c06380b50bd242841b690be818f023c11791830012078c3ae85e902da0bd409c90a1080e12dc38781ff1299023e211849f011e18f44c1841f063215fc230804108a1023e00481c303c61d742f4816d2142101c23f8fa6811b00c401680858eba17a42d5402d8ca600c40048049010a023c04685870c061024145806303020dc42738331018e065c1a4807b05fa1ad434f869d09a21c0c016849f20a61e043c640c7893e002402480c708da38e40c1878122f63c7a047c0850ca600c4362808f0192002402480b580b2447c4c1841f0169032600490310ca6116c004903d0a6200240f190370bce3e0481c87590b69023e32986c5011d031e1338634811f002471a845b207a06fc6cd82a1206d02160188084805b11b41dd802c811b0a6481940858ca600240428653001203b44dd86c5206e1f9444a40858d8a40d2022c0db00b214dc19d808c806300c40648045010a056c2dc808f23060d042f4840f13663ba41098ed8811f00240e78814810b0324018815b0bd200242ed80c7040616e404784d5031e02140a4408f8bd2023c6f940c78b720d046ad4045806203240ad85e90b72034408980c7096e3efc76f8f5d008a14e200dc01b04ba0e9a068c1131bb503260188009018716e40244045839a07442df4031808a00240188049019200240248299010b193437c4045801200c40249183008a03b404280d101ca030c7668f47219a09bc00a8834818700240738048810b03a407680090092460c04280c91dba3b5c74d8e8b01f20e4a042c009009202140d084590f521eec3b4915b03922572042c0e901da002402491830186021400a8e8d1d2a104c74040858e721cc43dd867722b203540428eaf09ae3a8206acee501e611c2061c0ed0012012433e80c30c263a3426b8e8081870024024867d0e62456407691830186021477480090bd20122061cee51be2075423840458062011406180d5001201243ad8009009200541a040d59d9a3b3c74491831daa03540df8d548187002402480c30cb2157c0e7873881c717ac02440c3801217d40244045806201140048049018603240048049230617a477440c38012012406180c9839e0d02061c009009205fc0048049002a17a476f873d10023b64042c85b062101160048049008a038c0f786f2808b002413d804880630214022803101d2001406180c901de460c2d0803308da0c843b185a712a61f0a077c0150eb5032606480c301d2460c00280ef01ea1ce42b287bb0b761684019846d0ec6169c3e18269052e061c73f40f5a30600543af80150b5a445c2f481d302963d9a077c0c9018603bc00a85650b7600cc1c0860c81df03a42bd40c9818603a48c180050012032439c87bb0b4200cc23682ff0ec608a42d382690f85030e8c180c301a203940738f47219a00543f18243218d039e2ab9183002a082c0df8f5081cb03a403e40d181d2460c35390c51e923ffc86a80150a261cf439c87311cc220043dd867701e5030e061918300121e6c06884ab01d2001400380150e3e062c77c8f5b01b6137c07c833b22c222dc3d040d180121e6c2ab918307de0392061d183018614bc27f90e9002a1f8c12190e2818703a48c1807d018617a4064873d0e721cc440087bb0cee03cc87d40c98bd2005429d40c381d203d204cc09921f102160228031010902e619d838d11b62cba042c00901d202e40c180852082235481f4085a306001c07480b9010a00243c080c31f0a1e442da81211182062a061c0e90012060c2ab83ef0241021600481832096460c3c080e720b60cec04280db011b02340b4813d05261e1411f87fd0221021604280ef019102e607483b905321684019846d0c9a1d8c18785a7118502de12f839706e20b4a03ec009030501160188045016e01f405c85a1224201bc8c180c30416034410180ff021a3d1c7a884491ded043621a8fad01aa3eca07fd0e1219603547a740d19b8e1f146e6887f1b9d030e8c180c3040617a406880ff1dfa041e2cb91750cf5034600785e92306159487680d50f223f3a061d183018635841688d6c8187460c06180150ac9030e6c28dd7082637aa05cd121018501f603e80b901a217ec00487c90bb6041a068c7c90012176c39e85e900ca1804269810f067d02e624287c9017101f68c1809701a201f43cb810d0d4e045c7a383ef1e15045e8c18009022e060c28983ef2199045e0128e5f07de0d4a086c10d022e004c2b28f5907de3c5208bce031c160c546fc410da306002400a873d0cf6043412081830fc6155c87a410d9cda155c717407d80fa00242ed85fb020f17a42f581070c9a435a083c1490406372203ec0090bb603448c1807d04ca090407f810d0bc6193408381830fc60ed42594107852e20f41348331020d043626e80090bb604348c18363029203e4338410d8012176c030800903c60a5c41e814906620abc0f286e881ff3d647b684131e0101f606880090bb6460c39e881900fa178c32685eb01fe090414b883d04d20cc408381830fc643cc4119108820f00242ed85eb23060184099863908a61e74110877081ff39ac73d84f31cf901f600485db01a200043a8873d10ae20643f8918303c603fc0838241052e20f40a4807d04da) (q (ReplayFast.packedGroup 6 0x3b400d906d017f16cc01f40378a4a42ca00dc0ed006200dc342801a806f006c01880e90bfa00c400d811b0062006c01b8009038602fc29a8005054e1fcc25b83e9087e100c7288f39066a2b5205fd183052900de00480e9017e060c0028403017e00dc01881e30aae3e8c3c8808a817f006c0188100806f006c8c18031002a164c7a28ef50a6a00dc79d89b30256101c2da8f38806f006c8c18031002a3d140df845e803700c400480e901da001400380491f0240d47e98f1b230640f429a80bf0b4240cc01b855720760034016801b1b3502fe0e1855720661fcc36740b38a020322058c0010bce41e202ac003003a19b402a81b30b8a0622056c01d0069024e04986748153140402f40a783ce194407682e5035201ec263821903ba0ac415f828901020c5c2d285470a92065431b40a58a02000404ec5e71e65024e00680111a85022e0668031213901c6798808b1b6220dc56a82d7047e01c40f0811e81173cc4045811f00e22b52045c2a3047e2b52041c1150dce2692039c2d71e6214e425b80fb106e3924798800d0e5a1d3c350876d0e6245641f083e922a608fc12a843f019a41b4215813515b101c6123908880d3179c844405f8bce000202ec0bf0069016e4b390788047044c84480231c96004c02d909300be058a011c02300b6424c02e805f8e7a20640899089000600147cc8697084a14cc84a8feb02f20d541fe405d8e7a044c844865b0ade01740748fea80bb044c84485330f7e3faa02dc0c9038e07ea011c0151e65000601180691b6a0004726800b00e2010c838805f019a01747f680eb2122031c8158f9b1e6a050c054809d06622ab40104023808601c402f80cd21220004726844100d236d40058072800301c40348db5008641c402f80cd00ba3fb407580c72056050402d802300423e6c79a800d134a045405480010e7a1db419881db10020f84041816502ba149c05280a70855020e0b4808b22da03f2011c07100ba3fb40a0811300d2025c0114071818e40ac0238db500e241ec8c19099211642440418e4d0542002c3088565233e425a041c07120f636d48c19099211606f406685311e6a00343f98f9a80e3460c84c908b00ea01c202ec0c72056010c04980cd00ea06f402f907b1c9a02cc84580ad2132020c02e40ad808641c429a829302d63cd2049c04320e24244049908b0a6625643dd88712306426419d84ca81274244063902b008641c44dd9099088a393479a809310021cf400680d08127031c815804320e242444dd9099088a39342968f350676044c83d812f04ae16dc010843f0bc236d40588f9a8107393400580831376422a041cb9f0aca425a02ec0471b69010e0218fed066e426402e907b0226422c04980718426033202ec0431fda017432c858680bb422c7cd80431fda0cdc84c83510126033426f8775102206043959119004215f484b4043808601c483d4043807240ac02e8db5001e18b4021908a80e300e4815805d1b6a003c316908b01260674066405d8c5a422c01c902b1e6a0054021815b20f5010e04980cd09ae3e6a01cc03920f6010c0ad803a8087024c01c80f720f500e679a80ad0cb203b408281a905ae0b9425b80431c9a00e40388fec8073019c1a88191046a00e2021c10505ca03b432c805d04aa03745ae803b0106010c1d840ad9e6a422c0568021018a00440068e4d01a315446da40c58126033422c863b05f23fb419b9098815b3cd48458093019a3e6c26f859b213214c43ba88130cee180c14581810b2206141988e4d229a3fb2049c0691b6a02b422580b3087e393442f8307004101a6848804701a1017e8388589018a426484880691c9a017c22580f11fda0cec0848ad9047e090c049902b0eca0c32034d09121323cd40378011048a03cc7f680690a9e2b64198851481e73cd400887e281673934848823f01e6091481580b320e1042679a800d002236d40fb8e4c81a317a481540cd81a2420c066801910810336066818f20e903360848f950b8603348408daf09be00bc4728851210d0426422804720490336066908281a342142f39082819b03b442080190bce421202ac16507060572015c055006a082417482e500560c04182807900f500ae01a82e905ca0824015803500f21f44146807a80ab1c1401a402b841216cc18286530f9600ac16a402182120084066810900423afc02a8ec2819b3b0c2f480cd009101560688ec10bd204440248d5300aa043c2b28ec6822317a4355804880ab0154246410f801a3a1a086c00d097a19a2065c10d0069008610880091d8a05d46ae8021001a3a42010c21100123b140bd80211da6001474f872d0f22446477081e7021a3bac06584070e4a196419140d19d8603b40f780d0821b08241828361005604c2084c5e71d8503fe0a88034813f3efc86790f909ca027a07cc109030103d601f81c1006903ce84882471c9900ce019830f130503be32a85730961039e01f90208177103c07785e9081e03bc079820301ce02ec08990fb086a3f22079c15b081e209c07740e7881e03bc00480e703f617a488340bb881e02ec077c00906f60122073c0090345036e05980ad047e036a072c0312171036e21f8ad481a7034c092860501b6193c1f58f971c260a9443e8ef281b73e4c0ad81131f2e01d47ca83e31af6003477940d59b66179c6da40d18bce) (ReplayFast.packedGroup 6 0x24e0028316810700141164073800a06a2038c0050f9101b6002913680d700141b3400780d601b400385eb0b520002025c5eb0bd200042809088804f009c009c7e1205e004c025907e80af0f4403c40538416233a028c8b90195013e00480cc808b025c0244013a11e3e7c02280131c9e154479b88ab1b6d004e0278013205d013e19780471b6d004e1978db709be004c4cb898280971b4c0028113211e2ce400c8db700023e7c79b89a5021a12f43b6909b00ae1bd200cc0050031009e2808026808b42542f4902e808700fc81140418bce424a01ec5e71c9500ee820800920ed00e60248307206100a61e883c904c61f3200dc03f1efd0016014800501da00ec32687350076193401480050f6600a400a801b00761934002872b0bd63f2c2b2818f1f6100a601c8009000a02fc00d8ef30c4a00a40668609012a036c70940298072002400280bf00363e64014874701da179c000864d05d22914020859d03c216f47cf82b71c26063c2f2844101562cbc18182a4807300f400d4029800a02fc0768f97001214aa002c01b0072010c0048005000f0c1c0244005800a006c01c8609005203b404a876a800b00e400d86a90c120114189802901da12142f480ed008600a400280070131011601c801b0d52010c01480ed000a100c28585e9013d010e00d80390c12025405f80ed0052422401480ed017e3924025811f1e62010c1238ad5003600e430480070089012e00d80390c12010c01480bf01da001c0b98e4900e2011621f80a2807302fc0768029007200247988043003603a42cd860301f21644314802104a2392201cc029017e03b401c811f0076193442a40398052006c07680070e56180c01d80f90c9a0b2c024823d04d200e402287390f5225ec399404581da056c0914039800e006c301803b059608f413480f900921934395859b008600a40768045002a00e2022c7390e621ea48ac897b21a6440487382571dc5010e07680e90052404405f8fe9001217a47ec40418b36006a014c0290c9a00ee362801a805300a405f801b008600ec00284030bce1e4405f9078807700ec05f80290082006c02185eb1e31010600d8015007600f6024860301f100ee01480bf003600be023803b012500a6019802f001200a400d80070b361cac30180f90bca01241658015047a155c13484ed21ea013c878403988621fb2019c009006500be004802f006700cc2f587ec806700241418f24805f006c304809500120ee4076802901d2001401781a30d52040c27082f711ca20448a391dd221a1f042ae865d0b2e1a2c6a482010d4a107c019849c805f006c004830701c500a601c802901d20014201803d0bda1b7c245802f1b2a011c325403d8e56006a01cc029003603a4395901c805303a4014803906fe3f7201cc01b001216cc01c4029807a006c07480ed000a001c20f8983008e01042d88183083601443048307005100f601e80e9021a055a01ec5e70d35006e0768005018e01cc00d818f007a3e448348045019a460c2099072808b00f400d906f031e41a40398f9101d23cac2f380010f220054008800d204239146d582e9148a012c0f0403d831e01cc00d80e9007a3c1c7b88fe5008a223c7134045803603a401e8f71031e01cc02980450199014e4498fe4808b03a40c7801b007a3f940398f712306104c7f8403da3060114039801b01d203b4003803d0a4e14d4314843b1e6e025421f909515ae393a01ec0450036020c05c8095007a3cdc0b58e4e807b00f4039801b0676014c7798f331bfa0e3413984c280a701cc00d800502d6384c26f87f301b2024c0298e328173020c01e80730036033405c816b018a03440788e1281a301cc00d80cd082600f2062c03d00360342041c03d00e6006c04180cd018a034606e8f9e818b0cec062813c8173006c06680b90079020e01e804500e6006c04a80d101063cdc0758f3281a3384c727833b08d60e32041c03d00e6006c09d8f9f01d63e6201ec045031e01cc00d8f931e5a020c83f8535007a033404a80f320f1020e8aa8045831e01cc00d80d11f263cb406980cd007a460c83f403da0f20cec29980831c8e00f46d68045004206342e7810b0aea186406b40d38036063c0688f2d00e6181483c907f0a6a034c40e84b722a603ce723816b01d7091414940d38676204c8a38677222e26948a688291b5a391c2a8902281a3006c06880b90c02033205cc01b1de601cc26f853323063ccc05c8f3681a301cc00d80d101d6384c06980cd01e2460c7cf40f181e215440228f7f002a1c5474c40f1916a35ea069c01b01a203ac709807301a6454c7cc8f9f096e14d419d832b0c2a21b2075c0d100e6006c0b580eb019a034c7cc8f9f048a0c7a075c0831f310346039801b01d60344008860109ae0332075c0731126037603984df003603342998817101610fc408837d07c9034600d8601019a01cc00d84132306393a062c6770f0a204c3fe8956810714cc19684410a4500f6003800d022a1cb419e874f087e0f941f48407096e00f42b4808280e7006c07680bf1e6242242f4811f00e600440068e490aa236c2039c01b01da031405f861b01a242242f4811f1f2e037411f81e100e6087c6d840dd81da186c3f19183211d034607680d110a6047a068c0ed0c363e5c0ef8073008e36c205fc0ed017d031e0bd803e818b)))) (q (q (ReplayFast.packedGroup 6 0x4422016c0030012083c829402b80421cac00b4027800600248264021800a009c0109035001200bc8364021803a0014013802b01ce01242dc91831e36007c81e802d2076008426e803520661dd440891dd05e63e0201ac0270c022e0444e402b80120064000800915090076002803f02f60074015402f800a00fc106879303ba082401a8019005e01e41314027810a00dc013875c806f00140e3803f004600b40028085003e071c01f80230076014401b403b800a17a40e3803f0046460c3ae90b31e7e42fc00a803b003e010c05a8dbf1f4e080c26f8107217a05b44a782f4808700148598ecb05f206f4855403b838e1d7403681fb000a17a485985e9230600ec00f8077217e084c855403b8bd23cfc00a80378aca1a52013c64d05321c2c00281c7007e008c0ad845f2306047405d40238fb60054011801f00961e442bb402380ea17a401180cc803f009c002801f006e00fc047401f803e0024058401f803200d401d801f041a1e3c3c9805704c500ee004802f016100e600c805e805f08343c98209005e10e201bc0050085009e018801f0012038200fc01f000600241119183004e01240228caf196600e481f90491e3a018c0c0853101320d440298183067a10341b1863b0ad611e425c859508b9009e443865e803f001400181e3090a00ea00bc037004e02d400f8003002d009e002803700b2007c01f80cd004e028c4544037803e00dc002803f009900de00f840500a9009e002801f00b2009c6d88405007d009e8c180a3016a000c00b8005000600fc08f8183019a41b4724802703aa3cc200fc00500b20024018802100b636f481a90a9016a460c0728e550146007c0c18537006d016e0108005001201ac6d086030bd62e046ee402180b20174010805b00c60264004843d1b3d016e02c805d0042016c030831500f901861a8818080b7016402e802100c6026400486611b3900860188009004202d402d4021a30600c400480211b72366c6e28dbb09ba14c406c8d68804300c4028800903c6008404590b1014621dc0c140218062014401081bf2365008601881e300fe028c010405d8062002402c805d016a02640318061215e060c028855680bb00243b08da680b3019402c800900620264183805b891e366a02cc07102a201340a880558032035201ac005014100be1808005007e1f4414681b08053460c009401f800a007c01f83851885008603e8fe2803f3cac00486a31e35001600f85e900421404002862d006242ea010c5eb003d001600280b3003f001400f80490012022432c8073096e041405282d70a0200042f38034803f00a4010801f001200bc31685011129014600481c2805f007c004862d005200c481b40298c5a019c010c031003f001400f8029016640a200fc01f0c5a005c0104029800a02a2010c0210cb201ca010c0210a02001408984b7005241e40438f328053001402f40218c5a007c014865100e6131c262810505ca0d1c010808108c600bc0534035800a01546d9402f8e22190c31b4021820a19440178303014d007e2808659003e02d400280210012000403984b7014a179c0028113010e41e2010c501000a02fc280862d0062016a00fc19b006a231400f809505ca1dcc3288443005e0c0c04d401f8d0202d404b80050c5a140400f8001004217242c5844309de024c0c180b70a4e009c2f590210fea01bc41a8389019d008601a80210c5d00d627584c502e1008632880590c5a118c06f83c5089a02440558281056202f42a281450c6e051c274401f8c5a044c01640058cb2017418082fb003e008404f81b903e600d415c8439000900d60828021803e239c01a401f80ba0c04028801f00f603fc01a80ad10d60a3c8c18021013a1d2404140218cb2008203dc05d05f60c0403d817d024d01ee02e830105f60b9403d805105d201e204ec5d10b92156c0fe40879f32424c3398db2810702f406080590f610176098835d0a3e0172037c7e303050086010808280cf14043ae405b8eba2272026cd990bd236ca01ec00d1e6500ce03880888043044c1d7814c803f09340d740078066000e00f800306d6001a00fc021003d00be04984ef0cdd00860bd8006803f03d4003c8870c5a001c005c0690001001e01080c90002002c0248fd1030210241988007019a14cc2f380b91c6645ec78c400b8042000400f8007019a00bc01e800b0aae3fac2b285991fde2e7c013403d8b2200f2017c021000e03340178557008e3622010c001013a008403780c90002004400f84bd009a01240518d990c663dfa026c067000e033415385270a62009c057835704a60312010c001007a000401084bd0192001c066804d009240a40c083cd06620ea40134021819200840268f18804300f4000401f80b6007c0638007019a021c010401f818e001c00f8505030603343c1805a818f007c316811f0c5a214a00fc01f00b500861098026803f032c0a9862d0b22056c7248db1003e031c01380210c5a001c066844121110086010862d0b22392400380cd1136217c7f4823f00ce0bbc1ea40c78b22001c06340cb8b22001c0668213004e031e42880f6818b1ca490440b1803202c202dc0b10032016a05fc0010bd6227a05cc2552051015629c8f98800b001402a40b7800a03ba055c005016d028e0028796813f00141034099800a447a04ac0050865) (ReplayFast.packedGroup 4 0x7c08f8f191c66004439e800d019a0194300884f00350036002801d0006047c78c8007173e40bc00885992051000e0188002800f001c00f80c3000e007c03a8019001200740008007003e179c0028009003a00a40028009003a013c1099088800f00340238006801b0fac0248007004a005a003c003000a0074018800d001e047c00380cd0036104c014400f800600c400e80190002179c0018031003a00f46d9400d800600c400e800d0032000400785650081003e002801d00d1002e00c800a801b000c0028031003a047c81684dd000e03341b185310051001e0018031003a18048148b8100bd000e0108007001a000c8c180bb0006002403a81530092221c10986f2801b008444380210006001c0a980090092001437d40078042221c010800d003e009c00180090092001c37980150b76003a013c021001a007c0018009042201240468006801f001400180090df61594081400d803e008401588870c060184001830700120034007904f0bce009a007c3070de600360018307001e002401680070306000c0318537053609a411e8331001900b60028003060e003c8c180090f02060414583310fda00360068945108e21cc22986b8801f001400191830012060c016800f20ca3ca43c0821520b5003e002800f230617ac87f919f00fe)) (q (ReplayFast.packedGroup 2 0x7400089b322a6101c25b80110946002a008c00d001200747cc800f801a002400e8038800300740068009000200e47cc4001801a006400e800d001200042f38005001a002400e8db31c960cbc844400d800a0124003801d0006047c5cf85b9205e007c00681bd0036104c066400d800a012400e80030b72) (q (ReplayFast.packedGroup 1 0x7c0078f9908260042009c005000e002c006801d0002013c004821300232e7c009400b800a003400e80090015000603a800d0066001400f800d0012) (ReplayFast.packedGroup 0 0xc00e8023000a002c006801d0002013c00480070026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34824 : (runProg 6 (evenMask 217) (s34824,get4 s34824 0) p34824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h74 h75 h89 h98 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34824 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3670,(R Z7456 u118 118),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z989,Z5067,Z989,Z989⟩,⟨(R (R Z1814 u97 97) u115 115),Z6110,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6908 u74 74),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R Z272 u5 5),Z3879,Z7605,(R Z272 u5 5)⟩,⟨(R u119 Z1184 119),Z5217,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2041 48),(R Z6290 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2999,(R (R Z7037 u74 74) u75 75),Z2999,Z2999⟩⟩,⟨⟨(R Z484 u9 9),Z4889,Z7832,(R Z484 u9 9)⟩,⟨(R u89 Z1397 89),Z5495,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2242,Z6592,Z2242,Z2242⟩,⟨(R Z3210 u118 118),(R (R Z7186 u74 74) u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z705,Z4976,Z705,Z705⟩,⟨(R u96 Z1561 96),Z5865,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2386 112),(R (R Z6774 u75 75) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3443,(R Z7308 u75 75),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,Z7489,(R u65 Z130 65)⟩,⟨Z1036,Z5104,Z1036,Z1036⟩,⟨(R u116 Z1863 116),Z6166,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u119 Z2817 119),(R Z6930 u75 75),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4754,(R Z7655 u118 118),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),Z5262,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,Z6338,Z2084,Z2084⟩,⟨(R Z3050 u115 115),(R Z7067 u75 75),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z590,Z4920,Z590,Z590⟩,⟨(R u96 Z1445 96),Z5586,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),Z6643,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7208 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z748,Z4997,Z748,Z748⟩,⟨(R u96 Z1603 96),(R Z5966 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),Z6799,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3498,(R Z7334 u75 75),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3823,Z7532,(R Z165 u3 3)⟩,⟨Z1101,Z5145,Z1101,Z1101⟩,⟨Z1934,(R Z6202 u74 74),Z1934,Z1934⟩,⟨(R Z2866 u52 52),Z6957,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z352,Z4790,Z7685,Z352⟩,⟨(R u89 Z1287 89),Z5305,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2159,Z6396,Z2159,Z2159⟩,⟨Z3121,Z7100,Z3121,Z3121⟩⟩,⟨⟨Z645,Z4936,Z645,Z645⟩,⟨Z1490,Z5706,Z1490,Z1490⟩,⟨Z2327,Z6717,Z2327,Z2327⟩,⟨Z3331,(R Z7235 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5018,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),Z6030,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),Z6826,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3530,(R Z7380 u75 75),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3862,(R Z7560 u118 118),(R u65 Z231 65)⟩,⟨(R Z1144 u118 118),Z5186,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2010,(R Z6242 u75 75),Z2010,Z2010⟩,⟨Z2959,Z7002,Z2959,Z2959⟩⟩,⟨⟨Z386,Z4843,Z7796,Z386⟩,⟨(R u89 Z1335 89),Z5417,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2205,Z6464,Z2205,Z2205⟩,⟨Z3158,Z7155,Z3158,Z3158⟩⟩,⟨⟨Z667,Z4952,Z667,Z667⟩,⟨(R u32 Z1523 32),Z5785,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2348,(R (R Z6748 u74 74) u75 75),Z2348,Z2348⟩,⟨Z3393,(R Z7277 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5046,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6068,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2487 112),(R Z6875 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3617,Z7410,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3677,Z7461,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1017,Z5071,Z1017,Z1017⟩,⟨(R (R Z1844 u34 34) u52 52),Z6120,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2726 113),(R Z6914 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z289,Z3884,(R Z7613 u118 118),Z289⟩,⟨(R u119 Z1189 119),Z5233,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2048 48),Z6298,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,(R Z7044 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z531,Z4903,Z7852,Z531⟩,⟨(R Z1411 u75 75),Z5501,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2254 48),Z6600,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3235 u55 55),(R Z7190 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z723 u74 74),Z4981,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1575 32),Z5879,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2390 112),Z6780,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3449,(R (R Z7315 u75 75) u118 118),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z153,Z3741,(R Z7496 u118 118),Z153⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5116,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6174 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2827 119),Z6937,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z333,Z4760,Z7660,Z333⟩,⟨(R u96 Z1232 96),Z5266,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6348,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3056,Z7075,Z3056,Z3056⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4924,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1452 96),Z5638,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2300,Z6652,Z2300,Z2300⟩,⟨Z3317,(R Z7214 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z766,Z5002,Z766,Z766⟩,⟨(R u96 Z1607 96),Z5980,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),Z6805,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3505,(R Z7340 u75 75),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z177,Z3829,Z7538,Z177⟩,⟨Z1115,Z5157,Z1115,Z1115⟩,⟨(R u98 Z1955 98),(R Z6208 u74 74),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2924 113),Z6964,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z360,Z4802,Z7773,Z360⟩,⟨(R u89 Z1296 89),Z5310,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u98 Z2170 98),Z6404,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7111,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z650,Z4940,Z650,Z650⟩,⟨(R u89 Z1503 89),Z5721,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2334,Z6728,Z2334,Z2334⟩,⟨Z3339,(R Z7258 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z895,Z5024,Z895,Z895⟩,⟨(R u96 Z1648 96),(R Z6036 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),(R Z6851 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3540,(R (R Z7391 u75 75) u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3867,Z7569,(R u65 Z238 65)⟩,⟨Z1148,Z5194,Z1148,Z1148⟩,⟨Z2016,(R Z6258 u75 75),Z2016,Z2016⟩,⟨Z2965,(R Z7011 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4854,Z7802,(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1342 89),Z5430,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2212,(R Z6476 u118 118),Z2212,Z2212⟩,⟨Z3167,(R Z7166 u118 118),Z3167,Z3167⟩⟩,⟨⟨Z671,Z4960,Z671,Z671⟩,⟨(R u32 Z1533 32),Z5815,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R Z6752 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3399,(R Z7290 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5053,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z6082 u118 118),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6882,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3644,Z7416,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3699,(R Z7469 u118 118),(R u1 Z40 1)⟩,⟨(R u116 Z1022 116),Z5083,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u98 Z1848 98),Z6138,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2749,(R Z6918 u75 75),Z2749,Z2749⟩⟩,⟨⟨(R Z296 u66 66),Z4736,(R Z7624 u118 118),(R Z296 u66 66)⟩,⟨(R u119 Z1194 119),Z5247,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2064 112),Z6314,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,(R Z7050 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4907,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5540,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2261 48),(R Z6612 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u119 Z3255 119),(R (R Z7197 u74 74) u118 118),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z737,Z4986,Z737,Z737⟩,⟨(R u32 Z1579 32),(R Z5934 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),(R Z6788 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3455,(R Z7320 u75 75),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z157,Z3760,Z7503,Z157⟩,⟨Z1071,Z5137,Z1071,Z1071⟩,⟨Z1911,(R Z6179 u74 74),Z1911,Z1911⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6945,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z343,Z4767,Z7666,Z343⟩,⟨(R u96 Z1242 96),Z5277,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2133 u97 97),Z6366,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u116 Z3080 116),Z7086,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z621,Z4928,Z621,Z621⟩,⟨Z1466,Z5658,Z1466,Z1466⟩,⟨Z2312,(R Z6686 u118 118),Z2312,Z2312⟩,⟨Z3321,(R Z7220 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z774,Z5007,Z774,Z774⟩,⟨(R u32 Z1628 32),Z5998,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2436 112),Z6811,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3514,(R Z7367 u75 75),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3852,Z7544,(R Z189 u66 66)⟩,⟨Z1124,Z5166,Z1124,Z1124⟩,⟨(R Z1974 u118 118),(R Z6224 u74 74),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2933 113),Z6973,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z374,Z4808,Z7779,Z374⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5362,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2189,Z6424,Z2189,Z2189⟩,⟨Z3147,(R Z7140 u118 118),Z3147,Z3147⟩⟩,⟨⟨Z654,Z4944,Z654,Z654⟩,⟨(R u89 Z1509 89),Z5738,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2340,Z6734,Z2340,Z2340⟩,⟨Z3372,(R Z7264 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u50 Z901 50),Z5030,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1652 96),Z6044,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),Z6856,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3572,Z7398,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z258,Z3871,Z7575,Z258⟩,⟨Z1162,Z5198,Z1162,Z1162⟩,⟨Z2021,(R Z6266 u75 75),Z2021,Z2021⟩,⟨Z2984,(R Z7017 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z471,Z4870,Z7815,Z471⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨Z2229,Z6488,Z2229,Z2229⟩,⟨Z3181,(R (R Z7174 u74 74) u75 75),Z3181,Z3181⟩⟩,⟨⟨Z679,Z4967,Z679,Z679⟩,⟨(R u96 Z1547 96),Z5849,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R (R Z6759 u74 74) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3425,(R Z7294 u75 75),Z3425,Z3425⟩⟩,⟨⟨Z968,Z5058,Z968,Z968⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6094,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2673 116),Z6894,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3651,Z7422,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3706,(R Z7481 u118 118),(R u65 Z117 65)⟩,⟨(R u116 Z1028 116),Z5096,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u98 Z1857 98),(R Z6152 u118 118),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2754,(R Z6924 u75 75),Z2754,Z2754⟩⟩,⟨⟨Z308,Z4746,Z7631,Z308⟩,⟨(R u32 Z1210 32),Z5258,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),Z6322,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3044,(R Z7055 u75 75),Z3044,Z3044⟩⟩,⟨⟨Z569,Z4913,Z569,Z569⟩,⟨(R u32 Z1431 32),Z5572,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),Z6626,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7202 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z741,Z4993,Z741,Z741⟩,⟨(R u96 Z1599 96),Z5958,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),Z6793,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3464,(R (R Z7327 u75 75) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z161,Z3764,Z7509,Z161⟩,⟨(R Z1091 u81 81),Z5141,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1920 u97 97),(R Z6186 u74 74),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z6951,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z348,Z4776,Z7672,Z348⟩,⟨(R u89 Z1281 89),Z5293,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2140,Z6371,Z2140,Z2140⟩,⟨Z3105,Z7092,Z3105,Z3105⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4932,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1482,Z5694,Z1482,Z1482⟩,⟨Z2316,Z6708,Z2316,Z2316⟩,⟨Z3325,(R Z7229 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5014,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1635 32),Z6020,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2458 48),Z6820,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3522,(R Z7374 u75 75),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3858,Z7550,(R u65 Z221 65)⟩,⟨Z1133,Z5182,Z1133,Z1133⟩,⟨Z1990,(R Z6234 u75 75),Z1990,Z1990⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6979,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z379,Z4817,(R Z7789 u118 118),Z379⟩,⟨Z1327,Z5379,Z1327,Z1327⟩,⟨Z2201,Z6448,Z2201,Z2201⟩,⟨Z3154,(R Z7147 u118 118),Z3154,Z3154⟩⟩,⟨⟨Z660,Z4948,Z660,Z660⟩,⟨Z1516,Z5744,Z1516,Z1516⟩,⟨Z2344,Z6741,Z2344,Z2344⟩,⟨Z3380,(R Z7270 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z920,Z5035,Z920,Z920⟩,⟨(R u96 Z1656 96),Z6052,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),Z6862,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3613,Z7404,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z265,Z3875,(R Z7600 u118 118),Z265⟩,⟨Z1177,Z5211,Z1177,Z1177⟩,⟨(R u48 Z2032 48),(R (R Z6276 u75 75) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2993 u114 114),(R Z7028 u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z477,Z4875,(R Z7825 u118 118),Z477⟩,⟨(R Z1383 u25 25),Z5484,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2238 u75 75),Z6574,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3205 u118 118),(R (R Z7180 u74 74) u75 75),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z693,Z4971,Z693,Z693⟩,⟨(R u96 Z1557 96),Z5857,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),(R Z6765 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3434,(R Z7304 u75 75),Z3434,Z3434⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5063,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1798,(R Z6102 u74 74),Z1798,Z1798⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6902 u74 74),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3663,(R Z7429 u118 118),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3671,Z7458,(R u65 Z24 65)⟩,⟨Z992,Z5068,Z992,Z992⟩,⟨(R (R Z1815 u97 97) u115 115),Z6112,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z6909 u74 74),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z282,Z3880,(R Z7607 u118 118),Z282⟩,⟨Z1186,Z5224,Z1186,Z1186⟩,⟨(R u48 Z2044 48),(R Z6292 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3005,(R Z7038 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z518,Z4896,(R Z7846 u118 118),Z518⟩,⟨(R u89 Z1399 89),Z5496,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2243 48),Z6594,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3211,(R (R Z7187 u74 74) u75 75),Z3211,Z3211⟩⟩,⟨⟨Z706,Z4977,Z706,Z706⟩,⟨Z1572,Z5870,Z1572,Z1572⟩,⟨(R u112 Z2387 112),(R Z6776 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3445,(R Z7311 u75 75),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3724,Z7492,(R Z139 u75 75)⟩,⟨Z1042,Z5106,Z1042,Z1042⟩,⟨Z1871,Z6168,Z1871,Z1871⟩,⟨(R u119 Z2821 119),(R Z6931 u75 75),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z329,Z4756,Z7657,Z329⟩,⟨(R u32 Z1219 32),Z5263,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6342,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z3051 u115 115),Z7068,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z591,Z4921,Z591,Z591⟩,⟨(R u96 Z1446 96),Z5597,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),Z6646,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7210 u74 74) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z749,Z4999,Z749,Z749⟩,⟨(R u96 Z1604 96),(R Z5968 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),(R Z6801 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3500,(R Z7335 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z173,Z3826,(R Z7534 u118 118),Z173⟩,⟨Z1102,Z5146,Z1102,Z1102⟩,⟨(R Z1946 u34 34),(R Z6203 u74 74),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z6958,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z353,Z4793,Z7686,Z353⟩,⟨(R u89 Z1290 89),Z5306,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R Z2162 u34 34),Z6398,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7102 u118 118),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z646,Z4937,Z646,Z646⟩,⟨(R u89 Z1497 89),Z5707,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2330,Z6718,Z2330,Z2330⟩,⟨Z3333,(R Z7236 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5019,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),Z6032,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z6827,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3531,(R Z7382 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3863,Z7564,(R u65 Z232 65)⟩,⟨(R Z1145 u118 118),Z5189,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u119 Z2013 119),(R Z6244 u75 75),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u50 Z2961 50),(R Z7004 u118 118),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z403,Z4844,(R Z7798 u118 118),Z403⟩,⟨(R u89 Z1337 89),Z5422,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2208,Z6466,Z2208,Z2208⟩,⟨Z3163,Z7156,Z3163,Z3163⟩⟩,⟨⟨Z668,Z4956,Z668,Z668⟩,⟨(R u32 Z1530 32),Z5788,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),(R Z6749 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,(R (R Z7284 u74 74) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z936,Z5047,Z936,Z936⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6070,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2515 113),(R Z6876 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3618,Z7411,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3680,(R Z7463 u118 118),(R u1 Z36 1)⟩,⟨Z1018,Z5072,Z1018,Z1018⟩,⟨(R u98 Z1845 98),Z6122,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u50 Z2745 50),(R Z6915 u74 74),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z293,Z3885,Z7615,Z293⟩,⟨(R u119 Z1190 119),Z5236,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2050 48),Z6300,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7045 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4904,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1413,Z5505,Z1413,Z1413⟩,⟨(R u48 Z2255 48),Z6602,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3236 u55 55),(R Z7193 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z724,Z4982,Z724,Z724⟩,⟨(R u32 Z1576 32),Z5883,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2401,Z6781,Z2401,Z2401⟩,⟨Z3451,(R Z7317 u75 75),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z154,Z3756,Z7498,Z154⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5127,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6175 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2828 119),Z6938,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z334,Z4762,(R Z7662 u118 118),Z334⟩,⟨(R u96 Z1235 96),Z5267,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,Z6354,Z2110,Z2110⟩,⟨Z3075,(R Z7077 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R Z616 u75 75),Z4925,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1456 96),Z5641,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2305,(R Z6678 u118 118),Z2305,Z2305⟩,⟨Z3318,(R Z7215 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R Z771 u75 75),Z5003,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1608 96),Z5982,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),Z6806,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3506,(R Z7341 u75 75),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z186,Z3830,Z7539,Z186⟩,⟨Z1116,Z5160,Z1116,Z1116⟩,⟨(R u98 Z1957 98),(R (R Z6214 u74 74) u118 118),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2927 113),(R Z6966 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z365,Z4804,Z7774,Z365⟩,⟨(R u89 Z1299 89),Z5312,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u98 Z2176 98),Z6416,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3133,(R Z7113 u118 118),Z3133,Z3133⟩⟩,⟨⟨Z651,Z4941,Z651,Z651⟩,⟨(R u89 Z1504 89),Z5723,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2336,Z6729,Z2336,Z2336⟩,⟨Z3341,(R (R Z7260 u74 74) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u50 Z896 50),Z5027,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1649 96),(R Z6038 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),Z6853,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3543,(R Z7395 u75 75),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3868,Z7570,(R u65 Z239 65)⟩,⟨Z1149,Z5195,Z1149,Z1149⟩,⟨Z2018,(R Z6260 u75 75),Z2018,Z2018⟩,⟨Z2976,Z7013,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),Z4857,(R Z7809 u118 118),(R u65 Z450 65)⟩,⟨(R Z1359 u74 74),Z5448,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2218,Z6482,Z2218,Z2218⟩,⟨Z3168,Z7170,Z3168,Z3168⟩⟩,⟨⟨Z676,Z4961,Z676,Z676⟩,⟨(R u32 Z1534 32),Z5816,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R Z6755 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3412,(R Z7291 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5055,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1765,(R Z6084 u118 118),Z1765,Z1765⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6883,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3645,(R Z7418 u118 118),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3701,Z7471,(R u1 Z41 1)⟩,⟨(R u116 Z1024 116),Z5091,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1850 116),Z6142,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2750,(R Z6919 u75 75),Z2750,Z2750⟩⟩,⟨⟨(R Z298 u66 66),Z4742,(R Z7625 u118 118),(R Z298 u66 66)⟩,⟨Z1195,Z5252,Z1195,Z1195⟩,⟨(R u112 Z2065 112),Z6316,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,(R Z7051 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z565,Z4910,Z565,Z565⟩,⟨(R u32 Z1425 32),Z5541,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),Z6618,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u119 Z3257 119),(R Z7199 u74 74),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z738,Z4990,Z738,Z738⟩,⟨(R u32 Z1580 32),Z5951,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),Z6790,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3456,(R Z7323 u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3761,Z7504,Z158⟩,⟨Z1077,Z5138,Z1077,Z1077⟩,⟨Z1912,(R Z6180 u74 74),Z1912,Z1912⟩,⟨(R u119 (R Z2835 u115 115) 119),Z6946,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z344,Z4769,(R Z7668 u118 118),Z344⟩,⟨(R u96 Z1244 96),Z5286,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2134 u97 97),Z6367,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u116 Z3086 116),Z7087,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z622,Z4929,Z622,Z622⟩,⟨Z1475,Z5679,Z1475,Z1475⟩,⟨Z2313,(R Z6688 u118 118),Z2313,Z2313⟩,⟨Z3322,(R (R Z7222 u74 74) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R Z775 u75 75),Z5010,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1629 32),Z6002,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2437 112),(R Z6813 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3517,(R Z7369 u75 75),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3854,Z7545,(R Z190 u66 66)⟩,⟨Z1126,Z5167,Z1126,Z1126⟩,⟨Z1977,(R Z6226 u74 74),Z1977,Z1977⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6974,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z375,Z4810,Z7780,Z375⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5368,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2191,(R Z6432 u118 118),Z2191,Z2191⟩,⟨Z3151,Z7142,Z3151,Z3151⟩⟩,⟨⟨Z656,Z4945,Z656,Z656⟩,⟨(R u89 Z1510 89),Z5741,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2341,Z6735,Z2341,Z2341⟩,⟨Z3373,(R Z7265 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u50 Z902 50),Z5031,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1653 96),Z6046,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),(R Z6858 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3589,Z7399,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z261,Z3872,Z7577,Z261⟩,⟨Z1165,Z5199,Z1165,Z1165⟩,⟨(R u119 Z2022 119),(R Z6268 u75 75),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2985,Z7019,Z2985,Z2985⟩⟩,⟨⟨Z472,Z4871,Z7816,Z472⟩,⟨Z1377,Z5473,Z1377,Z1377⟩,⟨Z2232,Z6490,Z2232,Z2232⟩,⟨Z3182,(R (R Z7175 u74 74) u75 75),Z3182,Z3182⟩⟩,⟨⟨Z680,Z4968,Z680,Z680⟩,⟨(R u96 Z1548 96),Z5852,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R Z6761 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3427,(R Z7295 u75 75),Z3427,Z3427⟩⟩,⟨⟨Z970,Z5059,Z970,Z970⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6096,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2674 116),(R Z6896 u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3654,Z7425,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3708,(R Z7482 u118 118),(R u65 Z118 65)⟩,⟨Z1029,Z5097,Z1029,Z1029⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6158,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R Z2758 u53 53),(R Z6925 u75 75),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z309,Z4749,Z7632,Z309⟩,⟨(R u32 Z1212 32),Z5259,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),Z6324,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3046 u115 115),(R Z7060 u75 75),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z574,Z4915,Z574,Z574⟩,⟨(R u32 Z1432 32),Z5580,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),(R Z6634 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7203 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z742,Z4994,Z742,Z742⟩,⟨(R u96 Z1600 96),Z5960,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),Z6794,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3465,(R Z7329 u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3810,Z7510,(R Z162 u3 3)⟩,⟨(R Z1093 u81 81),Z5142,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1922 u97 97),(R Z6188 u74 74),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2840,Z6952,Z2840,Z2840⟩⟩,⟨⟨Z349,Z4778,(R Z7679 u118 118),Z349⟩,⟨(R u89 Z1283 89),Z5298,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2143,Z6372,Z2143,Z2143⟩,⟨Z3108,Z7093,Z3108,Z3108⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4933,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1486,Z5696,Z1486,Z1486⟩,⟨Z2318,Z6710,Z2318,Z2318⟩,⟨Z3326,(R Z7230 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5015,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1636 32),Z6022,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2459 48),Z6821,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3524,(R Z7375 u75 75),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3859,Z7551,(R u65 Z225 65)⟩,⟨Z1138,Z5183,Z1138,Z1138⟩,⟨(R Z1998 u55 55),(R Z6236 u75 75),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2946,Z6980,Z2946,Z2946⟩⟩,⟨⟨Z380,Z4820,(R Z7790 u118 118),Z380⟩,⟨(R Z1328 u25 25),Z5380,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2202,Z6458,Z2202,Z2202⟩,⟨Z3155,Z7149,Z3155,Z3155⟩⟩,⟨⟨Z664,Z4949,Z664,Z664⟩,⟨Z1519,Z5745,Z1519,Z1519⟩,⟨Z2345,(R Z6743 u118 118),Z2345,Z2345⟩,⟨Z3384,(R Z7271 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5036,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1657 96),Z6054,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),(R Z6864 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3614,(R Z7406 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z267,Z3876,Z7602,Z267⟩,⟨(R u119 Z1178 119),Z5213,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u48 Z2035 48),(R Z6282 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2994 u114 114),Z7034,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z480 u9 9),Z4877,(R Z7826 u118 118),(R Z480 u9 9)⟩,⟨(R u89 Z1388 89),Z5486,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2239 u75 75),Z6576,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3206 u118 118),(R (R Z7181 u74 74) u75 75),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z694,Z4972,Z694,Z694⟩,⟨(R u96 Z1558 96),Z5859,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),(R Z6766 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3436,(R Z7305 u75 75),Z3436,Z3436⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5064,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1800,(R Z6104 u74 74),Z1800,Z1800⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6903 u74 74),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3665,Z7432,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7459,(R u65 Z25 65)⟩,⟨(R Z1015 u52 52),Z5069,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1817 u97 97) u115 115),Z6114,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u113 Z2724 113),(R Z6910 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z283,Z3881,Z7609,Z283⟩,⟨(R u119 Z1187 119),Z5225,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2045 48),Z6294,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,(R Z7039 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z519,Z4897,(R Z7847 u118 118),Z519⟩,⟨(R u89 Z1401 89),Z5497,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2248 48),Z6596,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3233 u55 55),(R Z7188 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z720 u74 74),Z4978,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1573 32),Z5871,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2388 112),(R Z6777 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3446,(R Z7312 u75 75),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z7493,Z141⟩,⟨Z1044,Z5107,Z1044,Z1044⟩,⟨Z1873,(R (R Z6170 u74 74) u75 75),Z1873,Z1873⟩,⟨(R u119 Z2822 119),Z6932,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z331,Z4757,Z7658,Z331⟩,⟨(R u32 Z1221 32),Z5264,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6344,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3052,Z7073,Z3052,Z3052⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4922,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1450 96),Z5603,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),Z6648,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7212 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z764,Z5000,Z764,Z764⟩,⟨(R u96 Z1605 96),Z5970,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),Z6803,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3501,(R Z7336 u75 75),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z174,Z3827,Z7536,Z174⟩,⟨Z1105,Z5147,Z1105,Z1105⟩,⟨(R Z1950 u34 34),(R Z6204 u74 74),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z6959,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z354,Z4799,Z7769,Z354⟩,⟨(R u89 Z1292 89),Z5308,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u98 Z2164 98),Z6400,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7104,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z647,Z4938,Z647,Z647⟩,⟨(R u89 Z1498 89),Z5712,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2332,Z6724,Z2332,Z2332⟩,⟨Z3335,(R Z7237 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5020,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),(R Z6034 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),Z6828,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3533,(R (R Z7389 u75 75) u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3864,Z7565,(R u65 Z233 65)⟩,⟨(R Z1146 u118 118),Z5192,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2014,(R Z6246 u75 75),Z2014,Z2014⟩,⟨Z2962,Z7007,Z2962,Z2962⟩⟩,⟨⟨Z404,Z4848,Z7800,Z404⟩,⟨(R u89 Z1338 89),Z5427,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2209,Z6468,Z2209,Z2209⟩,⟨Z3164,Z7157,Z3164,Z3164⟩⟩,⟨⟨Z669,Z4957,Z669,Z669⟩,⟨(R u32 Z1531 32),Z5802,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R Z6750 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,(R (R Z7285 u74 74) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z941,Z5049,Z941,Z941⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6074,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z6877 u118 118),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,⟨Z3619,Z7414,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3684,Z7465,(R u1 Z37 1)⟩,⟨(R u116 Z1019 116),Z5077,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u98 Z1846 98),Z6134,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 Z2747 50),(R Z6916 u74 74),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨(R Z294 u66 66),Z3886,Z7616,(R Z294 u66 66)⟩,⟨(R u119 Z1192 119),Z5242,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2058 112),Z6302,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7046 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4905,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5508,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2259 48),Z6604,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u119 Z3248 119),(R Z7194 u74 74),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z735,Z4983,Z735,Z735⟩,⟨(R u32 Z1577 32),Z5895,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2402 48),Z6784,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3452,(R Z7318 u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z155,Z3758,Z7499,Z155⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5132,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6176 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2829 119),Z6939,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z341,Z4763,Z7664,Z341⟩,⟨(R u96 Z1238 96),Z5268,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2130 u97 97),Z6356,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3077 u52 52),Z7079,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z617 u74 74),Z4926,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1457 96),Z5649,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2308,(R Z6680 u118 118),Z2308,Z2308⟩,⟨Z3319,(R Z7218 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R Z772 u75 75),Z5004,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1624,Z5994,Z1624,Z1624⟩,⟨(R u112 Z2434 112),Z6809,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3510,(R Z7362 u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z187,Z3831,(R Z7541 u118 118),Z187⟩,⟨Z1121,Z5163,Z1121,Z1121⟩,⟨(R u98 Z1963 98),(R (R Z6216 u74 74) u118 118),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6968,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z366,Z4805,Z7775,Z366⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5342,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u98 Z2179 98),Z6418,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3140,Z7137,Z3140,Z3140⟩⟩,⟨⟨Z652,Z4942,Z652,Z652⟩,⟨(R u89 Z1505 89),Z5727,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2338,(R Z6731 u74 74),Z2338,Z2338⟩,⟨Z3351,(R Z7262 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u50 Z898 50),Z5028,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1650 96),(R Z6040 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),Z6854,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3564,(R Z7396 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z244,Z3869,Z7571,Z244⟩,⟨Z1159,Z5196,Z1159,Z1159⟩,⟨(R u119 Z2019 119),(R Z6262 u75 75),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2978,Z7014,Z2978,Z2978⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4858,(R Z7810 u118 118),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1360,Z5453,Z1360,Z1360⟩,⟨Z2226,Z6484,Z2226,Z2226⟩,⟨Z3175,Z7172,Z3175,Z3175⟩⟩,⟨⟨Z677,Z4963,Z677,Z677⟩,⟨(R u32 Z1535 32),Z5834,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R Z6756 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3417,(R Z7292 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5056,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z6090,Z1770,Z1770⟩,⟨(R u116 Z2671 116),(R Z6884 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3647,Z7420,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3703,Z7472,(R u1 Z43 1)⟩,⟨(R u116 Z1025 116),Z5093,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1854 116),Z6144,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u50 Z2752 50),(R Z6920 u75 75),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨(R Z299 u66 66),Z4743,(R Z7626 u118 118),(R Z299 u66 66)⟩,⟨(R u32 Z1203 32),Z5253,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),Z6318,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,(R Z7052 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z567,Z4911,Z567,Z567⟩,⟨(R u32 Z1426 32),Z5557,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),Z6620,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,(R Z7200 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z739,Z4991,Z739,Z739⟩,⟨(R u32 Z1581 32),Z5954,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2406 48),Z6791,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3460,(R Z7324 u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z7505,Z159⟩,⟨(R Z1089 u81 81),Z5139,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1918 u97 97),(R Z6182 u74 74),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6947,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z345,Z4773,Z7670,Z345⟩,⟨(R u96 Z1245 96),Z5287,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2135 u97 97),Z6368,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u116 Z3087 116),Z7088,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z628,Z4930,Z628,Z628⟩,⟨Z1476,Z5692,Z1476,Z1476⟩,⟨Z2314,Z6703,Z2314,Z2314⟩,⟨Z3323,(R Z7224 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z777,Z5011,Z777,Z777⟩,⟨(R u32 Z1632 32),(R Z6010 u118 118),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2456 48),Z6815,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3519,(R Z7370 u75 75),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3856,(R Z7547 u118 118),(R Z191 u66 66)⟩,⟨Z1127,Z5178,Z1127,Z1127⟩,⟨Z1978,(R Z6228 u74 74),Z1978,Z1978⟩,⟨(R u113 Z2936 113),Z6975,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z377,Z4811,Z7781,Z377⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5375,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2193,Z6440,Z2193,Z2193⟩,⟨Z3152,Z7144,Z3152,Z3152⟩⟩,⟨⟨Z657,Z4946,Z657,Z657⟩,⟨(R u89 Z1511 89),Z5742,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2342,Z6739,Z2342,Z2342⟩,⟨Z3375,(R (R Z7267 u74 74) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u50 Z903 50),Z5033,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1654 96),Z6048,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),Z6860,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3595,Z7402,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z262,Z3873,Z7597,Z262⟩,⟨(R Z1173 u55 55),Z5202,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2023 119),(R (R Z6273 u75 75) u118 118),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2988,Z7020,Z2988,Z2988⟩⟩,⟨⟨Z475,Z4873,Z7817,Z475⟩,⟨Z1379,Z5476,Z1379,Z1379⟩,⟨Z2236,Z6492,Z2236,Z2236⟩,⟨Z3184,(R (R Z7176 u74 74) u75 75),Z3184,Z3184⟩⟩,⟨⟨Z688,Z4969,Z688,Z688⟩,⟨(R u96 Z1549 96),Z5855,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),(R Z6762 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3430,(R Z7299 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z979,Z5060,Z979,Z979⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6098,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6898,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3656,Z7426,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3710,Z7486,(R u65 Z126 65)⟩,⟨(R u116 Z1030 116),Z5101,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u98 Z1859 98),Z6162,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u119 Z2815 119),(R (R Z6927 u75 75) u118 118),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z310,Z4751,Z7652,Z310⟩,⟨(R u32 Z1215 32),Z5260,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),(R Z6330 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3047 u115 115),(R (R Z7063 u75 75) u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z579,Z4916,Z579,Z579⟩,⟨(R u96 Z1440 96),Z5582,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),(R Z6636 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7206 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z746,Z4995,Z746,Z746⟩,⟨(R u96 Z1601 96),(R Z5962 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),Z6797,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3467,(R Z7330 u75 75),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3816,Z7511,(R Z163 u3 3)⟩,⟨(R Z1094 u81 81),Z5143,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1923 u97 97),(R Z6198 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2864 u55 55),(R Z6954 u118 118),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z350,Z4779,(R Z7680 u118 118),Z350⟩,⟨(R u89 Z1284 89),Z5303,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2146,Z6376,Z2146,Z2146⟩,⟨Z3109,Z7094,Z3109,Z3109⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4934,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1488 u25 25),Z5697,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2319,Z6712,Z2319,Z2319⟩,⟨Z3327,(R Z7231 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5016,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),Z6024,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),Z6822,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3525,(R Z7376 u75 75),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3860,(R Z7558 u118 118),(R u65 Z226 65)⟩,⟨Z1142,Z5184,Z1142,Z1142⟩,⟨(R Z2002 u55 55),(R Z6238 u75 75),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u50 Z2957 50),Z6981,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z382,Z4821,Z7794,Z382⟩,⟨(R Z1329 u25 25),Z5391,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2203,Z6460,Z2203,Z2203⟩,⟨Z3156,Z7151,Z3156,Z3156⟩⟩,⟨⟨Z665,Z4950,Z665,Z665⟩,⟨(R u32 Z1520 32),Z5746,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2346,Z6745,Z2346,Z2346⟩,⟨Z3385,(R (R Z7273 u74 74) u118 118),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5042,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1658 96),Z6056,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),Z6866,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3615,Z7408,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3877,Z7603,(R Z268 u5 5)⟩,⟨Z1180,Z5214,Z1180,Z1180⟩,⟨(R u48 Z2038 48),(R Z6286 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2996 u114 114),Z7035,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z481 u9 9),Z4878,Z7830,(R Z481 u9 9)⟩,⟨(R u89 Z1390 89),Z5487,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2240 u75 75),(R Z6582 u118 118),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3207,(R (R (R Z7183 u74 74) u75 75) u118 118),Z3207,Z3207⟩⟩,⟨⟨Z695,Z4973,Z695,Z695⟩,⟨(R u96 Z1559 96),Z5862,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),(R Z6770 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3437,(R Z7306 u75 75),Z3437,Z3437⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5065,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1809,(R Z6106 u75 75),Z1809,Z1809⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6904 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3666,Z7453,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3675,Z7460,(R u65 Z28 65)⟩,⟨Z1016,Z5070,Z1016,Z1016⟩,⟨Z1818,Z6116,Z1818,Z1818⟩,⟨(R u113 Z2725 113),(R (R Z6912 u74 74) u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z287,Z3883,Z7611,Z287⟩,⟨Z1188,Z5230,Z1188,Z1188⟩,⟨(R u48 Z2047 48),Z6296,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3009,(R Z7040 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z522,Z4900,(R Z7848 u118 118),Z522⟩,⟨Z1404,Z5498,Z1404,Z1404⟩,⟨(R u48 Z2249 48),Z6598,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3234,(R Z7189 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z721,Z4979,Z721,Z721⟩,⟨(R u32 Z1574 32),Z5872,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2389 112),Z6779,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3447,(R Z7313 u75 75),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z152,Z3735,Z7494,Z152⟩,⟨(R (R Z1063 u5 5) u17 17),Z5110,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6172 u74 74) u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u119 Z2823 119),Z6933,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z332,Z4759,Z7659,Z332⟩,⟨(R u96 Z1229 96),Z5265,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6346,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3055,Z7074,Z3055,Z3055⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4923,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1451 96),Z5624,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,Z6650,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7213 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z765,Z5001,Z765,Z765⟩,⟨(R u96 Z1606 96),Z5974,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),Z6804,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3503,(R (R Z7338 u75 75) u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z176,Z3828,Z7537,Z176⟩,⟨Z1114,Z5152,Z1114,Z1114⟩,⟨(R u98 Z1951 98),(R Z6206 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2921 113),Z6962,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z359,Z4801,(R Z7771 u118 118),Z359⟩,⟨(R u89 Z1293 89),Z5309,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u98 Z2167 98),Z6402,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7105,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z648,Z4939,Z648,Z648⟩,⟨Z1500,Z5720,Z1500,Z1500⟩,⟨Z2333,(R Z6726 u118 118),Z2333,Z2333⟩,⟨Z3337,(R Z7257 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z883,Z5021,Z883,Z883⟩,⟨(R u96 Z1647 96),(R Z6035 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),Z6848,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3539,(R (R Z7390 u75 75) u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3866,Z7566,(R u65 Z237 65)⟩,⟨(R Z1147 u118 118),Z5193,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u119 Z2015 119),(R Z6248 u75 75),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u50 Z2964 50),Z7009,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z405,Z4850,Z7801,Z405⟩,⟨(R u89 Z1340 89),Z5429,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2210,(R Z6474 u118 118),Z2210,Z2210⟩,⟨Z3166,(R Z7164 u118 118),Z3166,Z3166⟩⟩,⟨⟨Z670,Z4958,Z670,Z670⟩,⟨(R u32 Z1532 32),Z5813,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R Z6751 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,(R (R Z7286 u74 74) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5050,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6076,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6881,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3620,Z7415,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3697,Z7466,(R u1 Z38 1)⟩,⟨Z1021,Z5078,Z1021,Z1021⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6136,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z2748,(R Z6917 u75 75),Z2748,Z2748⟩⟩,⟨⟨(R Z295 u66 66),Z4733,Z7617,(R Z295 u66 66)⟩,⟨(R u119 Z1193 119),Z5243,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2061 112),Z6304,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3026,(R (R Z7048 u74 74) u118 118),Z3026,Z3026⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4906,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5537,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2260 48),(R Z6610 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u119 Z3254 119),(R Z7195 u74 74),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z736,Z4985,Z736,Z736⟩,⟨(R u32 Z1578 32),Z5919,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),Z6785,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3454,(R Z7319 u75 75),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z156,Z3759,Z7500,Z156⟩,⟨Z1070,Z5133,Z1070,Z1070⟩,⟨Z1899,(R Z6178 u74 74),Z1899,Z1899⟩,⟨(R u119 Z2833 119),Z6944,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z342,Z4766,Z7665,Z342⟩,⟨(R u96 Z1241 96),Z5272,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2131 u97 97),Z6365,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3078 u52 52),Z7081,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z618,Z4927,Z618,Z618⟩,⟨(R u96 Z1458 96),Z5652,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2311,(R Z6684 u118 118),Z2311,Z2311⟩,⟨Z3320,(R Z7219 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R Z773 u75 75),Z5006,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1627 32),Z5996,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2435 112),Z6810,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3512,(R (R Z7365 u75 75) u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3832,Z7543,(R Z188 u66 66)⟩,⟨Z1122,Z5164,Z1122,Z1122⟩,⟨(R u98 Z1968 98),(R Z6222 u74 74),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2930 113),Z6970,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z372,Z4807,(R Z7777 u118 118),Z372⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5353,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2185 u74 74),Z6422,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3146,Z7138,Z3146,Z3146⟩⟩,⟨⟨Z653,Z4943,Z653,Z653⟩,⟨Z1506,Z5733,Z1506,Z1506⟩,⟨Z2339,Z6733,Z2339,Z2339⟩,⟨Z3352,(R Z7263 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u50 Z899 50),Z5029,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1651 96),Z6042,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),Z6855,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3566,(R Z7397 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z247,Z3870,(R Z7573 u118 118),Z247⟩,⟨Z1160,Z5197,Z1160,Z1160⟩,⟨(R u119 Z2020 119),(R Z6264 u75 75),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2979,Z7015,Z2979,Z2979⟩⟩,⟨⟨Z470,Z4868,(R Z7811 u118 118),Z470⟩,⟨Z1368,Z5455,Z1368,Z1368⟩,⟨Z2227,Z6486,Z2227,Z2227⟩,⟨Z3176,(R (R Z7173 u74 74) u75 75),Z3176,Z3176⟩⟩,⟨⟨Z678,Z4966,Z678,Z678⟩,⟨(R u96 Z1546 96),Z5837,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R Z6757 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3424,(R Z7293 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z967,Z5057,Z967,Z967⟩,⟨(R (R Z1787 u3 3) u33 33),Z6092,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 Z2672 116),Z6887,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3649,Z7421,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3704,(R Z7480 u118 118),(R u65 Z115 65)⟩,⟨Z1027,Z5094,Z1027,Z1027⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6150 u118 118),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u50 Z2753 50),(R Z6923 u75 75),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z300,Z4745,Z7630,Z300⟩,⟨(R u32 Z1209 32),Z5256,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),Z6320,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3041,(R Z7054 u75 75),Z3041,Z3041⟩⟩,⟨⟨Z568,Z4912,Z568,Z568⟩,⟨(R u32 Z1430 32),Z5561,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),Z6622,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,(R Z7201 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z740,Z4992,Z740,Z740⟩,⟨(R u32 Z1582 32),Z5956,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),Z6792,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3462,(R Z7325 u75 75),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z160,Z3763,(R Z7507 u118 118),Z160⟩,⟨(R Z1090 u81 81),Z5140,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1919 u97 97),(R Z6184 u74 74),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6950,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z347,Z4775,Z7671,Z347⟩,⟨(R u96 Z1247 96),Z5290,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,Z6370,Z2136,Z2136⟩,⟨Z3101,(R Z7090 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z634,Z4931,Z634,Z634⟩,⟨Z1481,Z5693,Z1481,Z1481⟩,⟨Z2315,Z6706,Z2315,Z2315⟩,⟨Z3324,(R Z7226 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5013,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1633 32),(R Z6012 u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2457 48),Z6817,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3521,(R (R Z7372 u75 75) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3857,Z7549,(R Z193 u66 66)⟩,⟨Z1129,Z5181,Z1129,Z1129⟩,⟨Z1988,(R Z6230 u74 74),Z1988,Z1988⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6977 u118 118),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z378,Z4812,(R Z7788 u118 118),Z378⟩,⟨Z1307,Z5376,Z1307,Z1307⟩,⟨Z2198,Z6446,Z2198,Z2198⟩,⟨Z3153,Z7145,Z3153,Z3153⟩⟩,⟨⟨Z658,Z4947,Z658,Z658⟩,⟨Z1512,Z5743,Z1512,Z1512⟩,⟨Z2343,Z6740,Z2343,Z2343⟩,⟨Z3378,(R Z7269 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R Z904 u17 17),Z5034,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1655 96),Z6050,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),Z6861,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3596,Z7403,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z263,Z3874,Z7598,Z263⟩,⟨(R Z1174 u55 55),Z5203,(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨Z2025,(R (R Z6274 u75 75) u118 118),Z2025,Z2025⟩,⟨Z2991,Z7021,Z2991,Z2991⟩⟩,⟨⟨Z476,Z4874,(R Z7824 u118 118),Z476⟩,⟨Z1380,Z5480,Z1380,Z1380⟩,⟨(R Z2237 u75 75),Z6570,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3191,(R (R Z7179 u74 74) u75 75),Z3191,Z3191⟩⟩,⟨⟨Z692,Z4970,Z692,Z692⟩,⟨(R u96 Z1556 96),Z5856,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),(R Z6763 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3433,(R (R Z7302 u75 75) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R Z983 u81 81),Z5062,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1796,Z6100,Z1796,Z1796⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z6901 u74 74) u75 75),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3660,Z7427,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3716,Z7488,(R u65 Z127 65)⟩,⟨(R u116 Z1031 116),Z5103,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6164,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u119 Z2816 119),(R Z6929 u75 75),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z320,Z4753,Z7653,Z320⟩,⟨(R u32 Z1216 32),Z5261,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,(R Z6332 u118 118),Z2083,Z2083⟩,⟨(R Z3049 u115 115),(R Z7065 u75 75),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z588,Z4919,Z588,Z588⟩,⟨(R u96 Z1444 96),Z5583,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),Z6641,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7207 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z747,Z4996,Z747,Z747⟩,⟨(R u96 Z1602 96),(R Z5964 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),Z6798,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3495,(R Z7331 u75 75),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3817,Z7531,(R Z164 u3 3)⟩,⟨Z1095,Z5144,Z1095,Z1095⟩,⟨Z1924,(R Z6200 u74 74),Z1924,Z1924⟩,⟨(R (R Z2865 u52 52) u55 55),Z6956,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z351,Z4782,(R Z7681 u118 118),Z351⟩,⟨(R u89 Z1286 89),Z5304,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R Z2158 u34 34),(R Z6384 u118 118),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3115,Z7098,Z3115,Z3115⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4935,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1489 u25 25),Z5704,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2326,(R Z6715 u75 75),Z2326,Z2326⟩,⟨Z3328,(R (R Z7233 u74 74) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5017,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z6026,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2463 48),(R Z6824 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3528,(R (R Z7378 u75 75) u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3861,(R Z7559 u118 118),(R u65 Z227 65)⟩,⟨(R Z1143 u118 118),Z5185,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2007,(R Z6240 u75 75),Z2007,Z2007⟩,⟨Z2958,Z7001,Z2958,Z2958⟩⟩,⟨⟨Z383,Z4840,Z7795,Z383⟩,⟨Z1333,Z5414,Z1333,Z1333⟩,⟨Z2204,Z6462,Z2204,Z2204⟩,⟨Z3157,(R Z7153 u118 118),Z3157,Z3157⟩⟩,⟨⟨Z666,Z4951,Z666,Z666⟩,⟨(R u32 Z1522 32),Z5749,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2347,Z6747,Z2347,Z2347⟩,⟨Z3392,(R Z7275 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5044,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1749 98),Z6066,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2485 112),Z6868,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3616,Z7409,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3878,Z7604,(R Z270 u5 5)⟩,⟨(R u119 Z1181 119),Z5216,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2039 48),(R Z6288 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2998 u114 114),Z7036,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z483 u9 9),Z4887,Z7831,(R Z483 u9 9)⟩,⟨Z1395,Z5494,Z1395,Z1395⟩,⟨(R Z2241 u75 75),(R Z6584 u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3208 u118 118),(R (R Z7185 u74 74) u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z697,Z4974,Z697,Z697⟩,⟨(R u96 Z1560 96),Z5864,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),(R Z6771 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3439,(R Z7307 u75 75),Z3439,Z3439⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5066,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6108 u75 75),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6905 u74 74),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3668,Z7454,Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34824 ok34824)
