import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s27401 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 5829873768000938803216) (lf 1106053) (lf 1106053)) (node (lf 103915460059277) (lf 17248583748) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439662223) (lf 909835981346619414) (lf 122609439662223) (lf 122609439662223)) (lf 16175145137)) (node (node (lf 112710479093899) (lf 7379517376979811090472) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322458773) (lf 7748515293456293724172) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 135250937036836) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69827377979451)) (node (node (lf 954862087519248516) (lf 9298276015816687157320) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819325087) (lf 93468018163726) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 137450362978346) (lf 8389369885) (lf 8389369885)) (lf 3178789)) (node (node (lf 99517413531813) (lf 1125988427059118094) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 9224137730163476873236) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 134155988795496) (lf 7986798663) (lf 7986798663)) (lf 3514795))) (node (node (node (lf 1171591) (lf 7895981161854204739600) (lf 1171591) (lf 1171591)) (node (lf 105015105904807) (lf 1157552661676752978) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448465) (lf 1108000964973576214) (lf 14027448465) (lf 14027448465)) (lf 136905641205941)) (node (node (lf 43432789811215) (lf 7600977387255553949740) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639157) (lf 9224317869750525509644) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 9076680881059448520742) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609606975676)) (node (node (lf 14564139161) (lf 9372026969911710318676) (lf 14564139161) (lf 14564139161)) (node (lf 2105533) (lf 8560199055398266290190) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 115461874925636) (lf 17114587355) (lf 17114587355)) (lf 3195179)) (node (node (lf 100617059377319) (lf 1157560354097512468) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829174317131) (lf 8560199058696801173524) (lf 58829174317131) (lf 58829174317131)) (lf 66527500755017) (lf 3482023))) (node (node (node (lf 13490266245) (lf 7526983234382605828120) (lf 13490266245) (lf 13490266245)) (node (lf 7583703057) (lf 5460875833932270125068) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 7748398213060121411620) (lf 120410953392339) (lf 120410953392339)) (lf 113038991888536552793096246)) (node (node (lf 7600770206283894702214) (lf 9372080992216517935150) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819325099) (lf 9002677718788222386190) (lf 12819325099) (lf 12819325099)) (node (lf 16711885015) (lf 135251071254566) (lf 16711885015) (lf 16711885015)) (lf 2105597)) (node (node (lf 51129237020685) (lf 1157503178955145228) (lf 51129237020685) (lf 51129237020685)) (node (lf 178126521466949) (lf 137448483930126) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810649) (lf 8560235114981610897478) (lf 1810649) (lf 1810649)) (lf 3195205)) (node (node (lf 101716168335525) (lf 909817295487451172) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336231399437) (lf 9224470996535902896148) (lf 42336231399437) (lf 42336231399437)) (lf 8855486620552901755048) (lf 3473785))) (node (node (node (lf 11476787339) (lf 7600842270470639566876) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 882782497342144524) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 9076689887159191650340) (lf 134704738771155) (lf 134704738771155)) (lf 113643749955258445950812216)) (node (node (lf 679957) (lf 9372062982216054931510) (lf 679957) (lf 679957)) (node (lf 12685107373) (lf 7453223274187839537166) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 7748542331546732412970) (lf 122610245066955) (lf 122610245066955)) (lf 3211535)) (node (node (lf 14966579343) (lf 1157516373229092878) (lf 14966579343) (lf 14966579343)) (node (lf 118211393167559) (lf 7305649324896429572116) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 9076843030437243453514) (lf 1876163) (lf 1876163)) (lf 3195211)) (node (node (lf 1342130966965354539) (lf 1157559255793827878) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1695823) (lf 891806189405683734) (lf 1695823) (lf 1695823)) (lf 16175161519) (lf 963877534184423468)))) (node (node (node (node (lf 1597579) (lf 7526974222785304559632) (lf 1597579) (lf 1597579)) (node (lf 846773498580123812) (lf 1157540566243360838) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465229) (lf 1098987168514752534) (lf 5436465229) (lf 5436465229)) (lf 8255348851)) (node (node (lf 112711552868493) (lf 9371765736944066543656) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639143) (lf 7748524300655548481548) (lf 12416639143) (lf 12416639143)) (node (lf 48934106488855) (lf 9224480012531250675748) (lf 48934106488855) (lf 48934106488855)) (lf 69827243499579)) (node (node (lf 30238650343447) (lf 9371909871923351961676) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 7748515294555805351950) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 7453376426261984362564) (lf 14832853149) (lf 14832853149)) (lf 3326245)) (node (node (lf 99517413499013) (lf 765700457271476244) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906183) (lf 8560172037099036901396) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 137455329034356) (lf 16577798375) (lf 16577798375)) (lf 3228003))) (node (node (node (lf 13355835527) (lf 7527091316375616405520) (lf 13355835527) (lf 13355835527)) (node (lf 12819226795) (lf 1157560358258262098) (lf 12819226795) (lf 12819226795)) (node (lf 16174948553) (lf 1126027458379579414) (lf 16174948553) (lf 16174948553)) (lf 134705544077493)) (node (node (lf 1216014783430770703) (lf 9371864818334892130348) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622761) (lf 134149814779916) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 9076689888258703278118) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69827243728991)) (node (node (lf 14698143901) (lf 9372026971011221946454) (lf 14698143901) (lf 14698143901)) (node (lf 1450145) (lf 9224281842053018107918) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 127556503011396) (lf 14967038111) (lf 14967038111)) (lf 3391789)) (node (node (lf 1035927981531660455) (lf 141298653020182) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1486246157188956235) (lf 9224281845351552991252) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 66527500509225) (lf 3195253))) (node (node (node (lf 13490266265) (lf 9371765728147973521432) (lf 13490266265) (lf 13490266265)) (node (lf 16174686383) (lf 8559928838321111941132) (lf 16174686383) (lf 16174686383)) (node (lf 119861130453186) (lf 9076563786369625047076) (lf 119861130453186) (lf 119861130453186)) (lf 136905775308983)) (node (node (lf 1187857) (lf 9372080995515052818484) (lf 1187857) (lf 1187857)) (node (lf 16845856939) (lf 747675606019391502) (lf 16845856939) (lf 16845856939)) (node (lf 14564368537) (lf 7748515309948968140842) (lf 14564368537) (lf 14564368537)) (lf 3219847)) (node (node (lf 85837127663781805736230924) (lf 882794047046451212) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377247941) (lf 765693303332192276) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777873) (lf 134153707094086) (lf 1777873) (lf 1777873)) (lf 3342661)) (node (node (lf 128104984289447) (lf 17248321572) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249052440094493409292) (lf 891802890870751254) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1925227) (lf 3244411))) (node (node (node (lf 13624500363) (lf 9371900838335818137628) (lf 13624500363) (lf 13624500363)) (node (lf 11363716799950966136852) (lf 1044912086343401484) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510330785941) (lf 111061680865316) (lf 121510330785941) (lf 121510330785941)) (lf 136905775456473)) (node (node (lf 29139004497941) (lf 9372026955618059157562) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 9076536752677232869390) (lf 12685058205) (lf 12685058205)) (node (lf 16846151899) (lf 9076707904856236048426) (lf 16846151899) (lf 16846151899)) (lf 3440913)) (node (node (lf 270365) (lf 909815644944941070) (lf 270365) (lf 270365)) (node (lf 8486430125394151096454) (lf 9076536755975767752724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128658297356482) (lf 137452510462026) (lf 128658297356482) (lf 128658297356482)) (lf 3391821)) (node (node (lf 1053944579064430763) (lf 1157533967294447658) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912858300615) (lf 11408850966) (lf 114912858300615) (lf 114912858300615)) (lf 1144046262452797646) (lf 1144026468625399884)))) (node (node (node (node (lf 1351813) (lf 6346391609265000529936) (lf 1351813) (lf 1351813)) (node (lf 25841409253391) (lf 1157560357452955718) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965261) (lf 1044946171204288534) (lf 7583965261) (lf 7583965261)) (lf 8255332435)) (node (node (lf 6346382602072256233604) (lf 9298239969427482083368) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16577454263) (lf 111060070252556) (lf 16577454263) (lf 16577454263)) (node (lf 65426781003799) (lf 8560054953404329705510) (lf 65426781003799) (lf 65426781003799)) (lf 139105067032763)) (node (node (lf 5838725143) (lf 9298239989218691383372) (lf 5838725143) (lf 5838725143)) (node (lf 96718788214909369626001440) (lf 9076680867865308987406) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 9076689904751377694788) (lf 14832738461) (lf 14832738461)) (lf 3260711)) (node (node (lf 1026915284316102788) (lf 1157533965818052628) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14027399365) (lf 9224254823753788719124) (lf 14027399365) (lf 14027399365)) (lf 1892551) (lf 3178857))) (node (node (node (lf 13490069639) (lf 9150503874056812068880) (lf 13490069639) (lf 13490069639)) (node (lf 7010555477762724118670) (lf 1157559260223012968) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 63227757764691) (lf 1108019656671526934) (lf 63227757764691) (lf 63227757764691)) (lf 1117027413064843444)) (node (node (lf 113809185431687) (lf 9372080991117006307372) (lf 113809185431687) (lf 113809185431687)) (node (lf 16711622809) (lf 9224479999337111142412) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568621101254) (lf 9002920926362240368678) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 17114783935)) (node (node (lf 14698373279) (lf 9372026973210245202010) (lf 14698373279) (lf 14698373279)) (node (lf 1614019) (lf 9076743918260092289038) (lf 1614019) (lf 1614019)) (node (lf 761937) (lf 135253084520516) (lf 761937) (lf 761937)) (lf 3359035)) (node (node (lf 1384489) (lf 141301337702422) (lf 1384489) (lf 1384489)) (node (lf 129207314784459) (lf 9076743921558627172372) (lf 129207314784459) (lf 129207314784459)) (lf 132506789388489) (lf 3211639))) (node (node (node (lf 900812294652477572) (lf 9372080980121890029592) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 11879653521) (lf 7453151215494289850380) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158293) (lf 107763145932836) (lf 64327135158293) (lf 64327135158293)) (lf 1144050661371723958)) (node (node (lf 9731956877) (lf 9371864823832450269238) (lf 9731956877) (lf 9731956877)) (node (lf 8389107771) (lf 909805195020648462) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 9224254835848416624682) (lf 1794139) (lf 1794139)) (lf 3416479)) (node (node (lf 14832345229) (lf 17248124940) (lf 14832345229) (lf 14832345229)) (node (lf 8412634141899923931268) (lf 945837291111366676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1712289) (lf 9224471024023693590598) (lf 1712289) (lf 1712289)) (lf 3260743)) (node (node (lf 11879653541) (lf 765703206922960934) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 11006148630) (lf 112713566560397) (lf 112713566560397)) (lf 2056427) (lf 3416479))) (node (node (node (lf 42334217707533) (lf 7527091324072197799966) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443187381) (lf 7453223273088327909388) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771141) (lf 8560235096289913225252) (lf 134704738771141) (lf 134704738771141)) (lf 9445854497302812360920)) (node (node (lf 99516339658901) (lf 9150548940839411433544) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091037) (lf 7748380186566983991310) (lf 16980091037) (lf 16980091037)) (node (lf 16846119115) (lf 9002956957358282653738) (lf 16846119115) (lf 16846119115)) (lf 3408153)) (node (node (lf 1319069) (lf 1157552657113350158) (lf 1319069) (lf 1319069)) (node (lf 44535120453701) (lf 91269397528596) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 127557442535506) (lf 16443547845) (lf 16443547845)) (lf 3277139)) (node (node (lf 1417261) (lf 17248370730) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 891820483057057814) (lf 114912858267791) (lf 114912858267791)) (lf 1144046262184165550) (lf 1144046259834699888)))) (node (node (node (node (lf 13221601413) (lf 6420241635954756255760) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 17248632906) (lf 11879702699) (lf 11879702699)) (node (lf 7583965201) (lf 1126010965704917014) (lf 7583965201) (lf 7583965201)) (lf 66528305913909)) (node (node (lf 7527046286980775231620) (lf 9372080988917983051816) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639541) (lf 8560235083095773691916) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 7453367402570055188518) (lf 65426780905495) (lf 65426780905495)) (lf 1135045110511911098)) (node (node (lf 10330573028833030774806) (lf 9372081008709192351820) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2105535) (lf 9002902898769591320590) (lf 2105535) (lf 2105535)) (node (lf 6376054863) (lf 111063828348996) (lf 6376054863) (lf 6376054863)) (lf 3424553)) (node (node (lf 30239724216359) (lf 1157552657516003348) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143177) (lf 9002902902068126203924) (lf 15638143177) (lf 15638143177)) (lf 15503777959) (lf 3375473))) (node (node (node (lf 11342585989) (lf 5829873772398985314328) (lf 11342585989) (lf 11342585989)) (node (lf 3288702993) (lf 17248993398) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 91270471270436) (lf 6107619411) (lf 6107619411)) (lf 69827109511223)) (node (node (lf 96217938911367) (lf 9150548926545760272430) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685107371) (lf 7305577264003856629774) (lf 12685107371) (lf 12685107371)) (node (lf 8120901705) (lf 115459861659686) (lf 8120901705) (lf 8120901705)) (lf 1056893)) (node (node (lf 119859250970780) (lf 9372081028500401651824) (lf 119859250970780) (lf 119859250970780)) (node (lf 1613893) (lf 9076842997451894620174) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 9224480030123436720196) (lf 1827033) (lf 1827033)) (lf 3506497)) (node (node (lf 10920724719606218145828) (lf 141303619682326) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8634058123378647646346) (lf 134150351650836) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 128108474212521) (lf 3375481))) (node (node (node (lf 1155211) (lf 7895918118056491204636) (lf 1155211) (lf 1155211)) (node (lf 12483739828) (lf 9002677717688710758412) (lf 12483739828) (lf 12483739828)) (node (lf 51132995510293) (lf 7748524313849688014884) (lf 51132995510293) (lf 51132995510293)) (lf 2039929)) (node (node (lf 114910844559501) (lf 9371909859828724056118) (lf 114910844559501) (lf 114910844559501)) (node (lf 4094009373) (lf 1098956382188781582) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 108863060230186) (lf 138003542139091) (lf 138003542139091)) (lf 3547567)) (node (node (lf 34636696838159) (lf 88520215674894) (lf 34636696838159) (lf 34636696838159)) (node (lf 47834058006599) (lf 1107966880112623636) (lf 47834058006599) (lf 47834058006599)) (node (lf 942187) (lf 9076743951245441122378) (lf 942187) (lf 942187)) (lf 3457353)) (node (node (lf 8560118009301034123428) (lf 945847192018108454) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990906280989769924) (lf 909818389160312854) (lf 990906280989769924) (lf 990906280989769924)) (lf 16846250155) (lf 3383707))) (node (node (node (lf 1207006484530167821) (lf 9372026940224896368670) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12148056213) (lf 7231889365801174908940) (lf 12148056213) (lf 12148056213)) (node (lf 134704470204565) (lf 127554355527716) (lf 134704470204565) (lf 134704470204565)) (lf 2056315)) (node (node (lf 810733705035423876) (lf 9298140907827865796680) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4228243487) (lf 7231889366900686536718) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 9003056036550084984874) (lf 6241820749) (lf 6241820749)) (lf 3391773)) (node (node (lf 29140078370853) (lf 17248141326) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098593321030) (lf 8560054943508725055508) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1892455) (lf 134154512400466) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 97318390292645) (lf 945863684692525124) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 13153894422) (lf 14966972619) (lf 14966972619)) (lf 1657395039200477232) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 1138821) (lf 6346382602065745772560) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 1157559257807093828) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893165199) (lf 945864778902454294) (lf 13893165199) (lf 13893165199)) (lf 16174948529)) (node (node (lf 112711552835723) (lf 7896026211044618059816) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 107761535320076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 137449960325156) (lf 1761367) (lf 1761367)) (lf 68727732068443)) (node (node (lf 2080579607) (lf 9372062992111659581512) (lf 2080579607) (lf 2080579607)) (node (lf 17114325179) (lf 9076563774274997141518) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 9076897056040585953322) (lf 14832853205) (lf 14832853205)) (lf 3195173)) (node (node (lf 99517145063557) (lf 141297176461332) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512069) (lf 7305793440084505690132) (lf 13490512069) (lf 13490512069)) (node (lf 7986798631) (lf 135255500439656) (lf 7986798631) (lf 7986798631)) (lf 3539297))) (node (node (node (lf 1368199) (lf 9150359758868735950864) (lf 1368199) (lf 1368199)) (node (lf 96218744414351) (lf 14094180434) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 1126015363751493654) (lf 14027432137) (lf 14027432137)) (lf 136905641074869)) (node (node (lf 43433863553039) (lf 8855355984270085161004) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639145) (lf 127552744914956) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 7748524314949199642662) (lf 122609976631495) (lf 122609976631495)) (lf 1153060609606779068)) (node (node (lf 972878685320454292) (lf 9372081013107238862932) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1515697) (lf 111060204470286) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 9002956971651933814852) (lf 14967070879) (lf 14967070879)) (lf 3244331)) (node (node (lf 96218610196615) (lf 141298250317846) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979623499) (lf 111060607123476) (lf 58829979623499) (lf 58829979623499)) (lf 66528037642313) (lf 3506545))) (node (node (node (lf 11342651537) (lf 6420241640352802766872) (lf 11342651537) (lf 11342651537)) (node (lf 11879702701) (lf 6272532573176966791180) (lf 11879702701) (lf 11879702701)) (node (lf 981902380739748034) (lf 8560054952304818077732) (lf 981902380739748034) (lf 981902380739748034)) (lf 113039213249465437307715638)) (node (node (lf 7600842263877932630150) (lf 9371765743541136310324) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564859) (lf 9076464695083194810382) (lf 1564859) (lf 1564859)) (node (lf 14564384921) (lf 137450094542886) (lf 14564384921) (lf 14564384921)) (lf 2105593)) (node (node (lf 51131384569877) (lf 725160913262510092) (lf 51131384569877) (lf 51131384569877)) (node (lf 117111747322053) (lf 9076897040647423164430) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 115462009143366) (lf 1810641) (lf 1810641)) (lf 3227973)) (node (node (lf 11342766245) (lf 1157536165915082788) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 9224480003735157653524) (lf 44535388872717) (lf 44535388872717)) (lf 9150634525732254580904) (lf 3506553))) (node (node (node (lf 13624270987) (lf 9371765730346996776988) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299813) (lf 891789696731103244) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311307530389) (lf 9224263839749136498724) (lf 119311307530389) (lf 119311307530389)) (lf 113643749955258445145505848)) (node (node (lf 679959) (lf 9372080996614564446262) (lf 679959) (lf 679959)) (node (lf 12685107357) (lf 8560027918612425900046) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 8560199070791429079082) (lf 138003676356819) (lf 138003676356819)) (lf 3244303)) (node (node (lf 999903581619609742) (lf 1157518572252381198) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 113812943986823) (lf 7748371182666264117268) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 9224416983027188301898) (lf 1925351) (lf 1925351)) (lf 3244363)) (node (node (lf 1342130966965370923) (lf 1157560355305472038) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 44535523139655) (lf 909820588183601174) (lf 44535523139655) (lf 44535523139655)) (lf 16174932143) (lf 963877534318641198)))) (node (node (node (node (lf 106661890015364) (lf 7600761199080276983824) (lf 106661890015364) (lf 106661890015364)) (node (lf 846773498580123788) (lf 1157552660871446598) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7583965263) (lf 1107994367903711254) (lf 7583965263) (lf 7583965263)) (lf 7852679251)) (node (node (lf 112710479093893) (lf 9371846801737359360040) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577405111) (lf 108861046964236) (lf 16577405111) (lf 16577405111)) (node (lf 52232641470487) (lf 7305676356389798494246) (lf 52232641470487) (lf 52232641470487)) (lf 114248065300118170422165562)) (node (node (lf 47830836387863) (lf 8855419052257054507084) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226783) (lf 8560172033800502018062) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 7748524331441874059332) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 125906229502117) (lf 1157518572655034388) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270279) (lf 107762072190996) (lf 14564270279) (lf 14564270279)) (node (lf 15638257863) (lf 137455463252086) (lf 15638257863) (lf 15638257863)) (lf 3260771))) (node (node (node (lf 13356032135) (lf 9371765723749927010320) (lf 13356032135) (lf 13356032135)) (node (lf 11745452175) (lf 1126015366369067090) (lf 11745452175) (lf 11745452175)) (node (lf 14027399313) (lf 16375513110) (lf 14027399313) (lf 14027399313)) (lf 1135043461982748884)) (node (node (lf 96216999387275) (lf 9371900847131911159852) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622745) (lf 135249326424076) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962176198) (lf 7748542329347709157414) (lf 999917878962176198) (lf 999917878962176198)) (lf 14093889002893308837950)) (node (node (lf 12550643851) (lf 9372081014206750490710) (lf 12550643851) (lf 12550643851)) (node (lf 2105521) (lf 8560235084195285319694) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 9076843027138708570180) (lf 17114587343) (lf 17114587343)) (lf 3359023)) (node (node (lf 1035923583082487942) (lf 141300532297750) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1486246157188972619) (lf 8560235087493820203028) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 13282196222757367775272) (lf 3277173))) (node (node (node (lf 756688309946728580) (lf 7896125281440327368728) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 11879686313) (lf 78074720927756) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 9224137738959569895460) (lf 1744981) (lf 1744981)) (lf 140204310192311)) (node (node (lf 82209907429036952849072140) (lf 8855337975369133785142) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2056379) (lf 765690004797308942) (lf 2056379) (lf 2056379)) (node (lf 16711885001) (lf 107763548586026) (lf 16711885001) (lf 16711885001)) (lf 3252619)) (node (node (lf 10537312397) (lf 945844441829752844) (lf 10537312397) (lf 10537312397)) (node (lf 117111747289221) (lf 882786895388655636) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105561) (lf 135253218738246) (lf 2105561) (lf 2105561)) (lf 3162439)) (node (node (lf 12416524455) (lf 1157559255659610148) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082885) (lf 909817289648668694) (lf 114912724082885) (lf 114912724082885)) (lf 8255266891) (lf 3277179))) (node (node (node (lf 1155085) (lf 9372026939125384740892) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 9395421196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319301) (lf 9002920925262728740900) (lf 134704470319301) (lf 134704470319301)) (lf 136905775456441)) (node (node (lf 46731190542357) (lf 9371864833728054919240) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091061) (lf 9224110705267177717774) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 9224281857446180896810) (lf 138003407855819) (lf 138003407855819)) (lf 3457297)) (node (node (lf 270361) (lf 909805198712061966) (lf 270361) (lf 270361)) (node (lf 8486466154191170060422) (lf 7231871355800711905300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 9076897073632771997770) (lf 16443580645) (lf 16443580645)) (lf 3490125)) (node (node (lf 1053937981860438154) (lf 909820594022334506) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027448523) (lf 1098971775351734294) (lf 14027448523) (lf 14027448523)) (lf 1144046262452797614) (lf 1080980471888609364)))) (node (node (node (node (lf 1613957) (lf 7526983229984559317008) (lf 1613957) (lf 1613957)) (node (lf 11142112670088899674126) (lf 1157540566511796298) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 5436448785) (lf 13556596758) (lf 5436448785) (lf 5436448785)) (lf 2007157)) (node (node (lf 7526974222789667537028) (lf 9372026945722454507560) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16577388711) (lf 9002920912068589207564) (lf 16577388711) (lf 16577388711)) (node (lf 65427317907527) (lf 93469628776486) (lf 65427317907527) (lf 65427317907527)) (lf 140204578660539)) (node (node (lf 5838921751) (lf 9372026965513663807564) (lf 5838921751) (lf 5838921751)) (node (lf 1564861) (lf 7748524301755060109326) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 9224263857341322543172) (lf 16980353181) (lf 16980353181)) (lf 3309863)) (node (node (lf 1026919682362613892) (lf 909815645347594260) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564270277) (lf 7748524305053594992660) (lf 14564270277) (lf 14564270277)) (lf 1892519) (lf 3211625))) (node (node (node (lf 11342651527) (lf 9371864802941729341456) (lf 11342651527) (lf 11342651527)) (node (lf 3288719377) (lf 1157560359734657128) (lf 3288719377) (lf 3288719377)) (node (lf 5839167571) (lf 1126034055449444374) (lf 5839167571) (lf 5839167571)) (lf 1135041811574325428)) (node (node (lf 113810124972175) (lf 7896026214343152943150) (lf 113810124972175) (lf 113810124972175)) (node (lf 1531963) (lf 666610811652964366) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 9076707902657212792870) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445881521099733975230)) (node (node (lf 14698373259) (lf 9298276025712291807322) (lf 14698373259) (lf 14698373259)) (node (lf 1630403) (lf 9224317870850037137422) (lf 1630403) (lf 1630403)) (node (lf 729169) (lf 137452107808836) (lf 729169) (lf 729169)) (lf 3506491)) (node (node (lf 26940786663461) (lf 141302814277654) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456770) (lf 9224317874148572020756) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 132506789388457) (lf 3252619))) (node (node (node (lf 900812294652559494) (lf 6346391615862070296604) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 16174686377) (lf 7748299120674179547148) (lf 16174686377) (lf 16174686377)) (node (lf 64327403610181) (lf 9076680879959936892964) (lf 64327403610181) (lf 64327403610181)) (lf 1144050661371592886)) (node (node (lf 97316511015053) (lf 9371900852629469298742) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074925) (lf 945833992576483342) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195851) (lf 7453376411968333201450) (lf 67626341195851) (lf 67626341195851)) (lf 3449251)) (node (node (lf 14832607389) (lf 1157559254048997388) (lf 14832607389) (lf 14832607389)) (node (lf 8412670170696942895236) (lf 1044916484389912596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445732885817342951584) (lf 9224480031222948347974) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293511)) (node (node (lf 128104984289445) (lf 1157518573862993958) (lf 128104984289445) (lf 128104984289445)) (node (lf 121509793849485) (lf 1125990074983677974) (lf 121509793849485) (lf 121509793849485)) (lf 1925323) (lf 3441021))) (node (node (node (lf 42334217805837) (lf 7600977379558972555294) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685058213) (lf 7748371178268217606156) (lf 12685058213) (lf 12685058213)) (node (lf 119311307415701) (lf 115459727441956) (lf 119311307415701) (lf 119311307415701)) (lf 9445854497302812229816)) (node (node (lf 117108525703317) (lf 9371909869724328706120) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228341791) (lf 8560036925811680657422) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675210) (lf 9076743933653255077930) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424537)) (node (node (lf 1319065) (lf 9529729038) (lf 1319065) (lf 1319065)) (node (lf 48933166964805) (lf 7231889370199221420052) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 9003056058540317540434) (lf 16443547813) (lf 16443547813)) (lf 3293523)) (node (node (lf 24741897609229) (lf 1157559256062263338) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448463) (lf 909834881834975254) (lf 14027448463) (lf 14027448463)) (lf 1144042963649282222) (lf 1135043458626453624)))) (node (node (node (node (lf 11074183301) (lf 6715389541134645952528) (lf 11074183301) (lf 11074183301)) (node (lf 97318524477583) (lf 1157560357721391178) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 1044950569250865174) (lf 14027448525) (lf 14027448525)) (lf 13724936103172250681428)) (node (node (lf 7527046286980976582788) (lf 7527055302971760164908) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825541145) (lf 115458116829196) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151126) (lf 7748515307749944885286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1144052309766652090)) (node (node (lf 10330573028833030774804) (lf 9372026966613175435342) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1548473) (lf 9076689875064563744782) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 9002920942854914785348) (lf 8523604047) (lf 8523604047)) (lf 3457321)) (node (node (lf 1324114368627277863) (lf 10805739540) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 8560262142083443769540) (lf 9076689878363098628116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1908841) (lf 3408241))) (node (node (node (lf 13490069637) (lf 6346382606463792283672) (lf 13490069637) (lf 13490069637)) (node (lf 7583703085) (lf 17249026170) (lf 7583703085) (lf 7583703085)) (node (lf 7718232147) (lf 7231889378995314442276) (lf 7718232147) (lf 7718232147)) (lf 66528440148023)) (node (node (lf 113810124955783) (lf 9371909855430677545006) (lf 113810124955783) (lf 113810124955783)) (node (lf 1548475) (lf 7748299121773691174926) (lf 1548475) (lf 1548475)) (node (lf 8120901657) (lf 127554489745446) (lf 8120901657) (lf 8120901657)) (lf 1056889)) (node (node (lf 119859250954378) (lf 9372081032898448162936) (lf 119859250954378) (lf 119859250954378)) (node (lf 46734412161093) (lf 9224416950041839468558) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 8560199086184591867974) (lf 1827025) (lf 1827025)) (lf 3522881)) (node (node (lf 10920940896786848227366) (lf 141303753916438) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8634058124478159274122) (lf 135249863294996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132506789159081) (lf 3408249))) (node (node (node (lf 11476770955) (lf 7600833263271384809500) (lf 11476770955) (lf 11476770955)) (node (lf 1491124) (lf 9224038646573628030988) (lf 1491124) (lf 1491124)) (node (lf 64327672045589) (lf 8560181053094384680996) (lf 64327672045589) (lf 64327672045589)) (lf 66528440393833)) (node (node (lf 14027202705) (lf 9150666024534118629430) (lf 14027202705) (lf 14027202705)) (node (lf 8389107757) (lf 1107963581577740302) (lf 8389107757) (lf 8389107757)) (node (lf 14832853203) (lf 9002902914162754109482) (lf 14832853203) (lf 14832853203)) (lf 3383707)) (node (node (lf 52228882882575) (lf 141296773808142) (lf 52228882882575) (lf 52228882882575)) (node (lf 1468229558850879559) (lf 1125981278890541076) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 194621209395302) (lf 9224317903835385970762) (lf 194621209395302) (lf 194621209395302)) (lf 3490121)) (node (node (lf 1400875) (lf 1157540564095877158) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 11140382742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15772246187) (lf 3506559))) (node (node (node (lf 86321394720907) (lf 9372080983420424912926) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443154597) (lf 7748398199865981878284) (lf 16443154597) (lf 16443154597)) (node (lf 9003002018649834406084) (lf 9076843009546522525732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69827377979507)) (node (node (lf 954848893111279748) (lf 9371927884122838220872) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8523341871) (lf 7305676343195658960910) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 9076843012845057409066) (lf 6241820701) (lf 6241820701)) (lf 3473693)) (node (node (lf 160531650773029) (lf 1098966829294845966) (lf 160531650773029) (lf 160531650773029)) (node (lf 12101532535098593321028) (lf 93468420816916) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7986815079) (lf 135254024044626) (lf 7986815079) (lf 7986815079)) (lf 3440993)) (node (node (lf 97318390292621) (lf 1157540566109143108) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439694991) (lf 1098986069003108374) (lf 122609439694991) (lf 122609439694991)) (lf 13577380161131920359472) (lf 6346364587667236257808))))) (node (node (node (node (node (lf 1138823) (lf 6420169578360718196752) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 1157560357318737988) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972559) (lf 1044943972181000214) (lf 14966972559) (lf 14966972559)) (lf 1153054011328954544)) (node (node (lf 95118293082253) (lf 8855256902879259574312) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 9076680866765797359628) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 9076897052742051069988) (lf 48934106587159) (lf 48934106587159)) (lf 68727731871803)) (node (node (lf 3691192343) (lf 9372081006510169096264) (lf 3691192343) (lf 3691192343)) (node (lf 12819292335) (lf 9224137726864941989902) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 9224471008630530801706) (lf 14832853197) (lf 14832853197)) (lf 3227941)) (node (node (lf 125906229469349) (lf 747686058761961492) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035271) (lf 7453367392674450538516) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 137454523727976) (lf 6912794663) (lf 6912794663)) (lf 3162467))) (node (node (node (lf 1630343) (lf 9371720687753653223440) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 17248698450) (lf 11745452199) (lf 11745452199)) (node (lf 16174948557) (lf 15570108438) (lf 16174948557) (lf 16174948557)) (lf 139104664461493)) (node (node (lf 43433863667727) (lf 9150503889449974857772) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639129) (lf 9076842996352382992396) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 8560181054193896308774) (lf 135804653068499) (lf 135804653068499)) (lf 1153060609204125884)) (node (node (lf 10671595659) (lf 9150666042126304673878) (lf 10671595659) (lf 10671595659)) (node (lf 1515681) (lf 9002920913168100835342) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 9076743947946906239044) (lf 14967038159) (lf 14967038159)) (lf 3309867)) (node (node (lf 100617059360903) (lf 141298384551958) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519692063703115) (lf 9002920916466635718676) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 66528037642281) (lf 3539313))) (node (node (node (lf 13490135185) (lf 7527046284777389129752) (lf 13490135185) (lf 13490135185)) (node (lf 11879702697) (lf 7453124193896525578252) (lf 11879702697) (lf 11879702697)) (node (lf 117661972979906) (lf 93469494558756) (lf 117661972979906) (lf 117661972979906)) (lf 140204444672215)) (node (node (lf 7600842271574581174410) (lf 9371864822732938641460) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16845889723) (lf 9224038647673139658766) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 7305793452179133595690) (lf 14564368585) (lf 14564368585)) (lf 2105585)) (node (node (lf 10478164998020239958036) (lf 738678858970333196) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 117111478853765) (lf 9224470993237368012814) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105565) (lf 127556637229126) (lf 2105565) (lf 2105565)) (lf 3260741)) (node (node (lf 128104447402149) (lf 945846092506480676) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132458639373) (lf 765702099425329174) (lf 51132458639373) (lf 51132458639373)) (lf 9150666052579047833768) (lf 3187075))) (node (node (node (lf 1400971) (lf 7600977378459460927516) (lf 1400971) (lf 1400971)) (node (lf 64324987297813) (lf 909804095509020684) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785989) (lf 7748542328248197529636) (lf 121510330785989) (lf 121510330785989)) (lf 113643749955257345633878072)) (node (node (lf 1220629) (lf 9371864826031473524794) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 90169483231246) (lf 16980091067) (lf 16980091067)) (node (lf 14967070931) (lf 111062083518506) (lf 14967070931) (lf 14967070931)) (lf 3293455)) (node (node (lf 1318945) (lf 1157533965415399438) (lf 1318945) (lf 1318945)) (node (lf 118211393151111) (lf 8560027921910960783380) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 134153975529546) (lf 1892547) (lf 1892547)) (lf 3293515)) (node (node (lf 102816082665643) (lf 1157562554328760358) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 945849385739436054) (lf 43435743043599) (lf 43435743043599)) (lf 17114685647) (lf 1144021519950659638)))) (node (node (node (node (lf 1155205) (lf 7895909104260166680592) (lf 1155205) (lf 1155205)) (node (lf 846773498580074636) (lf 17248600134) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465169) (lf 1126008766681628694) (lf 5436465169) (lf 5436465169)) (lf 8255365235)) (node (node (lf 112711552835717) (lf 9298077839840896450600) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669479) (lf 9002902897670079692812) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 7453250308979743342630) (lf 65426781003847) (lf 65426781003847)) (lf 114248139087094465260372026)) (node (node (lf 47832447000599) (lf 9150566957436944203852) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 107761669537806) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 108864805060676) (lf 16980353237) (lf 16980353237)) (lf 3211559)) (node (node (lf 810742502202318980) (lf 882794047583322132) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15638012103) (lf 9002893894868871446548) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 9224480056511715786868) (lf 15638257831) (lf 15638257831)) (lf 3309923))) (node (node (node (lf 10268844167) (lf 7600977371862391160848) (lf 10268844167) (lf 10268844167)) (node (lf 12819226791) (lf 1157562557281550418) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 16509747222) (lf 16174948497) (lf 16174948497)) (lf 1135043461982748852)) (node (node (lf 87420906365063) (lf 9372026947921477763116) (lf 87420906365063) (lf 87420906365063)) (node (lf 16711622837) (lf 137448349712396) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101266) (lf 8560199068592405823526) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 17114816759)) (node (node (lf 14698373277) (lf 9150666044325327929434) (lf 14698373277) (lf 14698373277)) (node (lf 2105505) (lf 115458251046926) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 9224416979728653418564) (lf 14966972575) (lf 14966972575)) (lf 3391797)) (node (node (lf 1035927981128999046) (lf 111061479538710) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 120410416455883) (lf 115458653700116) (lf 120410416455883) (lf 120410416455883)) (lf 136904835915977) (lf 3309941))) (node (node (node (lf 900803498022584452) (lf 9371864807339775852568) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 11879686289) (lf 666609712141336588) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158341) (lf 7453367401470543560740) (lf 64327135158341) (lf 64327135158341)) (lf 135805189939383)) (node (node (lf 10035389090458612408334) (lf 9150485880549023481910) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16845856939) (lf 882783596853772302) (lf 16845856939) (lf 16845856939)) (node (lf 14564270233) (lf 9002893906963499352106) (lf 14564270233) (lf 14564270233)) (lf 3318163)) (node (node (lf 12684861589) (lf 1157552656979132428) (lf 12684861589) (lf 12684861589)) (node (lf 8412670172896167502018) (lf 891794094777614356) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1777825) (lf 137452242026566) (lf 1777825) (lf 1777825)) (lf 3211591)) (node (node (lf 128105521160359) (lf 1125990077601628196) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082829) (lf 945846087204503574) (lf 114912724082829) (lf 114912724082829)) (lf 8255266859) (lf 3309947))) (node (node (node (lf 24740957921293) (lf 9372080982320913285148) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622757) (lf 1098955282677153804) (lf 12416622757) (lf 12416622757)) (node (lf 117112149942421) (lf 9076707901557701165092) (lf 117112149942421) (lf 117112149942421)) (lf 136905641238745)) (node (node (lf 46732801155093) (lf 8855365006862502707272) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992669) (lf 7305658328797149446158) (lf 12684992669) (lf 12684992669)) (node (lf 14698569931) (lf 8560235099588448108586) (lf 14698569931) (lf 14698569931)) (lf 3490065)) (node (node (lf 270353) (lf 945844441963970574) (lf 270353) (lf 270353)) (node (lf 8486466157489704943750) (lf 7453232284685629177876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241477) (lf 9224471026222716846154) (lf 15638241477) (lf 15638241477)) (lf 3457359)) (node (node (lf 1053944578930204810) (lf 945849391041364010) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912858300559) (lf 1107978974740693014) (lf 114912858300559) (lf 114912858300559)) (lf 1080992568866095278) (lf 981902379597906006)))) (node (node (node (node (lf 10000375941) (lf 7895918111459421437968) (lf 10000375941) (lf 10000375941)) (node (lf 97318524510375) (lf 1157552661139882058) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965257) (lf 1098989367538040854) (lf 7583965257) (lf 7583965257)) (lf 68727597867093)) (node (node (lf 7527046280383705464964) (lf 9298275998224501112872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802505322663) (lf 9076707888363561631756) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 9076563787469136674854) (lf 52232641372183) (lf 52232641372183)) (lf 1144052860663447770)) (node (node (lf 1253401) (lf 9298276018015710412876) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 8560181040999756775438) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 7748542345840383574084) (lf 6376087631) (lf 6376087631)) (lf 3326247)) (node (node (lf 1026919682631049348) (lf 945844442366623764) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15638012101) (lf 8560181044298291658772) (lf 15638012101) (lf 15638012101)) (lf 16577781959) (lf 3309929))) (node (node (node (lf 13490135175) (lf 9372026932528314974224) (lf 13490135175) (lf 13490135175)) (node (lf 7583703087) (lf 1157562558757945448) (lf 7583703087) (lf 7583703087)) (node (lf 6107603027) (lf 1126035154961088534) (lf 6107603027) (lf 6107603027)) (lf 2023543)) (node (node (lf 113811198713999) (lf 9150404811357684154414) (lf 113811198713999) (lf 113811198713999)) (node (lf 1414164371881812010) (lf 6272559595874242691086) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 8120901719) (lf 9224281855247157641254) (lf 8120901719) (lf 8120901719)) (lf 2105473)) (node (node (lf 102265185861770) (lf 9298276037806919712880) (lf 102265185861770) (lf 102265185861770)) (node (lf 1663171) (lf 127552879132686) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 9076897070334237114436) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375425)) (node (node (lf 31338833174565) (lf 1318934) (lf 31338833174565) (lf 31338833174565)) (node (lf 8043708269824413548682) (lf 127553281785876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 136904835899593) (lf 3277175))) (node (node (node (lf 900812294652559492) (lf 7526983236581629083676) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 16174686353) (lf 8559955859918876213260) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 9224254832549881741348) (lf 48933972254741) (lf 48933972254741)) (lf 1117028512710705334)) (node (node (lf 14026940559) (lf 8855401025763917086774) (lf 14026940559) (lf 14026940559)) (node (lf 4094074909) (lf 1044913185855029262) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 7748524317148222898218) (lf 67626072694859) (lf 67626072694859)) (lf 3482023)) (node (node (lf 121506572181645) (lf 725160913396727822) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670172895966150788) (lf 9932292116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876647) (lf 115462277578826) (lf 876647) (lf 876647)) (lf 3342663)) (node (node (lf 15637749925) (lf 909818394999078950) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 765703198936973334) (lf 114912724033677) (lf 114912724033677)) (lf 1925291) (lf 3506557))) (node (node (node (lf 1206988891270283277) (lf 7896125284738862252062) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12685058197) (lf 90169349013516) (lf 12685058197) (lf 12685058197)) (node (lf 134704738771093) (lf 9076743930354720194596) (lf 134704738771093) (lf 134704738771093)) (lf 9445854497302006923448)) (node (node (lf 117110136316053) (lf 8855419050058031251528) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309023) (lf 91268994875406) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 9224317886243199926314) (lf 6241869901) (lf 6241869901)) (lf 3473689)) (node (node (lf 1319057) (lf 10805690382) (lf 1319057) (lf 1319057)) (node (lf 57729259987013) (lf 7453250299084138692628) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 9076843034835289964626) (lf 15369543845) (lf 15369543845)) (lf 3424599)) (node (node (lf 90671650296583557193433100) (lf 1157560355573907498) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893198023) (lf 945863679390810134) (lf 13893198023) (lf 13893198023)) (lf 1657395039200673872) (lf 1144052856904466556)))) (node (node (node (node (lf 13221666949) (lf 7527046280379342618640) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 1126010968322555978) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 14093533206) (lf 14027448521) (lf 14027448521)) (lf 13724918087124272185396)) (node (node (lf 1171471) (lf 7379508371979579588652) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 9002956940865608237068) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 8560172046994641551398) (lf 119311441748167) (lf 119311441748167)) (lf 68727732084797)) (node (node (lf 12416393365) (lf 9372081009808703979598) (lf 12416393365) (lf 12416393365)) (node (lf 1548465) (lf 9224263827654508593166) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 9224281871739832057924) (lf 14967070935) (lf 14967070935)) (lf 3522857)) (node (node (lf 1324114369164148775) (lf 17248190484) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1663051) (lf 9224263830953043476500) (lf 1663051) (lf 1663051)) (lf 66528037642343) (lf 3441009))) (node (node (node (lf 11342651525) (lf 7526974227183351070744) (lf 11342651525) (lf 11342651525)) (node (lf 3288670225) (lf 1157562559563251828) (lf 3288670225) (lf 3288670225)) (node (lf 7718264915) (lf 7305676355290286866468) (lf 7718264915) (lf 7718264915)) (lf 69826975031351)) (node (node (lf 113811198697607) (lf 9372026949020989390894) (lf 113811198697607) (lf 113811198697607)) (node (lf 16845873339) (lf 8559955861018387841038) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 9076843010646034153510) (lf 14564384981) (lf 14564384981)) (lf 1056881)) (node (node (lf 119859250970762) (lf 141302814277665) (lf 119859250970762) (lf 119859250970762)) (node (lf 178125984563269) (lf 134149948997646) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105567) (lf 111063962566726) (lf 2105567) (lf 2105567)) (lf 3547567)) (node (node (lf 10920940896786848227364) (lf 1157518573728776228) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1679437) (lf 137448886583316) (lf 1679437) (lf 1679437)) (lf 9150666052579048063176) (lf 3424633))) (node (node (node (lf 13624254603) (lf 9371720694350722990108) (lf 13624254603) (lf 13624254603)) (node (lf 1523892) (lf 738667307118805004) (lf 1523892) (lf 1523892)) (node (lf 64327135043605) (lf 108862657576996) (lf 64327135043605) (lf 64327135043605)) (lf 66528440393785)) (node (node (lf 7674638256168252850316) (lf 9298239977124063477814) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107741) (lf 1125977980355657742) (lf 8389107741) (lf 8389107741)) (node (lf 14832853195) (lf 9076689890457726533674) (lf 14832853195) (lf 14832853195)) (lf 3178765)) (node (node (lf 10551960982613844549654) (lf 738678859104550926) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1468229559387750471) (lf 6272631656766815633428) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1892581) (lf 127556905664586) (lf 1892581) (lf 1892581)) (lf 3539273)) (node (node (lf 32438747504683) (lf 1157552658723962918) (lf 32438747504683) (lf 32438747504683)) (node (lf 990906280989769868) (lf 1125991174495322134) (lf 990906280989769868) (lf 990906280989769868)) (lf 17114734827) (lf 954870333050617872))) (node (node (node (lf 95117487743115) (lf 9371720700947792756776) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443154581) (lf 93467883945996) (lf 16443154581) (lf 16443154581)) (node (lf 8117540287063797563540) (lf 9224416962136467374116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 69827377979499)) (node (node (lf 954862087519273109) (lf 9298239987019668127816) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819325111) (lf 7453250295785603809294) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 134151828045866) (lf 8389369933) (lf 8389369933)) (lf 3490077)) (node (node (lf 160532187643941) (lf 1157559254183215118) (lf 160532187643941) (lf 160532187643941)) (node (lf 114912455614661) (lf 9002776801278559600660) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 137453047332946) (lf 7047274567) (lf 7047274567)) (lf 3473761)) (node (node (lf 103915460059301) (lf 1157552660737228868) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197967) (lf 1107993268392067094) (lf 13893197967) (lf 13893197967)) (lf 13577380161131920359472) (lf 7526956208386795044880))))) (node (node (node (node (node (lf 1597575) (lf 6715317483540607893520) (lf 1597575) (lf 1597575)) (node (lf 6936768500368374268044) (lf 1157536168196784198) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 13288128534) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7986913395)) (node (node (lf 112710479126669) (lf 9150404808059149271080) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633159703) (lf 9224254819355742208012) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 9224471005331995918372) (lf 65426915254343) (lf 65426915254343)) (lf 69827243696219)) (node (node (lf 5838675991) (lf 9371900864724097204300) (lf 5838675991) (lf 5838675991)) (node (lf 12819292319) (lf 7453367389375915655182) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 9224480015829785559082) (lf 16980353243) (lf 16980353243)) (lf 3309861)) (node (node (lf 125905424130181) (lf 1157516373631746068) (lf 125905424130181) (lf 125905424130181)) (node (lf 14027399367) (lf 7748515297854340235284) (lf 14027399367) (lf 14027399367)) (node (lf 1908967) (lf 135256305746036) (lf 1908967) (lf 1908967)) (lf 3195235))) (node (node (node (lf 11208351879) (lf 7527055287578597376016) (lf 11208351879) (lf 11208351879)) (node (lf 105015105904783) (lf 1157559258746617938) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 1108013059601661974) (lf 14027432081) (lf 14027432081)) (lf 139104664330421)) (node (node (lf 1216014783430656015) (lf 9298077842039919706156) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622839) (lf 9224416948942327840780) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 108862791794726) (lf 135804116164807) (lf 135804116164807)) (lf 2089087)) (node (node (lf 12550660253) (lf 9298239994716249522262) (lf 12550660253) (lf 12550660253)) (node (lf 2105529) (lf 9076707889463073259534) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 9224317900536851087428) (lf 17114587351) (lf 17114587351)) (lf 3326251)) (node (node (lf 819750800968704134) (lf 93469293232150) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1486246156383649867) (lf 9076707892761608142868) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 62129453998121) (lf 3178869))) (node (node (node (lf 13490266257) (lf 7527091320773662916632) (lf 13490266257) (lf 13490266257)) (node (lf 11879702673) (lf 7748272099076415275020) (lf 11879702673) (lf 11879702673)) (node (lf 119860996235458) (lf 9002776810074652622884) (lf 119860996235458) (lf 119860996235458)) (lf 136905775440055)) (node (node (lf 7600842271574581174406) (lf 9372026952319524274228) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1532075) (lf 738668406630432782) (lf 1532075) (lf 1532075)) (node (lf 16711885013) (lf 7453367404769078444074) (lf 16711885013) (lf 16711885013)) (lf 3187075)) (node (node (lf 10478164998020239958028) (lf 765700456734605324) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 125907571875973) (lf 9224480000436622770190) (lf 125907571875973) (lf 125907571875973)) (node (lf 1810593) (lf 9076843028238220197958) (lf 1810593) (lf 1810593)) (lf 3293509)) (node (node (lf 11879653543) (lf 1157552658589745188) (lf 11879653543) (lf 11879653543)) (node (lf 12249052440094493458444) (lf 882795691481792534) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 9150666052578913616040) (lf 3219847))) (node (node (node (lf 1663115) (lf 9371864809538799108124) (lf 1663115) (lf 1663115)) (node (lf 11363716799950966136868) (lf 945832893064855564) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134705007206611) (lf 8560199067492894195748) (lf 134705007206611) (lf 134705007206611)) (lf 136905775554793)) (node (node (lf 5704491029) (lf 9298239979323086733370) (lf 5704491029) (lf 5704491029)) (node (lf 12685058221) (lf 9002749776382260445198) (lf 12685058221) (lf 12685058221)) (node (lf 14967070923) (lf 9002920928561263624234) (lf 14967070923) (lf 14967070923)) (lf 3408145)) (node (node (lf 270367) (lf 909805195020738574) (lf 270367) (lf 270367)) (node (lf 8486466157489772093634) (lf 90169885884436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925315) (lf 135253487173706) (lf 1925315) (lf 1925315)) (lf 3342667)) (node (node (lf 837765199746654346) (lf 882798996258062378) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12322848423588720623630) (lf 1044928579017981974) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 17114456239) (lf 963877535123947578)))) (node (node (node (node (lf 1220741) (lf 9371648630159615164432) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 1157559257941311558) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 945866977925742614) (lf 5436448841) (lf 5436448841)) (lf 7986896979)) (node (node (lf 112711552966797) (lf 9371864816135868874792) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819292327) (lf 9224263826554996965388) (lf 12819292327) (lf 12819292327)) (node (lf 47834326425623) (lf 7748398214159633039398) (lf 47834326425623) (lf 47834326425623)) (lf 139105067163835)) (node (node (lf 3691241495) (lf 9298140910026889052236) (lf 3691241495) (lf 3691241495)) (node (lf 17114325151) (lf 9002893891570336563214) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 9002902928456405270596) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 1026919682631073957) (lf 1157532866306408468) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128107132035269) (lf 9076680871163843870740) (lf 128107132035269) (lf 128107132035269)) (lf 2023655) (lf 3342691))) (node (node (node (lf 11342585991) (lf 7896125277042280857616) (lf 11342585991) (lf 11342585991)) (node (lf 11745419407) (lf 17248878696) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 16778215446) (lf 1728595) (lf 1728595)) (lf 1135043461982617780)) (node (node (lf 96216999387271) (lf 9298276000423524368428) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622825) (lf 9224470992137856385036) (lf 16711622825) (lf 16711622825)) (node (lf 1108004270019068102) (lf 111061815083046) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17114816735)) (node (node (lf 12550660235) (lf 9298239996915272777818) (lf 12550660235) (lf 12550660235)) (node (lf 9445588753034933305504) (lf 9002956941965119864846) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 134153572876356) (lf 17114587295) (lf 17114587295)) (lf 3424565)) (node (node (lf 1035927981531652230) (lf 115459526115350) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813212455051) (lf 9002956945263654748180) (lf 113813212455051) (lf 113813212455051)) (lf 136905372803301) (lf 3162487))) (node (node (node (lf 900812294115606660) (lf 9372026936926361485336) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 16174686381) (lf 7231790286609372577804) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 7748515306650433257508) (lf 46734814781461) (lf 46734814781461)) (lf 1144050661371723990)) (node (node (lf 10035389090458612408332) (lf 9371846809433940754486) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4094124077) (lf 891790796242731022) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 9076680883258471776298) (lf 16711884953) (lf 16711884953)) (lf 3350935)) (node (node (lf 12684861581) (lf 10805673996) (lf 12684861581) (lf 12684861581)) (node (lf 7822338331541218279556) (lf 909808493555531796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105553) (lf 9076897071433748742214) (lf 2105553) (lf 2105553)) (lf 3227975)) (node (node (lf 15637749927) (lf 1157562554194542628) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849541) (lf 1044925280483049494) (lf 121509793849541) (lf 121509793849541)) (lf 7181262891) (lf 3391869))) (node (node (node (lf 42333143965709) (lf 7527046288075924013086) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622741) (lf 1125976880844029964) (lf 12416622741) (lf 12416622741)) (node (lf 134704470319253) (lf 9224281854147646013476) (lf 134704470319253) (lf 134704470319253)) (lf 136905641238713)) (node (node (lf 46732801187861) (lf 8855401035659521736776) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 7453232281387094294542) (lf 16980091053) (lf 16980091053)) (node (lf 16846119123) (lf 115460130095146) (lf 16846119123) (lf 16846119123)) (lf 3522833)) (node (node (lf 1319071) (lf 945833995731091470) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 7748380189865518874644) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 9224480033421971603530) (lf 15638241445) (lf 15638241445)) (lf 3195219)) (node (node (lf 1053944579064422538) (lf 1157552658992398378) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14027448519) (lf 1125993373518610454) (lf 14027448519) (lf 14027448519)) (lf 1144046262452601006) (lf 1080981571400237142)))) (node (node (node (node (lf 11074117765) (lf 7527028265980833103888) (lf 11074117765) (lf 11074117765)) (node (lf 97318524510351) (lf 13557309514) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436416017) (lf 1107996566926999574) (lf 5436416017) (lf 5436416017)) (lf 68727597867061)) (node (node (lf 7527046286980976582794) (lf 9372062974519473537064) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1107989974287311014) (lf 9224281840953506480140) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65427317907479) (lf 9224137740059081523238) (lf 65427317907479) (lf 65427317907479)) (lf 1144052860663447738)) (node (node (lf 84628054252200188107210772) (lf 9372062994310682837068) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564833) (lf 108861181181966) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 8560199085085080240196) (lf 6376087583) (lf 6376087583)) (lf 3408169)) (node (node (lf 1368103) (lf 1157540562887917588) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 108861583835156) (lf 15638077641) (lf 15638077641)) (lf 16577781927) (lf 3285391))) (node (node (node (lf 13490266247) (lf 9372080975723843518480) (lf 13490266247) (lf 13490266247)) (node (lf 3288703017) (lf 17248977012) (lf 3288703017) (lf 3288703017)) (node (lf 7718215763) (lf 7305658340891777351716) (lf 7718215763) (lf 7718215763)) (lf 69827109511255)) (node (node (lf 113811198697611) (lf 8855401021365870575662) (lf 113811198697611) (lf 113811198697611)) (node (lf 1414197357364871227) (lf 7231790287708884205582) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8120901717) (lf 8560235097389424853030) (lf 8120901717) (lf 8120901717)) (lf 1056895)) (node (node (lf 119857371906186) (lf 9372063014101892137072) (lf 119857371906186) (lf 119857371906186)) (node (lf 1728707) (lf 9003056021156922195982) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 9224471022924181962820) (lf 1827037) (lf 1827037)) (lf 3408193)) (node (node (lf 57727112241189) (lf 2105366) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634004080183119200394) (lf 9224416953340374351892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136904835899561) (lf 3309943))) (node (node (node (lf 9597722763) (lf 7600770212876601507868) (lf 9597722763) (lf 9597722763)) (node (lf 12550856885) (lf 81373255860236) (lf 12550856885) (lf 12550856885)) (node (lf 64327672045637) (lf 7453376408669798318116) (lf 64327672045637) (lf 64327672045637)) (lf 1144050110474928310)) (node (node (lf 11879456909) (lf 9150548930943806783542) (lf 11879456909) (lf 11879456909)) (node (lf 8389107765) (lf 9529638926) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 8560181056392919564330) (lf 121510733439179) (lf 121510733439179)) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 1157506477624295438) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 1098959680723664916) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 9002956974950468698186) (lf 942183) (lf 942183)) (lf 3424585)) (node (node (lf 15637815465) (lf 1157536166049300518) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 882796790993436694) (lf 121509793800333) (lf 121509793800333)) (lf 16846250187) (lf 3359103))) (node (node (node (lf 1207006484530069517) (lf 9371864810638310735902) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16443220149) (lf 91268860657676) (lf 16443220149) (lf 16443220149)) (node (lf 121510330671253) (lf 9224317882944665042980) (lf 121510330671253) (lf 121510330671253)) (lf 9445854496202495295672)) (node (node (lf 117110136348821) (lf 9150566955237920948296) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341879) (lf 9076545759876487626766) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 127554758180906) (lf 6241869853) (lf 6241869853)) (lf 3490073)) (node (node (lf 1351717) (lf 9530515470) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 7748398204264028389396) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099005867796758692) (lf 9224416987425234813010) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3318163)) (node (node (lf 11068316686594672459788) (lf 1125993376136511530) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 113813078204559) (lf 1044942872669356054) (lf 113813078204559) (lf 113813078204559)) (lf 1657395039200673840) (lf 5756068777307456864272)))) (node (node (node (node (lf 13221798021) (lf 7600833256674315042832) (lf 13221798021) (lf 13221798021)) (node (lf 11879702671) (lf 1157562556744679498) (lf 11879702671) (lf 11879702671)) (node (lf 16174948559) (lf 1098993765584617494) (lf 16174948559) (lf 16174948559)) (lf 13724936101522781667380)) (node (node (lf 25840603766799) (lf 9371765739143089799212) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639513) (lf 9076743917160580661260) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415315) (lf 107763280150566) (lf 135804250415315) (lf 135804250415315)) (lf 14020102025498824769596)) (node (node (lf 14563877013) (lf 9150548947436481200212) (lf 14563877013) (lf 14563877013)) (node (lf 1548449) (lf 7748542316153569624078) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 8560235113882099269700) (lf 14967070927) (lf 14967070927)) (lf 3162411)) (node (node (lf 1324114369164197927) (lf 1157559254585868308) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 50033081294923) (lf 7748542319452104507412) (lf 50033081294923) (lf 50033081294923)) (lf 62129454243913) (lf 3457393))) (node (node (node (lf 13490135173) (lf 7895909108658213191704) (lf 13490135173) (lf 13490135173)) (node (lf 7583703081) (lf 1157562559697469558) (lf 7583703081) (lf 7583703081)) (node (lf 12470512453668972429395) (lf 7453250307880231714852) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 113039213253971786519593014)) (node (node (lf 6420178585566483398790) (lf 9372062977818008420398) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 138001394393259) (lf 81373390077966) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384969) (lf 134151559610406) (lf 14564384969) (lf 14564384969)) (lf 2105599)) (node (node (lf 1286173) (lf 2105377) (lf 1286173) (lf 1286173)) (node (lf 178126521434181) (lf 135249460641806) (lf 178126521434181) (lf 178126521434181)) (node (lf 1826977) (lf 9076707920249398837318) (lf 1826977) (lf 1826977)) (lf 3178821)) (node (node (lf 97318121824421) (lf 882795697723179044) (lf 97318121824421) (lf 97318121824421)) (node (lf 51132458688581) (lf 9076897043945958047764) (lf 51132458688581) (lf 51132458688581)) (lf 9150666052579048063144) (lf 3449251))) (node (node (node (lf 1171595) (lf 7527055294175667142684) (lf 1171595) (lf 1171595)) (node (lf 1523894) (lf 765688905285681164) (lf 1523894) (lf 1523894)) (node (lf 119311307530437) (lf 9002902910864219226148) (lf 119311307530437) (lf 119311307530437)) (lf 113643749955258445950943288)) (node (node (lf 188437) (lf 9372026953419035902006) (lf 188437) (lf 188437)) (node (lf 12685107381) (lf 6272631653468280750094) (lf 12685107381) (lf 12685107381)) (node (lf 16846135515) (lf 9224263843047671382058) (lf 16846135515) (lf 16846135515)) (lf 3293453)) (node (node (lf 12819095695) (lf 1157515273717448718) (lf 12819095695) (lf 12819095695)) (node (lf 1468229559387799623) (lf 7231862348601457147924) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1925349) (lf 9003056054142271029322) (lf 1925349) (lf 1925349)) (lf 3162443)) (node (node (lf 1342130966160048171) (lf 17248337958) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 990906280989720716) (lf 882798990016725014) (lf 990906280989720716) (lf 990906280989720716)) (lf 16175161551) (lf 963877532305375248))) (node (node (node (lf 112709673787531) (lf 9371756729744811786280) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915996881045) (lf 9076563773175485513740) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 134151425392676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69827377979483)) (node (node (lf 954862087250813060) (lf 9372026963314640552008) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819325103) (lf 8560054940210190172174) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 135251339690026) (lf 6241755165) (lf 6241755165)) (lf 3490079)) (node (node (lf 160532187676709) (lf 1157560353694859278) (lf 160532187676709) (lf 160532187676709)) (node (lf 119310502125765) (lf 9076563777573532024852) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 9224480037820018114642) (lf 7047274535) (lf 7047274535)) (lf 3490145)) (node (node (lf 95119232770189) (lf 13154656324) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1126007667169984534) (lf 14966972615) (lf 14966972615)) (lf 16175145169) (lf 7895891089861657165840))))))
set_option maxRecDepth 524288 in
private def p27401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x218c14c88d29d2b1f9435f86c311c21b0447186171d2e230a746c1d503211f3e3f286bf0d8a237c36188e10102233c2d184b9082a1b0447186b50a960cb419386131d2a15ac3168e8d113e08ec16d85fd0f361e7436886d30f9e1ef434f86650a020a7c431884901ee048a746ce950ad61b0c36086c5010218b42e386130fca1afc19583210302083474688491d2f03d473b4e8d80d61afc36288df0d86238404088cf0b4612e420a86b5053e19943de86d311a605ac3748863010a20ac12080ce91a71afc36288df0d86238404088cf0b4612e436088e30d6a3a323f2c6c10d7e238c36188e111a618543f28e958d7e1b1446f8081119e1b0c4708e918b4628ba058c6c30d8215c431540af815e02c42f747e5946e15ac36186c10c5506ee00a800a81031afc36288df0d8623840dd85a511121ad474a8049006e011c0208849105605ac20c808111a21f9403580cf0dda3a0636b87a30bf11f9635f87e506560c844a88071113e39cc10540818d7e1b1446f86c311c206ec2d28889008e20ac0248849008200dc74a87e50a9e151404088d987ba1c66033800a81031afc36288df083205ac3f2806b019e1b9c36886f90bee218c040800a8bef1b0435f8e8111c512d60358089105605b474841bb8d7e1b0c47086c511be1b0447186b51d2a17dc3ce86d30f7a3a5c0dd88d30c2a12dc33241bb8d7e1b0c4708e97145e0e341ca86c511be3a542fb879d0da61c645008a0d06de112c46c84b5097621240248889037616141ae8e9b867e3a666e1874a9d2f0a7414f88890092212246cca2f072a1afc36288df1d2a17dc3ce86d30f7a1bcc49f86c311c21b0447186b50a96151433286630c26185c46c84811186046407a88488bef1afc36288df0d6a17da74ac23f04822224023882a91b318d435f854b0a7a28bc1c68a0d0962126446c4e9384823a4620c80ce9d1f090420c85fc9d1b0b7428086650d3e1eec3e887ce9b4336840f04e879d0e0d02745c5870b7d3a26363870102fd3a1e3a4870902fd3a166f6819c9d071c1c3a3c7770e8d1f4e2cc85688e5f1cbc3df87d28e7f1cfc3e287ae9d03140416e81469343268432d89989cff11e43154e7d867a39ee2ad873f1cf31f143c245f193e225440f989c88bdf17c42b185ee9cef152c1968327024539d60a286fd0dae1f5434f4e7380ca002a738c2cb04bd39be306855a9cdb15cc6ee4e6b8b1e17a2734c2cb0269399e2c8836c9c1701640054dd98782376238ac7151c160d72732c32b063200ac01482309cc7017c0054e6184ca05fa72fc6c50d7e15742af85e886db0ccc1b64e498a7a1afc724412b8256002a72ec059012939560b885091ca91f5e3eb86aa9cb705c417182fd065d39662b781929caf090c1054e558a3e154a302c6c508521812729c3430a160f6a728c6c50c09393e002800900ce101c2c8836a9c9b0cc41a947d78fae0c42725c33306c6002a724c4070ba617aa723c0590121391636c87829c871b4c3de477f8dae1dfc29a4e418a72101a3b5c7810ed51f5e39a87d90fad38fe3e8872c8997132c33a4e3d8ada0d4a4e9c2c5139f0a3c12f49cd939a273c197498785ce092c1974985930a261c19749d193a2274c1974e3b8ba238d2713c3311c4d38e613c80f8931726244c5832e9c6f0e9c6eacdd503c11f363bb87cc9be3156c6f8819a9c6b16442b446b985ba1ae2719c5d51c63163c2b4470f81521c3c371c7b30dc5122e2ba8568890b122c24285349c5f1ab42c786569c5717647154e2d8fb21cc2715c2c903dd38a62e8856886cf0ccc1b346ab8d6e146c35546b98d72140418881490e6e1f4437c4e2788da111a712c7d10f35388e198838106cd38862b985689c3f163c32a4e1d8c12156a6d5c32b0642007c00c820c8ea71ddc3a946cb8d9636aa70dc20f03c5386610881e29bff37fc1ad4e1782fa37b66f3870a924b015c6f647278d8a1b0c49246cf8d9e1c9a70ac3ab1c2737540f14e119b920d6a707c6cf0e29383638a835f1c171b3c3aa46e18f8e1b82704c0110321381e2c286c50d8616f42df836f03620d6c702c19b0ea61ddc3894e038b0e16f2700c01b001537fe19b83751bfa281246dc6c50d86169c2d488da8edf1dbc1af49258b4e16a44924dfd802636da3b7c74d0f8e1dba6edcddb0ab537ee3d987628e131b3c3844df982fe37de6f3871e8ee71ddc3b947718f2e1dc26fac3810b7937ce2ad8df18e1a1f1c3c34def836e05f26f6c019001537ae00d81009bd311ac3154de78f8a1c0236ec7c50db9379636683a89b3b36743b14de38d861b04237862a9bc303440108ddf80ae030a45fc63d117d377636186c104f618b26edc78d1ba60eaa6ecc3a91baf371419e4dd58e4a374e3bb87649387270c0db8a148d9b1d942ad86cd0f19374602b8dcf8052002a6e6c3ab1b970d7c6e4cdad0ec1371e1d483411b8b1d7c6e1c7c50e7d370636186bf094e193a6dfc1b103351b2639086c90e1a066a6dec287033936ee00685671b73015c6dbc021001536d6303855a9b6736640f14db18ab60d7c6d7c7871b5b1f1c3a64dab8e4607826cfc55b1b3e078a6d4c7b30e45366e2c28d9a9b4f1b2c6d2c7890ab5368e255864e9b43156c6cfc7231b3b1ecc3c44d9b833e36663908d978f8e1c326cac6c50d7e08942f54d93852636462cb86509b1f0cac19381a103b1) (q (ReplayFast.packedGroup 6 0x153c2a5853d14020cec2268905144a0e6c2cd86c70b72111444c823f053a17f43ce86d30f7a198c31a84b08d8f1b0435f8a370d8624ec491861911921fd450686c50a9614f40fb89df0b0a09e44e4844509060d743a586c70e0205f40d885bf0b1212c2058c0b10d821b0c13e862e85a7046c3f2814884d31f1c3d840b18162158447040b191e609a42cc846f089602c4424854b0a7a09f412d88e1050a0a4c2b584ad147228bc1b58a01144a26dc2bd860f06de1244321873f067d09a600788490c2603940c586c30d821afc35a832b064e39b413e88e1118a15ac0ec8a2f13be27240db8897113221fc43e84fd05a60a6434f872f04d123ce058854f0a9623cc1cd856b11c123ce058827d08de1b0c35f854b0a7a1cb42ae856b1402283451783751b4623ca483c5730c5923ce29e854b09521afc47988eb941a2396512848d1471238636186c104fa18b2468c015119f017400548c58f36002a454c5a91125223e2b981929117169444548678d861b0407980f10c5d212601180251092157436186c10d7e152c29e8327063209f412d862f052e11bc6d1484990ce212243bc6c30d821afc49d863b1255219e36186c10c5a03dc315484d8d821afc29e8319065a058c43d86c312761ad42a7854b073625c44fe8a0b136624140ad83730a6a1994721877a90930004424827d0201212636186bf0a9614f4193831908de09f4011802509561cb42ae864f052e096a058c47901611fa61ca835085af0d04741817c83171e640c582d70d7e1fa470541f78d8a1b0c2c681cf0b7d062e002879900d607dc0c586bf0d861b042a5853d065a0c640128021109226dc0b18a3710ee15ac316862b04fa39dc42681090216020448482570956110409e479985ae07dc2cd818b0d7e1fa436089190d8a244c35a853d065a0cac1908319041a22a411d82db0be224fc0ed8867106610642fe87990f46019400586db0dae1cc43768021019a26dc0b182c710ee23940ac82b490cf062c35f83210656083445485f105ae1fa42a7832d01ba1b660308db685af07dc0c586bf0d8a1b0c2a2832d06560c84006820d11522544007815710ce01b44198039007617120fbc18b06560c840fb820d001a1afc0c581f70f361fa400580210d7e1b0448c83210656062c0fb82090db21b0c48b86c512260b5c44785a5058e23941688e77109a12ec14e81db041a01ac35a853d065a0c640b1887710920bcc33282b51c5a1ee236cc18b03ee1e6c35f87e906420cac10680150016082429e832d0632052c1638093026a02b40b142d7831607dc3cd83210656083435f87e9064e0764011826b801a002a0fbc18b0d7e1fa436189170d8a244c4548a2f0b461694475888f006e011c0208e5d1ce617c20c5c6bf0d86245c362891304d6005c0fb888f0b4a062c0c8856f145d099e6d7855a83171b0c35f89170d8a244c0fb888f0b4a28bc361826703161b140fb8e8a84cf1b0c35f89170d8a244c0fb888f0b4a09ac00b86c1123223140c986170ae615bc51841f784d601ac0bb86bf0d86245c36089190d8a244c35a86d911d612e420a85a303ee22a40c088c50c2e0b5c14c866504ce1eea396c6c30d8218b20fbc23b05b607dc2fe8e250e511b66135801700b21b62133c6d10e5a099a36cc6bf0fd200dc005426b82ee1b0c35f89170d82246436289130a8a0cb419088cf0b461694475888f008e20cc36c816d11a2060446282d711c2055c43382990092213425d80e9023609ac71f86f091c31b0c35f891705321b0448c82d70d8a244c2d2888f0b4623ac072826b0e5a1b443788049109a237e25d811a91a717546ca48d18db21afc36189170d8a244c46785a311d6169444780471066151419683211152254451b806d0ae6219c0ab82810036065236cc6bf0d86245c3628913119e168c47585a5111e011c41986c11232151419683210c2e185446289070302060c45486d910ce03dc0ab48cf945e15bc36186c51d16075451748c38c5a28da44fc2c90d2d22262ad8d9d074d218e013800a90931b0c35f89170d82246419383210c26185c30a88c5120e0a0c07280f701ea219c42681690a020b740a484bb053e20ae08d87e58df21f4437847cf86560c843e78189001a08323e7c54f065a0cac190800b0f360604027807d01ba0184105479b86560c84106805b04111b6609f81f100da026c4a845c78d8a1b0c51889cb03aa17162e3855d0b8917de332837b0f821e843ac45f586560c9c0ec84b5802236da040c6c50d861afc35a854b0a8a237c4708081119e105425c85a30fca1f3c469884902d60a7c25a889f047617f43ce86d30de61d5c08d85f706f512d635f86c511be1b0c4708081119e168c36088e306560c8474a8617118612d44688a2f0db217d410646d98d8a1b0c0c581810b8d17d635f86c511be1b0447186c311c2020446785a309fa234c424829f0f9e1f9425c84150d6a01ac2fa816b0a9615143cd879d0da21b4c3b486f30792046c2fbc33901ca120225ac6bf11a621240b586c511be1b64035808f0112218c4158241096a1b9c36886f90bed1b6635f86c311c21b044718e950c2e230c4698849053e1b1446f8081119e168c25c84150a9e1514195832107be083419c817703020dec444875d047e06f436c871c9d2b1f3c51b48d38fca1afc36188e11d2a39dc07a80f31186) (ReplayFast.packedGroup 6 0x39d21a2c6c10d7e1b1449c82dd0a021b0c49b854b065a0c9c1a2892105b6213c209812285b712dc0b4829f01d60b6a209c6bf0d861b1449b8345124212dc36089390c2a019c16e850102d204fc3f886b501ca003c0a2800b01f61be401980350da2224c39f87bb053a19921a2c6c50d7e0d1449884ed00ce26dc057854f0a961514209847d08f60f7c05844138d8a1afc3f8854b0a7a0cb419383190026002c010802502c612ac43c89290216213c09182f508f221fa1a2c4d100ce04fc09d84d100ce26dc09f80af0d8a1afc3f8854b0a7a0cb41938319026e058c35c81230826213c07480eb118e248412b8081021a24a420b86c30d7e153c2a585450a7a158c32884b107ee00a41da836900160d141ef46b989a2019c09f8137058e1afc36280af0fe20cac190820b115a1b1c005801b0be1105e29e8319065a019c09f813702c602bc36286bf0fe2153c2a283b907760f7c05d80130015104e36286bf0a960cb41938123109e1afc36186c5126e0a7c25d86c112720b74280835382d20b6e415814485a702bc36286bf0fe2153c196832b064201bc0398835115a0374018820b05a3018400542b58aea0d4a11ec063001508e6494863b010108ce4d0899e83eb1b0c35f8d92815f003405786bf0d8a1fc470541b98dea1e8438d41a382d60b4a08bc6c30d8237a2079c56d0b7902be35f86c501e6213c08b80af0d7e1b0c3628937053e12ec35a853d065a0cac18c8025004600c401781630e7e171443c89b312e2277435c81590c6a198c3dc86db0e62068c11889ef042222f20d1c6c10d7e1b1449c81db058e23a416882b4822f045c35f86c501e6213c361854b0a8a0c9c19081a3046600dc0fa81d50b0e16f42b5856d037107d635f86c5106a08cc01b88ff082e14f40108319065a058c43c8023004a03cc427832b064e07640fa8231117a027c11c895b0b1e1ae211cc6c50d7e008c1958319004220d4119803711fe105c19381d903ea08c4012823c83eb05dc35f86c501e6213c0b5806b0d8224e40ed81ff115a0b6c11c81f5019e1ca43e886e6847b1b1435f854f1c9217ba119c6bf0d8a20d4449823d01e6213c0d18117000a00043618937053e12ec0b5806b0d8224e435a854b0a7a0cb418c8021004a008c02a816310f208cc06786e90da61bcc3de81190d72042c08486351252020433084ab0c2a185c49088c7081b110412b813c84671afc36280f3109e1b0c2a7854b0a8a14f41938321082610340c5891b080e0f441cd85870b7e15ac2b781b98506120446380ed1241068e35f86c5106a045c00280010d8624dc079884f053e12ec0b586b50a9e152c29e81a30372104c20684170316246c47f8e4b02361bdc01080230dae101c4c187c307a21ae439b839a8347045c35f86c30d8a24dc079884f053e12ec0b586b506560c9c18c8233047a08e445e8893115a068c08d86f70042009436b823113061f0c0ff86b903b21cde31a859b0cc506e635f86c5106a1b0c49b80f3109e0a7c25d806b0e2d045e35f86c50d8224e408b850103711c5e0b5811b019e1bcc3df86e8822f008408b46f1924203dc46346b98d8a1afc2a5853d064e0c6425882971252043404041178d7e1b14079884f0a9e152c2a2853d065a0c640b188790d72045c0858929004a101c255891b0de21104236893107b2062c1cf8a188de300040798149829603ea08bc0e50d7e1b0c362893701e6213c14f84bb02d601ac3608939022e1bc436886f9029206e235cc6bf0d8a14f418c832d02c621e407286c3126e03cc427829f097605ac36089390e6e0f4435c89290216045c37886d1111606e235cc53d0a961afc36280f3109e00942588635095603943618937053e12ec0b5806b0d8224e43f886b50d72111c08d887d0de2185c38b47378d7e1b1429e8319065a058c43c800501e6213c3f888490e6e042c49488a9076a009435c48a9800a1afc36287f106ca1ae42e983b88e6f039435f86c30d8a24dc079884f053e12ec0b5806b0d8224e44dc81170c2a185c37889210e2f231c36880f70df2052443546b98a7a152c27684aa85f315bc2de42f58d821afc36289390d8624dc30a8617124203d446340f3801a01ac36286bf0d8224e43f886c3126e152c196832702460394079800b006600d4363802d0042224c2e2873f10f220d414e893d136625c411e81590d7206e60a5886a81e70cb4193854b0246039436086bf0d8a24e436189370a7a0c6402b816310f206e443580f310ce248430a8a368373059c02b805b00d61b0435f86c512721b0c49b86b506560c6428082dd02921be436887170e6e23cc45688a911260a7411b831105f20bd417988bd010223a4118819704ae06e40bc88c691531afc3628049008623fc41a8239115123ce36086bf0d8a24e4280816700d6052437c86d10dce015c02d832b06420c6403e8083106a062c20980cf046608f445e88930462070c10448a9882e05a437380ce87b7153c2a2806707b5222e2a785450df2052403583de90ff283c4dc86c50d7e152c29e8a270956123c494487d853e198408d87c30f021bda431c06310c5052616e81488fcb0a6433247b18b7a00dc2df473f8d8a1afc39f85a311511cfe36286bf111623fa397c44b01f51b5636a86ea8d8f14f419683190042058a2dcc6c10d7e1b0c49d8923096e1fd42088a370d6a))) (q (q (ReplayFast.packedGroup 6 0x21341ed892b11c611642068922828f009436086bf0d8624ec057854f0a9614f41cd8037022e226425585a50ca5045636086bf0d8624ec05881151cee214414f800510da184c05786b5065a14f418c80250042058c43d8147120a168c0bc899913660ce4075810b07b6248c4958441026d051e2a7854b05ba0e6a08ac4850d7e1b04361893b0fea02bc2a7854b022a168c2d2890511320e6c02086b8822b1b0435f87f5022a05060068e0a822b045436086bf0d8624ec24b84bb053e21b40b486130d6a19943e187810dee04643de87bf0ef602c424289fd13321fd42a7854b0a7a051c4a6839b1416050448283710a6a213424a805f0bea24ac6c984b0822b1b0435f86c31276184c24b829f09761ad433287bd0f7e1e7424289fd022a02bc2a7854b113208fc20981470736282c48283710bf9104e36086bf0fea0034025800b00fa01fc20944978d821afc058832d0a960c9c24b43db8d821afc2a5854508fa0f6c49144858d7e1b0405886130d8624ec05786b5065a152c1938339090a24140bc829f092f048c42844858d7e1b0443682dd8d821afc361893b05ba105e14e829f1132012442842dd8706045c05886130d821afc361893b015e1ad42a5853d082e214425d84850b4a22640238837048210642fb86610c6a12a4495849712320d0c49180eb132e0b744c8449782d213fc03780cf0dde1bac39e87a10f061bd429a8497023117de057841904821b0435f86c3127612ec0b487bd0f861efc3c086e90dee033c08d806f01d624641a18922890b1b0435f86c31276105c42884bb0706045c0b480b10c2602bc35a854b0a7a2664510866501d61ef43e189230f7e1e041a1877b0dee246408c841109fe1214255892a882f0e0c08b8169011e184c36086bf0d8624ec05786b5008a012441b8899048210642d28a2114160b7432f87bd0c561efc1a186e9123201bc06742dd8d821afc2a5853d0c6a1234254892a82f310542d184b90bed023e05886c10d7e1fd42af85730ad61b1c16e800d0da218a4464817911621e6c047886d118a1b0435f86c3127602bc73b885101d226642d185a5120a00dc44c408f801a1b0435f87f5010a023c41b800b082e13b41dc41798d7e1b043688629119215cc2b582dd001a15c4361893b0fea153c2a5832b064e0164005802500460e6c0ec88990e7e05e2368c2dd001a1b0435f89230da61b420bcc179138d104e361893b015e026c51785a30b4a2414023889885bb15c405886c10d7e0cb42a2832108260b740ab88b112322544039886c8da7009436086bf0d8624ec0588e7710a20a7c0b5856b0ae2184c057854f0a960e6c48284150b4600844cc89fd08b22132368c6c10d8615ac2b886bf12761fd4057854f0a96002c368839b1d222412368c059028d1b1e2b5857101621b0435f86c3127602bc2a7854b0a8a11f449183db0b4616944828899073600dc02086c10d7e1fd435cce0b028d0f6e4cc89fd089e2882058c6c10d7e1fd42a7854501622124470855d0abe15c41ed88d107b1194e5058a211366123c495410d91c6194c086469f821a238a30bc00f001518562c48568882f1b0435f86c3127602bc196854f0a7a0cac1938319004a008c01081d9080e058c44c891d10f61694050897086a71e041a5c7a30bf50626050887a828f1b0c360814701620b742b88e7e828f0c842a2832d02ae06240a3833306a6105c16e85710d861b041a5862a882f0cb4190854502ae062c4a884170ae21406199801307060d4220bca25133a1afc2a5854508fa2804227886900e622aa1a9c1470a7a0cb418c811705ba062c4a88a0107822864276813706a6058a16ec54f0a8a0f7a08bc571022d043636086bf10ee043449541898826051c19982dd00160624396410d821a26ea1a5c34b00150f6e2a7854507b615a2209c32b064215cc10643db8ae20f7a1a9c3330d861b042a7854507ee0ed41dd855f0ac60da4315834307bd0d1610785ee85eb15c42b442dd86560c8410642398b2217a20a3c54f0a8a0cb4195832100ce017c03280dd028e055c11c818b0d7e0cac190895104160b6e16d880f00e6209216dc06f00e2217211cc54500ce0bd20a3c54f0a8a0f7405840af8d8a1afc2a78545065a0cac19087f1015e051c4358157001e0b7443380b104720094005805f07b603741c1804c84730c840578545065a1afc362814710d6055c16e80b1001e1fc42a788d90d7e1b0c3628937064202bc2a2832d028e21ac0ab80e505b60b74433884f02d61ad425d887d0c6a152c29e83270632008c14b84b104710b7651b82db864202bc2a2832d0d7e1b140a3886b02ae1b0449c86c3126e185430b86f085a7017c6e74147868a02bc2a7854505b605a436086bf0d8a24e428082dd05a6051c05787f10a9e0cb4195832100de01cc41a88ad01ba0084105820d00c2004400542f58a9e0f72169c345015e153c2a282d305b70f743cc42d38d821afc36289390a020b7416d892105ea213c361893709760a7c1a980e50a961514209861301d2231c1938321050612042ba8013015e1fc41de835105a62542209c6fd0dae1f5435f86c50d8224e428082dd0d6a1a7a17ac6c10d7e1b1449c82dd0a0205a435a854b065a0c9c09182f508250b6e35f86c30d8a24dc36089390c2a0b7428081690d6a152c196832705b6213c091841381ca) (ReplayFast.packedGroup 6 0x2bc361893b0062168c48285a51132011c41b804910a204541968545064201ac019812501ca055c436806d01d222c40c088c8824b02bc20c86c10d7e1b0c49d885109760a7c0b586b500fb046c74086f6806701ac05786bf0d821b0c49d80310b4624142d28899008e20dc20c804910a212ec14f816b0082153c2a5859b0736045401787f50a7a0cac19381d90066046c37987bf0dd2033403e81a3001603ec38c8407024a062448e41a380d61b0435f87f506560c841a1891900e222c4739820680fb00f436086bf0d8624ec0fa8232806700f436086bf065a1514193832101ca055c141886d01d22322018c6c10d7e1b0c49d8033082e00cc08a8031072a021c35f86c100fa20dc0b681a30f021bb4067834b0f4a1cf438e879f0f421f0437b86c312761ad411f88990092075442884bb023619940728042869702bc35a85fa847f01ac36086bf0a9e15141958321037a05dc1ef820d123201c445841a3806600c41ca8087022a02bc35a834a80fb00cc0188395005e1b0435f86c312760cb42a7832b0076037402380451132214414e823f00fa1afc3608919007a02bc51b8a010b7203b44ce407d8d7e1b0411f89190d8624ec25d806b007a1fd42a5854509020394005807b00fa21b445884ff05b2068a11fc6c10d7e1fd40a34087807a1b0435f86c3127602bc196854f0a96151419585330a62106420888371232037402380450112021c035889910a222c4436829d05b2068c07583528063153c2a580330736004c018417993320a0c13288c8822b02bc36086bf047e090444c8047106d03b601e86c10d7e152c2a2833908ba0452021c03d0d821afc361893b0a9615141938321050612044648619124500ce36086bf120a00f4196853d0632058c43d803310a2010c518897106c626ca021c6bf0d8200cc4288905005e1fd436286c30b8a073c0ea840b01da003c0268043001503b636086bf0d8624ec14f803d015e1ad42a58545064e0c8414188c906f605e44cf833901da0452205c6bf0d8200cc428853d06320cb40b1887b120a00f42e389a306c6257a1bdc6c10d7e14f418c832d02c621ec132898312ae0d8e0ad8362816328dc4e482651339010e2a7832b065a037436286bf0a7a0c6402e805b006f101c11885ee80671b0435f853d06320cb40b1887b005e1fd436286c30a960c9c091800f006217140e78043106e002c4bc86c10d7e153c29e832b0632028404f891d1182101c034823080631b0435f853d005e1fd42a789711416002c0338036805f00f436086bf0d8624ec05786b5065a152c29e83190062241420a85a3097200940b1887b005e28c44b88a0b1366056c1b18851005a00cc41b889904820a742fd879f0f421f04058866286c7059c36086bf0d8624ec25c80af0b46105401e86b50a96151429e829f021624ac25886350cc61ef43e087c30f7e1e843c0877b0eb21bdc29a837b0236116c19c835381ca04562408922805f1b0435f853d06320cb40b1887b02ce009405786c3127600c448285a3082a1b1435a802f0b8a20dc019824110a217ec36086bf0d8624ec14f84b9015e168c20a86b50a9614f43cf87a30f421e043e086f50eb6198c08c8379016318d424c8412806f285420383e5123900c60588363015e1afc3608031106e1064120816d0d8624ec35a832d0a9614f418c8037006a058c44c885110f6169414e84bb0bf61e7c3d087c10dea198c08c8635090902c636086bf123a02bc20586bf0d8200c441b824102da1b0c49d86b5065a14f418c803702c6226443d85a5014217ec066808f8f461e04376403d8d821afc361893b015e1ad430980b1022a166c01e8e7710a20a7c25d86650f7a1efc3ce802f1d1e20da017c6c50d8600c401785c4807f058c0ad887a807b04542cd808f0162184c36086bf0d8624ec36286b5065a152c2a2853d064e0c8418c81f7007a00fc1c6835302ae21b424b8851053e12ec33287bd0f7e1ba420680470b7e162425882970d3d10360b480af0d821afc1958321106e012c120841903aa103224bc6c10d7e0c840588545065a0d4c0ab886d007e00f404786c30fea153c1958045106e18ac005895100da01bc45889191ca601a46ee820686a7045401f859b0d821afc05786b500d6125c4288045106e05b41208419019e0d4c376449780d604542cd86130d821afc361893b015e1ad40b5829f097619943de87bf0dd2125c7498836892f1b0435f86c3127612ec14f816b0c2604542cd86b50cca1f0c3c086f7023200fc1c6808f0d8a0cb42a5853d0632034402381630b7e21ec2c484858216104e258892a807f023c08a86c30d8a380a01ec1150b36023c05886130d821afc361893b0fea02bc36286b5065a1514190800d0e5a055c4368169007e24142e28415097200f401c8851106e0a7c12086650f7a1efc37480cf00da1f3c458403f8d821afc19080b10a8a0cb4006815710da05a400881150b36184c361893b015e1ad4195803f0076214441b829f0976090420c86650f7a1efc374840d819e01b410688b087b71fd4705414780fe002a08ac147064202c42a2832d022a055c16ec0590d821afc3fa826a828f0c840588545065a04540ab8059011e184c36086bf0d8624ec05786b50a7a0c6473b885102d60a7c012802102c621ec0a38905082a168c0bc899913660ce408581090e5a)) (q (ReplayFast.packedGroup 6 0x1cfc44b40818d861afc0b580810c7218dc45940818d7e1b0c0b580810c7622ea14ec3e1075508fe706819e8467161c2c9858f03120a741078233143e275c50d85cd0c1a15e41a18df084670a74107823f0b9e163c2c985790466078c39187b30f120be21bcc60d147108fe2e7858f0b26161c2bc832b064e0c8418c8a3513ca28fc14f82b303c61c8439187c70f661c343c4819b1b6a06dc11f8a3c86c71e3c2ad429d8b2206242c785930b0e15e436286bf0bde0f8414e8a1f1436281c2e6860d06c60de46d8437b8f0e156a1bcc565090612342248a1286c7287c50d860d0b9a275c2bc84d104660d0c2ad860d0f0e1e243e387b30e9a1c343e4835f033a18f434643438372159425a89c284670c9c18c82b304650a7636286bf0bde0f842c881890b1e15e42b285cf14760a741a187870f1a1f1c3bb874d0eca0eac26a8a0d144a1124241835e86a724d444885a911f90d2e0dc85650a9e152c6fe839a8687173c2bc82f99cde28e216ec6890d0a00ba14fc327063208ca14ec5cf0b22163c2c385790a8a14f426884f307561d843b187c70f661d343c48a2f1cde06e42bc8dff14210a6600b8190847f39b44e64233852e097a0f2c5cf1c6d06e60dc809d00ca019c0c441b9837225e40318a18837b0dd419e41b980be0e7403281888347209c41680a5102506262b1854f0a7a01542c8840680ab1b1435f832b063217bc2f485930461014e02a800100a505e612680dc82d722d445f88b882af0cdc09e84490a52058a0a3c4230a0a154a0a1c6bd0bf504be0b98162823710ac06e411982e2055a08ac1e51cad0436009856d0fd103c629b853b07b903be25f8525083a154a075c33b081e0f22021c00f0a8e14dc1808163025e36da01fc01b1cb100f619b846f088d00be35f86c1007a214473b86bf0d8200bc01080ef00c21fd430b403d805e008407780610d821afc3fa803f0c2e00bc01080ef00c203ac01e86c10d7e1fd44cf800b0022010a01fc0eb007a1b0435f832d0a96151419080e5090203c40ab803e81e708340f340ef805e008416e80ee81e3003401780570d821afc3fa8db681df00bc01086c10d7e1fd41958321041622c42f880111cc503ae017801300be1b0435f87f501d6002a076c5850e2a0672075c021005d03a61ee834e819f088c0f7403f924603ac4364031870203ca017c979006200bc1c6803e810f0054705407d802a016c0054049802a03fa01fc02f007e00c436086bf0d8624ec057832d0a7a0c6451785a51132011c024883710a2058c43d809f0142230448e8d8f06c20432017c03f00620d5c36086bf0d8624ec0578905082a168c25c83790eb21e8437a807d127a021c072802f10a20a7c08d402f8d7e1b0401788c9007e02bc361893b120a168c03e8087127a105425c803106ae0de43ab87bf0ef61ad4196853d063203d407881631366248c436887b02b613ec29a402f815e1b0435f86c3127624142d1807d007e021c007893d007a28c44e38415097200c41ab83790eb61e0439c802f0fea1ad4196854f0a7a0cac18c829904c6002c0b189b300b221ec0ac80dd0622090441b4087807a28c44e386c10d7e0c9c190817880fb02bc36086bf120a1054361893b097200c41ab85a306f21d6c3c087c3007e00f436286b5064e0c842c585bd0ada01f414180430fca232203ec6c300621b0435f80af120a105449d84b906ae168c1bc875b0f021e8c36086bf007e00bc3fa80af0d6a003c46288b1047617f201fc03f01ca05dc36086bf0d8624ec05780cf022a01f40238045113221442d2829d01d205ac25d81b9023501f606780310706021c08a803f01ca1b0435f86c3127602bc35a883702da03b42d288990092214414f84bb00f903b635f86c1106e05b406780310706021c08a803f01ca05dc361893b015e1ad42fd879f0f4a1e8439e86f50e3a03a444c804910a20a7c46f40e9853a06f2067c03106ae1b0435f86c3127602bc35a8905082a168c25c83790eb61e043d180cf106e09042fd40cf865a153c19580dd0d821afc01f801b005e0f6a01fc177006200bc01e86c10d7e1b0c49d87f5015e1b14196854f065600fc41b80dd0022033c48285a30b8e03a4076858b05f103a62ba814706a1033e01e86c10d7e1b0c49d80af07060e3402380ed11321694518403f806200f436086bf0d8624ec057832d0a961514190803f02ae21b40678383071a120407689231462267c4a980ef0b4a01b44648899030222c2067c6c10d7e02bc20c803106ae1b0c49d86b5120a168c25c83790eb61e043d18e8e807f02bc20c824102da00c41ab86c10d7e1b0c49d806b019e1bbc375873d0f421e0c3ae86f5007e24142d184b906f100fe018803d0d821afc361893b015e1ad4196854b0a8a14f418c8383071a120449184b701d203b44be8a311406169422c88990a6a0124428829f007e0462076c6c10d7e1b0c49d803d0a961514240892301d2114407689fb13fa196c50281258b2a3702074c99f131e08cc22685951b82265a019c3d100ba024a018c02f0d821afc361893b0fea02bc01885a30b4a241444c81150092011c0208851106e05ac14f84bb083200cc06787170dda1bbc37587810e7a1e8439c87830dea046470586c10d7e14f418c832d02c621ec07286b50a8a0c844a0815702b2056c4368311028614d2019c6bf0d82) (ReplayFast.packedGroup 6 0x38c5e447c98ba20bd23e3c0e317e11f162c6821d0f8707240d547c1826e05c40a885528f7f15ac2b4423f847e1c923dec6cf03bd1eee00983831c991ee61be83688f6b004c36347338b161ed2377c0e3178d0ade143819e82bb0adc0ae86ef0e651bb6108819e8a6b1bb429a47b587020daa3d9c26706b91eae2e8879e8f4f15b400c86c706a212f428585528f4b17042de82af0f431304339479f8b0e1e76198856d0ad11e6e00780508f3337141d347979b4a08443c9cda903bd1e46159828504bd1e3e1a0843507511e3626883a88f1708440ef4789838606323c3c5611c151e1632d861c8f070f946e583a68f030af412e477d899e03fa3bdc27f03290bc628982f102311de635785e88eef0acc0f047758b2608740df81aa8edb0f5c1aa4769860e058a3b2c27d0e391d7620f875c8ec71a9c2f947238e460da23aec2531ca11d6e0d8817a8eb3038c6024757845e06aa39ec1af035a083c0d8873c8e9b0dbc39fc3e106d11cf60ef873b9bee05ea39cc5790ebe1d9c6f387378d9e05ec0ef81b1041e06aa39ac05900321cc6198800a85eb0cc417a472d8cb61cae1bd82690c811ca613c825a8e4f1dfc3ed472387c20e9a38ec2cb04b91c6e1d3836f077a0d4238bc059029604ea38ac383004a013237cc1e105661be2387c5f3053b134414e448584ba0984242470d9b4a36a40f084850dff0acc37f470185420a5a37fc26104b91bf66f386f984ba09840bf46f787ca0d7a37ac14b002a0402332c57f0cc903a619880e88de7017c72746f180aa392227cc0551c0d12de03384b681d713e407546bd8552261a331c6bb0cc505160b48144819705b406545f98d7a17e2377c7810dfd1b7e3bb86de8ddb1e843b646eb8f7e1dd2374c7d10ed11b9e3cb87aa8dcb1f1c3c946db8f8a1e9a36bc7c50f21156e3c6855a8a6b1df429a46d38ef614d2368c7790a69059e198892482bb059c0ae40cd82da0332097c529025d1b362c2819e89971b0c265417982ea05e208dc175023500ce00c8032856b007c15a411585c20452363c3311c790d46198835081bb05d406e43b7866a0eda0b1c16f02c50d3e198834e86ab0cc41aa4445866e1112221c33708851ae62e783a8869b0cc41a6436b86660daa1b4c33306d1111e19b844687670cd41d943bb866a0eea091c17302450ed619a83b487730cd41dc46a58d821a9233bc6c30ced19d636186748ce71b0c33946718d8619c2359c6bf0d651a8e36086a28d431b04350410d8662043234fc59311a50c4618885351c8a1cea344c73506211a1602b80d1012919960db819c8cc3172c2e68ce48cbf172c2c0848d09aa3732329c44b067d18f612b80f88c771f643954629846605ea30cc7850ab517f600e800a819f018406745f58d9a0eac26885f508930cdc22445fb80260e6a2fbc68d0f9a1d922fac4831b61171e6e483aa8b73088c01381ae8a673a6419e429f80aa1afc36285d50bd608ac2a785e90a7a101c14f8069065a0c6427682c702ad020636086bf01010a7e14f853180aa1b0c35f854b0a7a368a25ac44d067d0a7e02a82c711a60a7a1a1c70f033d08fe3bb86e48313161411f40ed89320d7a02ac591096a03b404e80550a9614f42c78343031113ee36186c1120219fc47b44b58b260c642c78327096912e632d8640896f13b41dd434389620d0a254c7970f6911fe3cb87ca80ab164402a441384ae18b2208c78f1c39102e012800a80ab164c02a41b98046002a040c4f10d2901562c7854b0a7a12a40408a11096e03b44f189f504220cac18c809d046215e42b1858700aa28cc1f088e50d8a1b0c45b88b906be16947024081896e152c29e84a9064e0c6414b832b063203b404e8231010210442c3855d0d86096c25c8ddd04f2104c108840b13de06e44f944138a96151423f86c306560c9c190831913ba276c4f08413130912e6195831901da027411880810b0e1b14361832703b212e446a88d71106169451744b981da277c205c211081512de1938319096b0a5c24bc2c704bd03b62c980ec890b05fc119c55b1cf21c02076c59101d906e632d88d681db08cc07681b90ac608ac22dc2c703dd116673d834081db163c07644178d1a369c3e440ed92c20c9c18c858712e20a5c076441388a2196c48f44118822282424889aa8823123424c89b0881f1b04206434587c20d12119c6bf0ac61b04119840d85961a5a1a9c6c50d861b041a9440b850e26a21a5c75306bd05ae36186bf015e1cfc0b585a712050d0e2b284ed089108ce1a185930b22163c2c38233037215942b186c50d7e102c1fe85ef0776083c276829f05660d2c4ed80e313490f6e3c5855a8697152c29e84a9069615940dc85f50af210342078a1107b60a1c4d5440f8af228ec1ed85cd0d8a1b0c2078287136212346d9819b0e4e23bc2d288f0881f26ec0718a2887b70c9c18c82970d8a1b0c1ed88db11961694466440d946a28cc2e68db3033e0a1c4d9440b8b26163c1938319052e16442c7859312c2161c076897087b71b143618885110e168c44040ed92ca25fc36286c30a9614f44ad84b1050e126446b88d50b4a168c07643c99be60672119c2330687258c2c985910b1e161c4f781b90aca17d44f489f506560c64193832113a21b14361854b0a7a26a42588297050e126446a88830b4a235a17cc6810cfe38520b5c6c30d7e)))) (q (q (ReplayFast.packedGroup 6 0x28342be80af00aa1b0c36086bf0906167c19b864f1472196c48189010ad205ac16e40b1822e2864057859b09a628dc14f89f10b9e28342be80550d861afc20a84830b3e193c51c865b0c0e1114236837b07b6112c37286e70b5618740d88261032602c22cfc53111d5134e14f8327064217ec00c8dab003a007c2f880b10506227220ac33100aa15a420a860905b9105614f89f10b9e1ecc5064377853e27c42e78a0d12521eca08bc377022e289447080e113390dde14f80af0b361b0c360854f0a9628041cd84150c56112c19f87490e1239b436186c10c5a09846f1854b064e27240be817f036206dc2f889df004600341bb44158d861b042a585450c56238423e40af815e10362e886c10d7e1032209c02b06d50a660ff829886ef048c02843538ad20b762e88a3a815f02bc51d423b8042059a0c0c3371c5103ae0088956815f03ac36286c30d8228642e58181126a168411d892f005e135416e83630ab6289447386cf1ba602bc51c8125053e28344f888af077a0d4a057c6c10d861b1449a80af0cb618e451b841311b908ee36086c30d8a03ac0c08935015e19e411d8a390cb618dc51b8927126e18aa11dc5450a7a13cc1b780550d861afc0928a0d0c9e0dd449b88951401060650c80eb015e19e433f818102d6168c4f841818d8a1b0c2a2853d0afa15ec2d08a0d14722464496416b8cf61a042e586c50d7e1a1c1b183e10d9e0602075c36f0b360cac19380eb04761834304867b147228dc0b58e6d03ea076211dca1906de167c07585a313e224fc2e5841500aa1ad42ad8dd30fe60ef427e8345047617e43d188af141a230c50083770efe0094269873e9187238c1a880190be122be1b78375115d1fce2e5876b8ab6374c1b186cf06a51aa6308860d144a186e0928a388b470a7c1998055077f17542b443538b961b1435f83a70d720f8416e81819c3617ba075c6c30d82168c3f98a190b96167c1b780550d7e236446180eb1472049450685690c9e0dd42418a0100260d446dd83bd0f0625e2075c36f0b4628641a988c300d623642cf818104761b0c36086bf1276172c20a854f0a8a183435483db0bf21b9c3d180eb122a0f6444a81170896186c51b40eb8ed624fc35a80eb0c3628dc08b8a0106ee0efc3bf48c38d861b042a7854507ba254448a83c1115f241450041818d861b042cd832b064222bc4618915030208344a888e30782280246cc6790d861b042a2853d144a13cc26a893291871b0436188af0a9e15141ee81818d861b04195832111b208244f88181068a1824461490580260d421a2c5cb06c636943678dfb12120d1246cc32b064e07fc49c43458d8a1afc0ef83450755227e36d8618912b236448245a78d821afc33d889f1235066e0db819a86a70dbc36186c106a6169c2d1889492af070c0c8495384ca05f24a6cdd30d7125060f98e60927b370c38f49398d3e07622fdc54f0a9617ea49bc5450a7a110427947bd8b9e1ef2498c28504c2096a3dec7bd074d24ae02a86c50d7e0cac18c823107fa17a2494c6070c1614c451449258b9a077a491c0550d8a1afc1fa85e88973181c25c49218c16113421f491f804a0daa48ec0250c2d246e51e86070c1628fc0928a2c8e771cec0f04919824a13ca48bce7b067d244e48986428c7f18fc489c4a907b5242616e81e0920b153c2a2801301d123fe1d684f291fb173c44448f79d0a05ea479c37b0dca16aa478ce11074d23be0e188e88d0f19ec33f8dda8d0719ec6d2402f8d061a1c01748e9804606aa314c1f30c5114ce1ba853306b52396153867491c7007c1a842ed85da082a46fc02b035d236e26284bd06cd236600c8e4c91af2f5c06f8b6a91ab15840054877889621da469c447089212f42408537096122ee10888ba91a309e412e48cd88961112465c4ef089123262a383d8918f0cdc70548c5866e398a460c2e704860cba45fc59106d1220634d86970a0e220245ec4d10d71189e3138698917736941bd8da91b2e077c0f88dbf032122e6182825e916f09cc3c048b59b4a156c6fd8753090d22a62c688a8916707c40f048b181c22af2456c48d06b922ae20f8368915307140d5448b8b221744199848a8eef07c43bb489984f6096a44bc13f00f11a3e34786328f7b1ef43b348938aba0da2448c58b06d103b61f2858101d91ed61ca87b48e7f1cfc1d5409b96be037c5e340978136000c04b488b888e111424e84e2910f0fbc3dc48858d361a5417286a4910706842e2488185d61a9243fc0df171921f62c9838d039e0da41b581ab035a12742f185c510f70a9c339487987de0e141b4487789a2111a3c6c3bd0f1921b62338446890f0f94243471b810e2e1a365c6cb0e09121e38d835a86e7160c1b9848706b921ae6d2855b1bf61d1c1d4886989a2111c22583408ec7083c3b148678ada0e041a8485d89de111a428c469088d213e2c8879c8e470dbc391484d83c20acc12e474d8e4a36a43a38dd31b4a0cf41d385790e99212656a80df15791f9624187e4906f0abc33948358b0e15a2271c4d909c6154a415c4bf0889209e2c0857b194920962868446901f160c2bd8c9c8feb119422347f188d611123f4c3ab0fcb1344224478f9b4a156c6fd87470f1d1f6e21a83408fb3034c04847d586de0da2076c26701d91f462ad834b87ca0d2a3e7c0e116bd1f3616587168f97) (q (ReplayFast.packedGroup 6 0x38e22f8c223017d169e1de80928b47007407d45a18b020d722cfc59906d1167625e85538a4a0be22a7c5eb0be61d740d5454b89d60ee22a2c4c10ce914f62e884fb8b0e1efa27cc2e104b9138e29383090c961aca207c00f001a0462206c01501f1102e2678676877f016c0f582ff03d90e96282850b088d0de62e9805d07a60eda017c02f11810d1601787a6865f00bc3e0432d805e222a195c02f09c5051e017814681df00bc0774327805e3952190c02f0d790c660178e5a85f300bc2a9429f805e0cba040c4d107c20eea02ac3bd07c20eda017c02f066a020402a82358ba615a2106c6cb02fd07de1f0835a83eb0f4408641d987ba062e00c83d8830f13bc09b416b8142027c3de412581a20132058c5d9015f0b340f640378daa1bea017c02f081a28ea017c02f006e020436280550d860e342de402f806e0ccc0408055005e0efc4f84047803e0642017ca19145e02bc26a802f0afe15ec0238a2f005e15ec30d8036805f286405784d503b200bc0588019030d02c62a7854507ba00dc0408500805f02bc0178a190b9602c42d0876a816300dc19981d9028102be5178a190cf207642a2853d015e13cc058816b015e19e401b81d900aa28642e58a2f0a8a14f42798125016207dc51c860d1b4a37ec1d583e106da24dc1de81db01020d5400f800d0be20d12058c037024a28642e5837903ee3792057ca2f1432172c36286c30d82153c2a280af07b202c41d4818b121a242c4878dfb0b3a1a0a058c0af145e28642e5803703ea28043548a250162286401b81d9010201546d2855b1bf61dcc1d583e106da120c21f8921089e28dc470899c83ef15ec51c41f583b22864057816b80821682057c1f5145e00dc0fb8383010202bc50c85cb006e076402a86c50d820da447c84fb11ea0f8433d816a83ef020451780af006e1afc1c188fa83eb00dc04083bd0a0102c62bf857b13be07d451c404793b607d45144041801a231a01bc081016228bc01b82f9008100de0fb8197053e1b1435f854f0a7a0cac18c803680830a7c190832b041202040588a1900aa1b14361854f0a8a0274020820d0b7a011c1ca83d90b3e16842f8889b103a228c11a84190286023c066404183ee0204058820f008228bc04084f91419010604080b103b2015436286c30d7e0f842f4856700be002c51785bf008216f2023c08100aa1b1436185bf008e16f217cc08100aa1b1436181d50b7d07de0fb820d810208320fbc9df010207da106c0b1145d076604080550d8a1b0c01280b10f6228ba05ec60d0ab502de032813c8103020450c81d9000202dc05e805b053e158420540bd817a076605b800d0f0d061e4638a24817b157c36286bf00aa17ac2f480810a9e14f473280bd080d02de2af86bf081e02da0b5c59d111102de05b816b147616842b88a370b4215b42e58609139228bc0c389f10be2172c2af86c50d7e01542f5820f0bd20f840ef83450e4a15f42bd8dd3141a28e41d5812509aa28920c3c55f0d8a1afc02a85eb041e1a7c4ef81b70afe37c20b5c0b703b228ec040854f0a8a0f740c5855f0d8a1afc02a85eb041e17a41f085cb0c12061c2b6820d0cfe0be450089f1074a0a7c34f875f13be22246e18583068228e4226816a841b02042a7854507ba0c84195820d0abe1b04453854b0be1061e19385f10d3e28bc3048186864f18242af86c50d7e01542f5820f0bd20f843de8a2f13e21a7c0c341d983b228bc2b58a3683b302dc040854f0a8a0f740ec85a3147507662cd8321065608343608327065a229c0ec869f0be1168e2e580810a9e15141ee818b0abe1b1435f80550bd6083c2f483e10cfe0be41d2875f1bce0c84195820d0102153c2a283dd0d8a1b0c2d189bd0be2228c45285a502f5168e2af854b80ca0b1c0f640b78ade28bc05b80810a9e15141ee85750b42062c2af86c50d7e01542f5820f0bd20f84196854b1476198417c89f08a9702dc040854f0a8a0f742ba85a1065a062c2b9855f053e1a7c2d38a3b030f1afc2af80550d8a17a41f085cb13be15fc44440b78ade28bc2ba85a10102157c36286bf00aa17ac36185a3016e1a7c0d086511476198430486bf0abe015436285e907c228e42bd8888816f061c2b785750abe1b1435f80550bd617a42b0854f0a960c9c2fd8403017a02dc05a839b1c02048c02645fb8656061c040854f0abe1b1435f80550bd617a42b0853d063208c420380650815168e2b98a368b4328041e089508b3f003434245319ba61c1a269c619082b379c0be43af878222221d6ce430da50d9601581ac865b1b1436186c1122222342d28914847f01640d2c14b01310206040855f12460a7c4f8408b86820ef404c40818abe248c506808b0a6223ac045855f0a62069402a86c50d7e28e42f4860f0b020f841af8dad06f6173404041a581162892040ca3b0abe02020abc0211189022e2af808b00ce13b41dc408b9cbe0ff42a785451cbe0eb4223834907be11241d785610abe015436286c30d7e0cb42a5853d0632058c0ab8137011604ac1b2829f09621bc432881a5125502a60f1823f01510dde03481ec86a701a40f742dd80ba0f441db416b824a289208bc3e511e102c608b8a19015e283451b857d01620ddc14f89f10b9e28342be8055066e0d746d6837b0c120d4a058c54b0a9e166c058839b022e28dc50c829f13e2) (ReplayFast.packedGroup 6 0x12c21d2c4eb0a960e941dd48eb850e160c2af855d0ab60d8c47587531c1e1a9c1af8913056d268e2af87530e8e268a4e4c4c70889271e28182f884b3096419c8577138615745968b17094e26f24e1c0e315ad26f6012838d06d52696163825c84b32cf412c8af5134a26f4225845d0dea2afa4dec58516462c042e7836308b21b3c1de8ad704ba0acc06f81e1157e07c411f49a58abe016c39c8975134926ee2e585cf160926e60718ad4935715f41ba89168b5f2d042e58b2286f30edc1bc83cd05f10afe2af855d0bd216bc328420184020afa489c3e10b4f083c2f944b787a60be212cc56104b226ac2d3891304b612dc5698b1301be2aec01280869227161412d825d0e3a26e402e855f137626641db851f07d612dc26e812d12262b4c17c80df1576005408f80f893770ef44db84589373112c25b8b2f08ba1bd455d49b7960217345a0468780ba13ac2a583d30d0d26ce1ba8b2a8b4f26cc12c805d04b60a2c14880e101c62acc56c895915961c744bc814b002a11344d4829f0b9a035c2d38458936726ac2c2857f01c62b5456783f511e126c6226844f158126ae4d58af104b612de02e855f09da12dc49f844907f21a0c24f832e9357038c56442598c6e09624d1c35f00aa0d0212cc55f00ba1ce44d1825893430a2c12d42598abe017439c81ef06ee09641148201134126a60718adc934b09744d1c25b05820ae44d0c28b053d1ce60fd821903d515562aa873882d315f40b4490585fa241243ec02b10f90cbe02c832e91bf164446f459d8ae616723d8c0690f610ad619882b48d6b1ad436047858c0e1e12065c24101951ba62c086e889670a8c259499f8ba238c2092c00d0249066e2bf819a897315ec25c48ad8b0222b24b1c02712c526762b8801d08f2393248cc5d1123108fe00a823e910b0174442492f854a048a354c6a90ed5152e2eb854a8dab008c36a46fb8ade1bea2f8c0610be102de16380b6874f173c1d3445b80ca116a480c58506b9209e2c1882690f3164443c44b7866e12da311c4c70c451bc62cc86f091e3162c480430f861e24ba460c30f11e1104e2cc84128fa7186c460463780ca18da205c2b108150d4e2ed835285df0bbc286c50d0d45176619987d2857f176415f45f9818e096a065c4190196023c2fc46e989320d72368c24304610f1e36886e9078d266602e83b8932f1ab434d495f80c2257a4c8c4a70891263e1fe89288bf309042fc498788d6111a4c2c16f02e204e24c1c5510a8e0cd419883d8922b083c48a496189aa3792375c5d10d311b4e4b0867289371b4c375849a92ff0a4c738497d8b0a06724bcc2bb04b925c615c825c92cb07cc0bd47b38aca05b60108e6282d30dd43d9407582d205b403a4963844606aa4b0c53d0d651b962ed86e48c470ab4311867692bf175411581ee92b7399c35e88be92af16041af495186d610741b6420d8ab2083249fc3b908360eea49dc27304b924e6009834e926f14141ee418b812e0244282818a923f0e0c48f4935858e2342499c44b020124be29786b2844f13b42244217844e085c14f476d80321db2496c25d12570a8412f488587a20ed2343c5d71109167617e81950d0e223a1d2c41b074a11242ce84469253174c1dd4927801a36e23cec5890f39248e2c583810ada170248dc17502e20c7c2a8854706520f6404b820902ea05c400b809292331ab4735491587fa0312489c4ed12d924466f6817a921f0054049490d8d72173c6ea490b8ad6199c2e1490983e205fa2eec0df128510862ee85bc816b108405a40c785520a840d6403f84f200fa062c0c5000a031a482c2bb053d240e09a81198a120462480c38d004a0da247dc25b11f30b7c12f44b386460c6c150820b031910ae028804b097e10ac17c4143848210640a144af896614e4257454386620ccc2a08543073523d619883330a7614e41cd48f18a5e058a475c6071225239e134864291c7158c0d781ad04b6097c17f8245055209dc14f48e1898a12f41b542038406081414f48df86da17b42f785d109c522ae30288ab1ca11d5e01385930ead23762c685c091b3174c461c3fd076d23060e18011004615bc2c688a9115f064c07581ad060a0a8401748a78aea064a2cfc59f06da12fc25648a58a0e1a8a0c1c001030606aa451c1eb0006001445181aa8a9f164c2a748a38aba064205ac247016a037244ec5db060a0bf41a948958a560c24359488d8bd2222e2f987f38492394215ac0ef0a4a0ad425e82f88d7b147435e47c187820cf23ccc3c10f320d023d8c5db06ee07ac17f8245053d1e9e28881188f47143c08c429983fe005c14c82a903291e262248447097a12c22cfc02b0b3d1dfe00881c30e7d1dae0138593045e06ba3aec50b05f11cfe0c882e703251bee0e2858d032200040d646f180560db2372c069076d1b5607581c30aba06b2362c0110f111b0e26086768d83166446f46a980c2088c01385d50b261aa406742e183de0b840f546bf839e23a235ec4bf028d1ad62cc802b0d690afe15f81ec8d6b06ac34f81ee8d5306ac34fc1eb05fa1a1e151867e8d0b07bc33f81ea8d070c1c29481628d030c040b143778bb60dda2d0c7530b4119fe12582e1053d19ee22e833e8c730d84203461b82ea05cc01180110c3518de0b78171058e04d230dc1c3009517c60ba816f0be117ee00d817102e6))) (q (q (ReplayFast.packedGroup 6 0x29d42ba8a82933315c454149819a4215c46bc497792ee348c2b68d7292ef15ac2b88d1e92e715ac6bc496b836e2592488c1b71222066a495c92b0c31259e025811b00a1258e227844d1771256e2b98a7492b3093c728493f8f5a15d4694492b9b8606f2480c4f1077522e62e68c828d3b0f8434e488d9a5e15ac694488b81a20242064c0c9014d1a7e130817c8b73157c2ae888c844706dc4be40cf8abe157411185b912c61a7c06747ad98a215b463c4787872624e239cc45d1af11b9e0d086c1896e012a35bc247053d1a761078de08d1b157c2ae86ad11162462345c48f06bd198e2bd857f18c230dc149876a8cbb113c1ba833f1d32123c1ae461f851206ba28dc225035d12de09184cd009d104e1b784830825012625b804889fb13f42c1857f167113f6579857b15ed13ae4dc8b2a829300540a444b7801a00943c3449588360f62244c55f0582097c18281ee88ff0ae417381ec84270b9c104407b800a005426184bf01f601ec02640498426012222bc2ad0ced114e55c80df159d0efe4dd8b290b9a2bf21d6c17102ea0242109c05904260c421b8c28903510c4655f82f781be2b5a109c0150ac206e2100c447089212f424041b5839a06a2057c2930351022e10e81a880930124131808b162e2cf457a831115ca11740da80af157e0dcc2af805b040225d439c8494815f112c57281b50b0a111c26884450906098430c855b1bce1d4c6e9817f12020cec05782130d722c8a109cde515f902be0f8855f00b602ba0dac45708a611742c2844b088e1344222848304c2157c2d7861907b60d8c2ad8de708fe383c3a98dd302fe05f448081f1036606d419d837104262c8c35c8b00842716141af85af00b607b40f582b3041e1b3417b8981158a016c1df8739042607b2188c44b09da111a17bc68d0d161adc28d82f70d3a25cc188408b962e01240458ae504c2157c57a858512ea2c8c1d685af0b9e2c0402d87390402122424ac26f059238ac45c829e89130a0c164892a875b116430c83bd1bce05fc0f88059001a026456b814b06f3037c55f408b8116098a109c2df04de0a7a045cae515ea2cf40248261067215dc2cd805d085e157c4ba897712e60e940068ad7075a26dc1098739011609bc13a829f0582227412f408b8b0a0174130855d01160de40f882e702fe0a0c383828b1346120c32a437980ba157c2ae81eb06ee095c32a86510a4e127c2f38378875b161422c86190ab6379c6e186db134605f419f861d0c3e12642448495036a0dc433184fd07590f9e10c829e879b0f34576857f16290f362c2857d15e50b5e1de82d6864f0c1401742b787ce055655d80df15a5022e1308659055a187414187ad05d20b9c3a3808a825f055404c4081879a12da024c08104c60124193812e84d70bf413540f98aba03e2135c2ff0d8104be024826304d6020207cc49d11c21112024c65d04c602042758049025e03e41b9855b0ea62c5c56b83390aee11142318015122614d412d887b039e2cfc24c835d06de171412d828904ba180448240f980b603e2097c44508c6112400a891310fa157c27082b681f30054489855f04ba096c14482c10dcd01260248441002a01640a5813b026e03e4180812e8aa70eec49f85528093012422384c30a3a14d425848d38a6e14e42404689804606b2020c023008113ae040826309d60ce42bb825d04b60a2422288eb0a9a1314263868889d713ac26084bf0a9a0ce42bb825d04b60a24344c905039218042e244eb867213aa185c30b02c513ae29a84eb11a5197613180810d120c9c32e487d802a11a40aa8100864f005419384a7067221f42bb491382e605c407c43278056157422286f112a2112423488e10a3e0c9c17c817301f11976040868904c609ae19c857711e20ce43f488eb04d6000c12d8289024600ac1b0865c91d711142248503090109ae2b0802b04d51fa624e838908251dbe06f8954856f0adc17c42e1844a0b82373c2b90dce085414f46898d1202023a2c745163615ec58a47458b0215f459c46e7857207ac0fd829e8d1314d458b8581167d1a1e2ae86550ca2130c29384aa8cfb08940d5465d839e014231dc3f50776256c1db45358526096a28ac5030a160ee2040c081162e098c0068493804a231a1f3c0e1157d0f1e2e783aa86e72c8c2e78b0084c7270c5964259893a1112040cae504b202041318b3d08ba112c5968357088a111c28e84b10986012455f42fb86ea240215bc05d07d60f341db426388961bd44d84081967a2bd40408213167e14542c2855b0e8e374c19f8b23165a098c24183590fd1098e4758ad684272cfc1b98b2d0426126456b421380ba16144d187130f5a1edc56b897312ee0a1c15b86410c86067417d865d0d4e06cc34389b71682076c33e82130c3e18ec131868886e701741ce85850abe0f6c2ad84590dce1d4c3a389a3077a0dcc19f84830932124c1db837107d60f9c30f897712e613f41e343e78abe266402e83b70a3e099456989591566111426b846305f102060408b3f07ce145659185cf134a2c0227ac2c904b90f9e246858507b6156c22c87710ea610fc1b988ad06be13d41b8839f0a2a0f9c4b589670a6902062c2855f00ba244c246876f077a0d043a087451b5a1dc41af8081087d1dbe02e8999076e13441f0876f087d244e0718ada8a970f8447844eb8a3a) (ReplayFast.packedGroup 6 0xcbc04b481f8b9e171a2d1c17102e611b42d1481987021b1a396c57b0e5920160338134814b05d40b7881f10ae20140398811014a2062402c17502de05c440280a51001215e0b7817100e202840378852903f202c0378856901705d40b8881f00e6202a6dbc53f02de05c42a38009066e26be2798136935b017c09b41a9838a16340d449a78b9e077a486c3bd1219262616584ef1309260e4c189a692f71e2c48dcd990dd921862fd895490af05bc0b88861013e215a23bc3331c750cbe23b897b135a269c197891a92f711dc2fd897b1307037c4c4497b923611dc197895581be264a48dc31f0652082c02c891a865f07c40ba816f02e20c7c194801f04160164049832f026a0ef426882b31219244629f8547059613ca47bc97b08ba2552464c21112210b3629f816f02e2151c09b8135059a13ca412c17102e6244c07d826108963a1a041c63701051cbe39783408c9b15444644481850e23da1ddc0e3129508f6071896c81070c7c19480830415023619a823c81070ce4046808308ee246c4c18db7077636ec6dc43bb8672246c1dd8481135e0ce448d83390776266c240c54d0a8e17ec22384490902002c710827b004a096c3268824865f153429f816f0aa20cba6ddc33909da246a6dcc339133626be2a681710a8e05cc48980fb050211ea4cdc99b1b7203844d74db981c6037c4ca4db78a9a14fc0b7855107620cba23bc31f06520822239c47308ee0be2517c56f145d08f6010823c9b6b09b412d44ad8a4a12b26d9c4790ae218c264ec27b0ae618c2451c575003e074464e805286030c044514db19b1e048a47cc29311f214d2057c597015d20962248447097a149425846a18d421a9426c88249b5f12c447546c3939214d4311827b0d8611124e4c6750a8a27226d5c1ad048a06ba6d3c1c7043623a26d1c02b043a06ac12988de9b3b0b946cac6a1114a21b43514d938bd60ffc3594d918556096a6c7c4c3099211121f3c4c907cd2dae6c88b6b08af130422b4d598ade3a3238cc3350e311ade18286b6994b0bf414b442d8aea06420f5c24703d50956216825483ff016c0ff81e68b3b09ec2ce42ed84960bb264ec24d0321318612b8449088e03dc09c813b00be1a0a1d6c139064f0ba43d1412f80ba0eb417c8081025d02c615080b1064e38aa145c28b04de096a18cc25b04ba0a8c18c4c378ad611bc2238445141a14743be84b09843162c2b44bd78ada0e3c2e04bb58a06148417c48a7843a07240d440db81b6075c1cb805287cf03d4091422984520f9a110c5db00d20b0411081ee8aa7007c45345158a2a154a5c6c26d1341063e13d8573031d060e10a818296d70a4c2cb86568e03097c380825c96bf04d4451c30704bd060e0df81f91146158c2af818296730b1c03281e684ab095406e4b1585820b2435948a383f208544514b13800209ec12d859d8b3a097257bc445000215c45644249860a092414f4af3838a15bc0c980010bc222a23bcc59107fe1de22a9c4bd0aa52bc628184bd0a3a0be2564cac91c991df63be863095db0f041d44ad3829604da567c57d06b92b261aa86bd088d2b0628f82f88ebb39341a884bd0eb900fe0ea803e911f0a044474a358afe28d2503c5730ade33e2024c06b009101ee25e807a8a6715f429946638afa198a075c02301d519b62c5866c874b175c1d249e3804e281a0fec01b03f912862ca84a08a37164c28d42e18baa0b82092c02102491c560098714937b019c4f1490180ce2402354c58b137917c635480270be12af600680d10042013a55cc335005208f2559c14b026928fe1998dd0947b08942c981aa947700ac2cc8a070eae28e612988aa946f0f7c1da4a35836e23da519c3f51ccd060e0c781830321033e01385f1019d22be2b788ae8d1316340e78688946331ac2e78c46923b0ccc48e4a2f83aa28b60088192819f01840674863866a218a4f1c5d713c524062eb890094531904513c36f0cb2170a512c4bd0ca928862e98e30915f16344574a1f87c21d8a50dc5cf0b962fba50cc3c114ed285650a8ce10b9633d250ac5cd0b9e356a330ca130cc23402509c5cd0b9e35a2508c3c114d5280e472863094032804308860f1a0d1dee501860f186919b61c4866d0b7907f60fe877a81d7186c07546b5844a175435a4a0f877a0ed2506c6670c610bbe31882ef0c591dfe6ad860d1ab103ae3bf88ef038603ac0d6819304860c14063829e9417100c47848af915207144574a09818e00ba503c403045e237c3b54a058c6618ac15685448c77174c31d4a03984218346114a0199e6183467a49fd8cb2112c31849fb984a15bc5e849f595ca15cc59e465386de194a4f9c53b07b127c659a856b167927be6a2856b1a91100620083f105f127a638387238e8e374c391833c93cb083c2f649e389e20ee24f0c049149524fe577857f1641189631286969233034404944a189420e2c1b54677854e19da2e3c3e50b8e1bda346cd190aea31a2302c9190d1a180c30247ad8f5a15bc49f488d911a15c42b68d8093bf31a42b98d6493af31142b98cfc93a3275c4e849cb939630924eeccbb0ad632fa4edccf70ad633f24ebc56f0ae636024e8cc7f0ad631e24e6cd5d0ade31a24b9c9731ae1272e2b58c2a93772ee42b58bb49373038c60949b19aba15ac6b2492b8afa24aa0fbc1f71bc119762be865c9347)) (q (ReplayFast.packedGroup 6 0xcc19541098066051a077c03301dd041e0198320820b00cc17c410380660a7a051c44d1b8d0286440825c813f00cc2ae836d0a3e254422280f9138d020e1e5808300060eda041c37d07960edc1a88005112501ce031898e80e315643cc406f80661654281847d094e2544560836c80db03740bc81ea806705c40ba808300da0064019895e80db26d40718a2300da15442a3889b07b901b631b8083136a0c7c036816b0b461dba036c06d010626d40c382cd00db186c18f854d0a7e05d40b7817100da226c255807100e6041c43a885900de2052039c17502de05c40b985fa80e305d40b98071047a1ffc0b88173107e01bc4254071820626d2036c9b50a9a14fc0ba816502e215441948317065e101c0828071013e056c0ac80a1046201b408480a3096218d4039881d1006206c20484ff0c92192c41182db0d7612ec39386aa80e718d40518105136a01b4084817502ca05c4039880910520b640d086490c96205c4188833053608dc35d87d680e705d40b880730526201a051c9b5020a01b4085817502e2028a0c3c5a30bb901b60ba817300da081c0c3461b82e6020c0ba8714863f05bc0b8805f026e1bcc48d89110de60cbc04189b502ea05cc2d180df12860414081831e80e305c430d880b00e201bc42d4107820e26d21efc58b1c450eee2ca864e847b04444da40478aea011a0b5c23d136904be009808c814f099c34540838776029c0b580830a9a14fc2a8854707be04bc4ca463d80223562097c015025d05ae0b583bb8c9a029a192c46f04fa18ca18fc06d030e01bc103c0730ff5061e0ba817102e601b441d80710fed029e0538187136a26243704187814e26f410380a7030e0cbc4c4817502e2025c166c3bb1369061e0b78171030d081e053816f02e2081c0c3c065030e0b32103c9b5065e0414103810300d9081e1e08a16820b0414365406d82e205cc41e817502e6211403687fc820b05d40b78171020a21540368812820b05d40b7817100e601c440040a7820a218408280a70c6e05d40b88857128d041605387050c6e27ac10383c1020a134405387050c6e01ac397800f1305041631b89b5064a05bc0b8831f06520c5c0b98985026e000c06f81050c7a262a382c0a7136a18dc44d80e313d91bce03188d88bf721043fc806f1071081e053863713cd029e4da817502e2076c05382071292025c197890f13ed081e05381db040e0cbc4da817502e6037c4c685fb137e07cc365810310861fea370c0e313f11b2e0ba816f02e221bc429806f102105ae4da80e3113627e2053c6f3100a081c6db80a702d625a40108e63136a003c4aa416b8dc2076c19783c10d961c141d3876702d61b3c70d470582ea05bc1f0870510420314268820f1c261e4a382c1f3136a25742fd876e8d9726d40b78173108a040c437461b82ea05c441688a100da21920b5c17502de25d402f8021017d029e10386e103b60cbc40286f30a7e154404e80a7041e084404f84070b2205ac4ea802b035606c4365861b13811b2e0f986cb12c9029e4da81db065e01ac05380df07c205ac4c985fb138221c4382416b82de05c41e0816a8dc3173c2e68a1c814f26d40b8817303c602a439081030dc2029c42180711b81210e0b88173107601bc4224207900a01ac0ed86f3136a0ca418b8173066a230c4898915128a0f8447b80a9040e040c07180df132a226c033885f03e636ec1188842928b174c03383b6922b17344da889b01c628aa489c33511ee0844489899500ce36ea489c9b501c6226c4ec48f7918626d4071889b12d9081e0ed831f0652081a461c8050de605d40b788c3122a23da103c2070bf62652461c0630b92230a47bc1e30e3e379c4da80e301be265444d885f03e605fc438c261001e244a402c80510c327144da80e31136252a402c1db02ea05c41978097129d1bce4da887100b21bcc40289450bf61772402c2b3130a201412e887100b2000c032889b1236134439786f313fe0cbc43085cf0782266c4ae85fb04f623dc6e3499b82de05c40b5cdbf133636fc4da817102e6040c0b58dc180da20f26dfc9b502ea05bc0b9881302061ff2430c9b510c227024ffc9b5137e17ec4fbc0df13191bce159898509a22014438800300b2019444d891b0e5e097437989fe904b3a243af46f380b209844a7889b09a226d40f9817f0e0e374c3c989690de625523c9c3c10d711bce0f9817f0e0e1d1c44d800300ca14fc02c81710aa205cc07d8825089611041e0833f143a0dbc2e686f30e091cbe0b8817313ce27dc4a389eb0b960f041d4875f1b861cbc4c14705863e0ca40bb81f3040e05fc04f8705041e1e4a438c2b302de05c409a48479bf21e2a402c9850a7e05bc0b88547100a13ca082c9b502de05cc08288710206211a082c9b502de05cc08781051081243e0ba817100ba243a6ddc00f037127160ba817100ba024c00a8994935b0ccc2ea8e34841b0acc106499b90aa01b443749959336226e0b781711135246e0b78171123525064a081f30d95257e31b832f1c8d246e02f8134913713b4033813690e70b244af485f938a17ec4ca482f8baa1e7a410c16f02e226b2406c1f303c9068e3a884a90971029648d8e18814720344108073105d027e0ba816f02e202940d1809f113601b442f409f813e028c439494d877a25326dcc6cf0f231bb43c88e1890af) (ReplayFast.packedGroup 6 0x101448940dd820a130c06e825102f1246e1fe8900922b2c8c58683c11495042e085844892270fcc08242ff85fe00ba488c5050a3a0412487cc0b182e0f9456d49058b2a129c1b345a18b4202f247fc84509ca041223fc5350526165c063429584b6111470f86570b12188a0f7c5d50542095c23f822903dd07b603282c708b61aac0f6414d89b611a42214135829a0aec09a428d852a0a3408148f7801e055a138c27104ee040a479c00d147d189e277885d0e3a0b2c2e8862691c7238c5b380df17a1238e4618c7311c631fc30484091905238e4618c7311b311bc01e827d04ba003c466c12d020103f613e825d0bf603f401e48c381c62f42044c10d0f6a0e5431e8a2f03aa022402983e785560f9a457c10303d607440c648ad84e22682450c2811bd5227e01488be913b160c6de489b8e921c243a08d97112725f4498817c8d930844364878a8cdb00ac2cc81aa8b7b052c72342418b160e042b685bd0cda19a4263824085b70e0416d46dd80060cae2b8832a827f1b746e18079068204fc4994675969a19d45ac445d88ba2d5c5fd844f183d11764498b5108ba2fd2449c451089a2d2a447c5390a8223fa33ac48d16a1133e374875301790c1e18381028563133c158867490eb3104623844d18751a4634888a490e314ec2a484aa90df03bc1a8415980320562432c3cb020919ee1ba867a907720ec46848618afe06dc3b7485f84b6031e063825e90b70b34215485980ce138429d8537146d215e270853b0a6e11242928a36817b160405e408387d2020a42ac89911ca3272063cdab035e031c2ce48538ada10aa425c2750f0110360a5840c81fb110409680fc8f430c8c3d085630abe153412985c2908b11242238843894621062328104907f181c44f8784907b00742ba883b84f220e63fb825a9067174c5198591000a0d9c2a283b690630dd474d82fa905b11ac00c8571063d20ae2ae863090530dd4567434586ea1bc417d42db8ada0dac1b483450ada0b6a256c36b095a0da2411c4ed0d6910b62e5842c87df0ffc1f748218a16041240ec5cb07ca10b240dc27d04b51cfe39f820a902f09e4468800b04b615843fb481584fa202612e825b05660a14052468784fa14d2205c40b0d0d1f6602b87d8861b20141868809043a0aec08148139af22046308860f1b19202e4058d370c22348a405c6090c16349a404c30d100a0874403c93b020520161448db490071524720407f839e01fa400c0010fff1654253851f889211141b689510a3e140c47081048ffb129c47547fb8a3e106c08242db8a4a0b6a280c56d00261aa43da850111e212f42858525068a04123fcc33318411fde17e819503260a8c0b2463b898e289203fc58d11d2008c1988395002604340278427037202ac03f863a8f4f36c4264892f1b211af630386bc86ef09741bb825e8c8f111c22284d7093e0412171c4ed07a20f2c1e7806708da117c08282e3044f14a411342e3827a04dc17187a689970a9c32384ca8b5b0cc400e899d01fe097408080350255132e2d684ca8faf15ec303865b11e51ec60f989a686ef0a841a98377113a00ba3d2c59906c91e6600d888e8ee30fd4480476f9d0a05f23aec581184d1cbe09b868102751c9e2f6863704711c86382855a8beb0f942fa47158afe351a382c7530e8e0d74378c483119a0cfa370c5cb1a0901563a9874706b6015419e42cd89da0b3422446d389b62142365c89f0c39027e04f84488d6f0dd435b81bc8d7b16042ad46bb9d362b3a166c55f09da019c16646b79d322b3a312c55f04ae189235ac449059b0b3422346ab84ba24b4017451380ca02c673880b11349103e1728513081e04aa342c2530546040a187c71d061d19fe162869b0612097a326c0050002026231dc24701b918de18686b286ab0ecc1da855f00060d52120c56d103237d44918001055e1e843994143897e0412047c143011e090230dc5590aae1e0a019c033113117ee23784448a8b142c2118104898319143d044198c8a130429385448483106412045dd98ba33640f98a8a8a8b1b4c2a245a3894a11222cec2df05fe040a2a9c61112c110b630884d51bb50c5e00f802b0b3206ac1b28553085a0c1418b423780ca08da2a8c45f020915362af85630f49151e2c0860f04ce22b20cfc19f1b32269a15ac46b056914fe1c281048a2b131441543ef87de041227fc4a3020912ee12785ec88fb2e2c4b18bac88e707cc53b424184820332215c01d08da0c7a204c4ef1ce2318438e44078b321bc44a8851f020910060f9817e874b037c5b841cb8a4614a422441c7838e072c08143a38ba2265a1a2c41b065f0e3c1a8432d8a4a0d4420d82da865711ac18f41598ada0d441ea81588653182c37b874b0ea236b46e1877106f60d041d18920863f0c7c222426b84be096c13582df020500ce019859c864300cc589431f80662b2218bc03314110be601986b6845300cc11442db80661d7216cc03308e509260198248859b00cc28a42b580662bda058c03301610a7e0198bb4853700cc578423d806622ba11bc0330d69085e0198400840f00cc1d2408180660202101c0330c7507ae0198202830f00cc4824179806610aa0bac033042d05ce01986bc82e300cc471416f80661a120b5c0330f610596019867e82b700cc15a402f806600ba0acc0330689051e019832c8217))))) (q (q (q (ReplayFast.packedGroup 6 0x160c143829d134602ac54186070ada0d8c5518e0f0cc90a762c180b501fe2aa455186070256112c22384d10a96376a095c39d0b5a2a6c53580df14ae19242048a7d0cc204ac5558583050e156c1b189710e8e0a74525833f15160dbc438412b94d619241ce85ad1536037c52b84090cc204ac14e8a8b0563009421d429d8d9e383c3248a7d0b5a2a6c2c2879111ee292a095ca6b0c920e742d68a9b01be295c20486610ece1d241b1833f0b0a0dbc5458905053a264207fc4bf01fe2a2c1ba857f016a2aa43828a6b01be295c16684090c922ab433086090ab503fe05a83390b3615dc0088aa90ac2009400580ff155616b454d8a6b013e0a1c06f84830e5a295c0328101859a102433040ff804a10ec25f40b5816a2a2c0128561056203fc52b800f04fa0404095825c81ff02d4545802501fe29dc15885a50c2602a42bf8a8b12b629ac04f80fd094e09843508aaa85630ac421845a581c22a6a207c0df14d503fe05a8a8b004a18fc218827d04ba03fc158c46f097d03fe007856b0ac2040407f840f056218ba25fc11b14d510c653583a181be295a153c4a308ce041205ac5ad153602d44b28a77004611fc5358499155502d630980a906ea02d422586ba816b16b454d80b504c203f6223856b04ba1a4415340b58c2616b454d896514ee008c22284470a3a10c444a80a906ea15f41ab895b0ad615740be81b1035a06ac14288290d6e05a43a884a908fe03f41448aab096236c43208549097e01442d287f300a60e8405a88ec912b184c05483750e0636b4567443192c62a2c2188a770046225454d860f15560a4c4c4489592c62a2c2188a77004611fc44a443192b6184c054843111262a6a4b2c95b0c2602a4449c1b71126226c3aa83448863184c054895b036e0dd4449889b0eaa0cfc21882fa92c700942d68a9b013e129c44acaab0c1a189c55646a1836e0a1c3b7468584e225822d6c0e314d5046e0718a9a815726645544051800a000c028804b0156091c08d43a1877a157c1f083a1076e2a42210c55f08410bae35082eb0f01146e13e85ac82df0a4c0b78e33000e146a1d6c4e307590aa62af855d0206223c10e81ab0d0a364a0b7c2250abe0a4c057851b04b6097c1548005058205ba1d6c89506d90bc62af82cb05e2017c1d6488d84ea25e234cc02911890c9e223825f04ba04ec630832685e3102416584ef0d320bc409d480d859a25123dec60d0f6317344b846fd81c2295232fc3e50cbd081e03382068a631fc44c3848309a2171a0b6c56102d90eb6223844904be09743418c61075910ee253809e821f2a8c2b78a74815326342988963015227744e580e3008225ca054c9a113e2084437e89ef0b0a10ec3668285131e26c42e783e504be0acc054810f139510ee4c789b10b9e26844f886fd13de0f943898d970ea6374c1bd835f078e10ec24184d1089225ca37ec0250a62258c2b08087132914c629886fd004a27ba37ec9d10c92276c0f9898f136222341e089a113e20f9440683a705661bf43af4531931a14c44ee89a113e208443d84531931e26c444683c1134227c44e887bd133627bc1f2864913b6259429883a693372744446898f13621ef44cd898c8f7b15740d881ab041e26343d8c98f136222341e089a113e227442ae85cf03e61ec43de872507ca1c8c4f749b5841e1ec24d0c561124e258c4d0898d0e4a1c1c4c789b113a2269e2e786f983e61be24d0c98f136215844938963111a0f043a38dd30682112c32489db0d7213443ed844712e5266e2e7855d132f0f044f48964932b26ec06f89ca9327003446748939c1e1c24449498f859a25cc07189ca931b19244ed4963955215ac55146498abe019424481ec854f111412d862f054e19244e440fd8ae615ac13e803d0bf6258c07e825b04ba14746c7869109621924317498b80320f541a749898aba217a2cec4c312210aae154859c805f0aac0174985968235341f28d6893070a8c154825a895712fc255497d838e23a24bac2a51b2125c62c18df30dd925b602c8ab2919f0cd446749698abe0a4c58a890d83d2041c12e40918122024c0f8890c92cf15bc6a2496388da11bc2bb494b9bbe03140008127012518fe2ae894a8bf3196c303863e84d700ac6d585f904d5115e3568e2f133e115c32849618f02096c144810292bf097c34c825d05d60a8408143fb87f604124aec461093e110a1bfc37f093a0daa4aacd790c1235f24a7c3d7069d18162e685cf1a39085643884030c09033e26b810480b7033c2b0800f1b76008c0e786890d7e016c182821512ce0474081827512e118b63168633098e23924a5c02b0a6a031e14980c69073180474546398a4a18e2203c50311c2101a1b2c1c506c9188641c825c88af188422b4329889a0ca23bec4750ef91cb6303872c90670fd441945538b96154a4a4c29316d50b4601482d0902f006c40b430f85260c3a2d6c4790b59101e0158406928f0b0c5af46c3900a1b0a447c5931b451fee44787fa8b7b00542de48118c1620424a2c3351441221e2c888868ef317443bc494384fa36ca453c58d114d24ee15c893a81d70044075489f8ad62832438c403113d1a4617286908ff714143fd4545898a151235fc58d0d7d128601284a08bfb0cc42fe42db8b160b6a14dc871053524ce57281f31495244e0f98b0081bb037402641798182) (q (ReplayFast.packedGroup 6 0x841c880d5009919be00083508cb315c45028507130d1956232876c8ca339443f982530cd9180e08182290c0617b2322c37d1c9a0d3400086448c970df401287bb12721574322c41b0f7119061c88104879f0f3c4324123925e364409145178fea0412179c39106a10b3e18283090bdd05762e78211033e1bb40528343059e1c4c1798dd3078e145c0ae43458b3211141a284488627162c4a8831306d518fe2cb8991094e0d14222463b9c1e36e231bc0e317cd18960708b548c3b10bc308877a8bf303845ad45f38c22038c5ff45b781c22d2a2dac5bb1471080e03382028b5b35f42e68cee89af037c5d54203804a080a214c0df16dd0fd6067844684b309641fa859111b616d4002892909c2110441942598ee20fd42c885d304b214ec21488bf120a00142d683b6885314ec3b883f50b22174c21485ed04721114253863684b3096422340cf89c2033a12cc4e109ae096408245b587ea16442e983691466128c2208545076516b621287268b4f183c3038bae88fb03845c5445188fa169c69084511a5d169e2278738897724cc521891315bd0c4e1c481048417174c3cf41c19cae12ec10540f3860a0bf418a831301e506fe0df81c10205168614486e68a9707cc38487368a4f0e0443844bf81be2eca209c7d708261cb225bc27b193a226412e889f0cde32920b8c56b005605c43e28289051e040c138825d05ca18ca248cc09089a300a22bc3411d0e1d0c1308da9109910ee13e825c886305fc74387070896374c45e8446818f0014063440787aa006472e42c58abe0b1412f825d0612189444043a1891a1bda1cbc6070c1e348a1aec60710250be60db860d033906b62af82b91219046e24c83750b41043e5308a1114c9014601189890512157421888ef03860044028810f04f209cc17c84b6821f1b1408a825c81ff016c08789a314ea03fc53b8a6b0236157421888ef0386014401181ad1b1e24bc13c88d1022a1b121a3c0e314b90d16015840683470a1c24c81a305f50c0e07180e114990bc644681c6857f038c530429f8b9a1cb20cec61906c6379c707817d1262067214ec60d0b960d8a095c25d04be1c0415080db86260a0a05ac4e109ae154422240ab8af617e202dc0b50b3605dc2a586130aee016c2b080ab149600a4731834710e102ae055864914fa152c05a805b0aba036c54885cf020229dc015863f04d62aac53582850e5a120c248809f153504060db857f042237c2055c54b0c12182c0558aac81b7192453e854b016a016c1668a9b0c16036c53b81b70afe08446f885cd0ee22ab206dc0670056080a05aca6b016a2a4407182cd153502d632083390152184c0bb857700b602d42d68a9b004a10ec5558607053a04ac2e5844b155a21e40a340b594d6016c05a80e3015702ac54d40b594ee18fc535855d04d60a24147802b01be295c44682a8815713bc178405b897e02ac05a8aa9053e2aac05580db151629ac19c80b502ee15dc2c086070742003c02d82cd02da10245488a4b0cc217d2055c29f01b602ac5358a8b15062aac2b684991546008c4c482850e5a037c52b864902010a7e06d8295804611fa111c0f70f45036e53b80db1515086654480e314c5036e06d821904461c4c3a98747097e0d1425f80db0432088c38884a90e16379c3898dd30ea615fc0db81770156254c309859b0ac215dc52b801d1c4e11b4268844509060d7c1ae84b906de2aac49c849f077a24441e58a9107ca1ae452586d914f9036e10c8a770b5a2a6c06d829f154615b454185ad1536111422580a9025618244658aac81b716b454d8a8b0b0a02a42af855d0906036c5558607052a2ab41668a910b960f6c2ad836309521d4c707864306be287c366429f859a2a4214ac2950a4e12c425e885c852b02a430984ef057d036e551856d1506120c2d68a9b0152036c252864b052a0c0c223829f0b0a0d7c1f0855f0c120e5c3668d9706f6172c54886470bfe39aa1cbc58506be0f842af855d0b4d0c0e2c2848306be0f84309855f0aba112c22082bf155a18241818d970b4e1b32181c74106f60d042e585cd077a2a443728a7c852b129424185850c26157c3aa8dad1c1e1b34107829508820afc556860906f6172c2e68a9114fa01a435a42bf8abe0bac34a4295888e0a5414fc4ef15590a562af855d0c120a7c2f94219850a115c53b8a8b14d60a1c55580db954616b454d8295094a120c2c2825b04be02a406d844b043239c45568609057e0a7e1f0835f1b5a0dec2e58a9107d6191a06dcaa30b5a2a6c14a84830b0a096c130825f0152036c10c829f1ce22ab214fc55d0ca21964304861d0f5236b41af83e1057d086622384d1094a0acc2af855d0d4e1a4c3228aad0c12105c2e585cd152229f4323839707d617fc2f685c504320aaa06dc295093e1294309825b04be0b7c53581770aba11041f3829f0ca20c0c06d826f0741036e141810308d2036c082429f87ce184c2db85b50cd60a0c3cd80f7000a0084397429584b6097c16f855d088a112432a829507ce18ec3358303053e036c081445794ee03fc22b44d38c12173430c4457850a02ac26986070c12166c2b0855d15562ab422b825a89a715fc0db828504b609843248e7114fa2ab42e684d28ccb003c0b64641954615b4541454b815602d455444318ac200440dc405191de070c028429d94d6) (ReplayFast.packedGroup 6 0x11f4410862702fe374c6f38267072e1862410c1f305960f0441d447d8b9e1c7413e858504c211f40f9817f01c6379c5fd860b0c3111f60f983c110410c0e3758cee854308642c286a5022211f418181111ce20a1438e82610ede06c415087a990ca294a181c1110d4a086423e81110b0a39c4142871d04c21dbc0d882a1060511f602f847d107e0b2c1e0883d0f3f20dc5bb44df81c21ea210cc6a50222017c419891d10620864092c00f0e3a017c3e6814b024a034426f84e9128e391c0498105020e1e7a418c05f123a0b2c4188d0b19aa0f0441e48318e3a017c48e82610f8e0f04418852a90671a94088883310820444430886511e6037c601486581be299a430cb9311e6294a426cb8311e6293a420c0e10222210447980e3169921060718a4c906711f4419883f970e037c5fa48338596017c1e08833106e20f60f9883b8686189c26886df112e04ea41bc0df17c920ce5058b9288fb11f438e826101c20f043d4883183e620861a184351d0d1ea60718b488f3f108c55e470f81c62fca35dc0e317c50a86068800d1ce21c74150867980421b0231bc0e101c62d3a313c7250e0e269a1cbc3971a490666142825f04b60acc13081991b3d141e1078d9e89d7115c43b834287470cc46fe43a18a0a0f621a1c5cf15da1d7c3b38de70d9e1be2184c1b70afe0f220c4cd4310a62e5a088c1890221099e2e8858f0d5a1c3c1d141118e3a39c41758261050a044443084ea822339c4142871d04c20bac4308d710bae1c741308e71050a21846ae82cb0cf2099c2e781111a8a11dc2e880a90c26182c44089710d5a360a133c5130e3a0984738828510c218da0c4c62705d6098c738828505d60b2c28986790612161408885d10f3e33bc07181890876212c2838cfd199633fc2468328831303845a4415d8742183c133411187ca1614108815d031204441a143099ce20a1438e82eb0596144c2cd85d106121ea42e78d4308ee1aec05488810d5a1d046bd47a98ba20a840cb87a919a90c2638e8e710596174415081970612174421d86bb0fe703845cb47a98d760c22375c0e317d1189e35282eb89de189c16582eb0dd51a962eb8d550bae26e2184c88106121ab414b44cb95aa2b6c3968ad88943173c0f1447987de2412037c06f094e165448f406f804a264425384a100de111217ac94308f2206c4ce84cb05e91a5e1e387a88a0f1ab42e883a30d2e141c35247e58b12242a3ebc1fb02051f0e2b6834c8f7708440db857f1012066c1308e168f53173c1cc479b850a09843b747878c760d8a2ebc91b09e114ae0718be089e3240403384f10bae0b2c3bd852b0d351dee73882cb0ed204f21ccc7130e4a1e42092c399023e04923b8cb2b12d6291a3b6c483089620c2106c97b041a1e5a345c3e10d15095602782550b891d6e3058d028ea3005446747158b061c5230bc0210c2d1d360f988c8878f374c1e342338466254a22bc5cf03e60f0422b4325864a00f421d82e511491d0630389708e73126439647378ce621ec156825a8e631d4c6e984868dbb083c3ad88e88697160424c834b01791a862ef85d88d2b15ec41f468f804e086c3e145b5805621c44f185b50ead19f6142872c835b0a3c144802b044a19f40d682a8854f1a8434283ef111d03f613e846f01f907a608381e882e300ac43c86bb0fd20d14153817088630f040f9874d03c21bfc21845f78b9617dc1e34521866215c471844798ae211e413e868f08750ece15a86dd07650fa629083e88c970f541a845178fca1bda1cac4d506b3156c3a38773096a376c1ac8920833306640be4215842a11da120c395133903e634a846d065a247c012864b01f2128c48885168063248c0188241106d1c461428710841b0a14106432d8026009448f8383065a0da22a3c287146911ae23587f08677172c2c0848d017a1dcc2a3843f0676154a393c3c10e451c4613088608e170f044354705836e067237dc0570375085e014821706d506f60db889b0379083612d825f04c20832376c9890ad11a164e986848dcf005451f461584e209721f3c83d11a103c62b78614811328bc3da83e703aa04341ca808901e215442138052822b071413d80330642063c12e8017022a22a2372c01b10751b5600880328cb317842df41a78386008c36a82ff034d06a60d482ff0df5191613e800f186d11ae25384a3093a15c423586590c8a041236cc8b70205085e10b83688d7715ac3fc46a189b221b2320c025020a0fbc1c388be87270e4c32042f385e60d5233bc41b1041072608181c9052d134e6f384d2828714740a141618b0a2e6a060c1610181085e24e82168caf07cc364464f870e04121f4c64f0cee195a1e7c3cf10cd020e1be83e901060edc35046478c8e1384223450d85ca143235bc01901310fee23283fa8d43157c1a843fb89da0b34224886f11090fb61f683fa8d2b00742368383069d0ede0008003076e158c1b4469388be1e1a1dcc5d3076e0ee41f580ce8aa3142c2a846918892111427285508cdf004c0ab43f5802606e21e7c0010e650ece00987308737108c1cd4355897a2102160c49d09460f3c1d982c10abe0d521d9c49d07d2210c1fa4355894612741e782c10ac60d541be866f0f710d56251849d079e210c06783548583020c06783b282d72a6c0f98c7282cb0ddc4c182b9058205940b5404d8026))) (q (q (ReplayFast.packedGroup 6 0x154406f85968b6318346194597985a1cb46154551873a1984015859910be0a141a284830c7e15422b1c60d178115465dd872d177113fe144828f0eea061c40344b78c12361a230c02b0b32217c210c289051e2234209c103043a25f2079c591088a03cc23183ee874b00943ff40db83da158c06d438b82320ba21b3c449088a0d9c28184e511b604141be88ea82330e2c24e84a30232128c24e84690c810e2e2c8814681fb11bc2fd849d01fa206c13e8a028233111c26d864081e71114329836681b70b1c4d2849701e61c04496830503fe036a079c2c7134a01940798701064e09cc08c894686d70b1c1b58701060225b21b6c57b0e150dae032893501e70b1c24b80f30e0106be1e087b2829b00ac2cc81af03560a140d88412828f00940a6836d06d60e2c1f7409f8302221c04f846b028d0ba61d28bda847b15440e6823d0493037c5ed423d8ade1b945b841cd8ade162c19981c50fd200ac17481ab047a200408a88050ad207342df8af304e609221c4c58b064212dc23384610a3e21e427f40f1866603c440084a70ade1b9401987fd0cd20e2421083ba8aa3166c17580028a9b0fbc2f4433b8c1e0cea179c01305e514fe2ea8602864b015c4a5415d8b020572151c0fd0649072615181c887f700641fd44c58cfe257a0e6c1cd0ce100c62c5803088d7117c42144218b0e1082220c9d312c110762cc85b487bf161438a40c78b2e031a1aec63506b90a6e220829a86cb107431c42e98b1a0d92041c3cb0105088e17482228557091415543cf8e660f7c1e7800107fe154440c41a19596037c55a4003800606842628c9103df01944d281ef092d07b624b81ed060a116a06dc46b01b61c020d6c5990baa06b42b444c5846e33da0d0c0030342324c22bc5d50c921fe20b8c58b0056217c3f4863f02e20d121b0c0df1701000e0018cbb000630e400188f106c2111422484db07de2f6c23183a486c3000c478849d07de136c16886c1088e214422588d708ae29da11cc58b088a11241b384c509ca136c29f41a1805618fc2cc885f075a0d1424e817182e21cdc0d083610472178c441423986c2166433682390b661a8211cc54d0bd50686015859906d206842d885bb0bb217840d541a18056166446f82390342157c2df45c595b6168606f8ac282a72b3406f8ab680070d1424e800302a62f3c2d083ef09b6214428745a18b322f3c015885f051e0a244478103111a143e06f8b6482a71664015885f051e0a241a286830946127443c8152870f181c643438581be2da2001c02b068a12741c28003070e107e4438246870f0d1424e83ef09b60b44428844708960e1c22b8aa2800700ac2cc800306d10e1e5fb80df1711091e47f84db1089000e2cc802b10be0a3c14483450d06128c24e8387020a136c42884470a1e04e439782bb030e000c4be82470b410e162cc802b10be0a241a286830946127420f8369070a041426d84470a1e04e43e28186883f1664015885f051e0a241a286830946127431f836102a6107c2e2887b0ad623740e4827712f1054e08287c509b6061c0818153027117161f0841f0b8a06c40e482bb12f20984174817d02721c1c26883c6839b19cc43d81cd0f491b0626d87f48887041426d84430a1e1cba290c4db10d90e9e2a5836285a3016429b815109b61cba115cdd7074d018619982d1080621c4030822b005200ec06143f187e21ee202dc2eb00b512464938a7c85eb249c53c423b924e2952092ca7b0476332202dc12500b60bd46b843438b9e304a16bc04d0209016e071805a823f16f4360405b8d96016c0b3811080b7016c16b82f50b0a04940888a690e3a39c4165892d04c20a143b78021124e003406881b10d822af402582670f9a23d408f810885af0b5c17ac71d0e2239c216bc491024a2fdc1a18be680b71b2c16b805b05ea049408882150bae04440928833066214844938a628a4330142bf81b70b9e18a430585d10a423022419c21518010bd602d8125022208545f0405b85ae12444198c0701c2016a0b3c05f0745016e2e7812500b60bd40b3883b8afe20da17ac60b0c1e30c417a8b5882cf20ec613405b822200a40b3805a9077160c30788379b4a18646d48de70df120ce070833102222f840148b49003a398a39dc38310e112462eb8c1285af038416b405b80b611da16bc2d709220494088821517e1124616b8833024a04442488bdf02222fc43738a610b9e04945fb81f3036e15fc39d86290566182c307843b1a6912465b98b8f1712173c2c1860f036e18a442642d7906620dc41e811110760d0c217812502221c74130827d14c630142488267036e0b5a41ec11117c220ee1998029001e398a41bcb49068604445a688f314990d0e1e0862706861d1c3ed48338222175c5a7805f123a3002418cd3f11e62a52410c5830afe35823d9c7230ab5049609286cb90e60442092c2eb02491a964b680ad0b7904963d5812488fb173c4cb4439975a0e5e06f8c1c854303840718b5484cf003c02f814b123108661bd8ddb1b5a10e41af419f886e10f46e3416d81c22e12092c1110e3a1a9410c82a1001e09f409287b302da067c1338397057e2a021cbc5851ce20a1438e82610ede06c454d85cf01c629b4305844d0d96289c48b426794f6038c52f419f80be1c7413e85851ce20a1413082cb060607cc2e7819f041e) (ReplayFast.packedGroup 6 0x107c037423984720002037c20300dd06b649e833e82e313b403386b480df000c634800300de2c8a079c59100060ccc015847f068a217c5938483050a06b427183bf02e209dc590872d164901be001829f01e60e9407e806f06f2305a1d2c2eb03de0eb41f783a50b9a1eec6ae43a5874a35ba1f7c3a519d10eb61d28cb281e70a7c00182eb01e607bc07e83ad182619841438d690c1a0f3e4b883bb81be2dd21d6cbd906fb037c5b640fd8da603f424e83ee81e70a7c00182eb06fa07bc0798d63195a3044671860d050e1ec2079c1ef000615ec1d6860d01e606dc330819c81e718342bd81ef17b232342e6855b0e8e037c5b686d301e612742518640875b07bc0018c19196a33ac3a68a9701be124c5d4437d85d62fcc64c8d171a3a203c14381b70c1a0f2430281ef198d0a7e001802b08fe0a7c60b846106f3037c5d3429f80060bac015859110be0d14271817104ee0a14241833308fe06b414f84610cc20de406f8ba086f31cb46b2429f98322f8c608829f18290c5e3038d6c829b15ec283814c82232bbc0888ae0852f1664015885f062e0a3c0df413984be1a0c09c41478b9e332a018c4a70ffe2644222800509b6139422f844306fa11e2001c003028e2b5a001c3a5028e00c40018197052e0de212ac255168e18245a1438b8aea10aa0a3c2eb028d0d9e06f82ec828f0e940a340f181e2200401984a7088a0ccc2b486e50c420d9c31185e50775051e0188003032e051c1c4c389113209ec2b9862d1b3a097214ec0f917d1051e1ce85e90062000c0cb829d052e07bc0a3429784f2234400d825b05fa0a5c4ba81ef081a12ca0a3c147047a0f3c1b1414781be051c189cbbb05db181c2b1414786c6051c31d838a853b000c2c1857f1b06000c2c18c2d0006160c018856f0dca0b920c9c19305da065211cc5910b6900c6175803082a7173c2e58cd081fb08e42224031874a00c407e82a3062103f62c88031000603f40a98ae915ce2bac5638ae30b960a1c39684830bbd0956303855082a700c400180fd073a16bc0cb84fd166a2d0425b870481fb00c4000829d04aa054c07e829d80622cfa12ac031073a0ccc2d780010006160c07e8b0f159a181c14383c9036200941c6800f0626021c39b825481fb000c2c18031073a16bc1998b41096e1c2c0128141149500c60188003075a0a7407e846703de115c64087bb1b05115e1c58bec853b00c41d680fd073a07bc330829c875b00c41d682a305ca30b21d6c0310b160ccc3df85d50666184c2c5859b0a9a0a8c14ec003075a30bc2c1829d079f18ec5f443ad828e18341b5c0df1779051e143897101f3037c5bd40db86d6036a018c031000612e407c846b075a051c64285bf1911051e07c83ad08d607bc2f58607028d03e62c883cf08ce07bc07c8c270f762fb207cc4671b061eec06f80f916fd0f3e2c8839d0b0607bc3308457079e0d8c384863b17d62f9c0db80f912a62d2222bc6610b060a1c22b860712e20f2406f81b701f22de222bc4570c1a362225cc031000616c423584b9190a32242e585bf8c120d8c31d81ef189112e600180310b62164419985be828f0d8c0a3863b178909a62e785cb1895051e14386070b220dec4b8826901be310c25c814716b917ae1ce8c87188e28c431d829c8b7f15dc1d68bd10ad20a1c2ea8c7f0c0e25c462245b1800600c42d883330b2215dc23385690baa361c6c1857f036e1eec6838609033916c62c8803100060ccc2d886070b7d177e012851e8b7f160c2bb85690b9217541b1863b0e0a33da2d8c5910666160c2bb85690b9217546c4860d053a115c31d828717d5115e2c18971079206dc67c407d8c122f0a018c003000201f45e883ad0062037c5b343ad8b96320a018cc81050e065c63f860712e20dac622400180620eb442783810002177c448407d80fa16c422b85bb97f2037c5c545b1873a17a222bc00308ae1aa424e84a30b6108f61e7823c8b6330b42c183cf0e1629ac168864088af01f400185b1093a0b942c184570b7e0b441f7c3ef11e116c62c58449088a23ac26888db08ae0f841d580df0ec21d9c5dd8b7b1b2e1b3c2c1879080fb16ec5fc807d00050f3e30385b080fb0f3c1998c2d185630bc2c18607053a1c2c70786cf004a29ac3c8807d17d116ee001839d0b7617a62e481ed0cc116ee2dd8d31050e115c6978741199516ee22b84930b7616fa2f1c5e11a0a181c68345e18c1a182468145bf8b7e176625b8d890c0e362a25bc60d096d16fe1b1870b1c1e1b3c3c88a7c8b77160c2ab8cff0b762aaa249c015092516ee01284308473118c1f782388b6b0ad420fc37f083d15362e480a90ad111ae2c1857f18f5051e241814688cf172c6c543cf8b9630ba189c5410a72127418943ad806220641d685ff08d50eb601885ff079d0e2e06f8b7e85cb037c5dd42a981be2e42153c24b0355060e0c1893b020502de1638065126a02dc49d8902847b30d43048c3080070e2c1a2849d0056166442f823d00060a9c13bc5990c7e00ac42f8345093a2394144828f075a0aa418e827711560974172862d0c5e157c233854c855318fc0158d9502060aa4315888f08ce0fba001c38b0056166442f8289051e08f419980031c52027c2bb85b38eea1b622a8c60d1689000e1c5802b0c7e166442f84ff00060e7419981ad0cc20a141a2848308c2)) (q (ReplayFast.packedGroup 6 0x8bc04e84c3057a059c2bb8569097a032e3f181dd0496094412987e10fbe1fbc0f980ca83bb110410982570fc207743f342bd8236130c3ab81b10ba21dac013847f13a611843d581c908820af44258261098a13440be87070ee6128c21f848f01c219d221fc43f01c61172261c76b050a107c2e8822f004e183c2c0848d097e153c353864309520f6c2e789b8897f1d5c0d8876b050a1744013847f13a611840e48441057a0984440817d0d4e239c38144b98eae1dac14285930ba208bc013847f0d0a1184129854f0bda1a9c1f084b9092112f62478c2c8973183c25bc581091a190c3db875312ad129e42584de8947182c0718c308923038c616439f81be2eb21acc5810d7a0d643a38219073e1f6a233c5cf18d10e9e3078d388747038c5f6421b98322fbc0378a6e8237086c08d433b8afa1d72178c5cd106d0a9e2e683a684371dac3ab828f05e1061e02f8027010e00540a58565128e217c44682890206086c15387d8823717c420e811b09221fcc08dc02708fe164c6d3822f0d7e017c1d1876b004e187c20f8187051e185419d8a1508ce128c25f80df17622e1c08d8baa89472fd460d845d13550cee31b80e30bf213540708b5906762d2a24ec0e101c62d6a249c0e31831012e068800d0095122e24980e30915124e5a680e118051246601848b81be2e4a240cd750c1a35da23ec54b153111e63068d7c88e3126451486e888d703845ab446788fe217c1478289042e0d761ae88130c1235fa230c58d0d1d115e54f860d1541107e4318593083d0d362b8834c883f018c1fe822f083d110e5cb843181be301a1a6c4710699107e01380c3007206aa208c0231325100e1638497134a31841f8c96d09ca1da21c4c3750de22b3a197c3d5065d0566252838902b10fbe2c485c0879f18ec34b87550a2d0d7e1a0835f077a0f841da43ad89da111c22484bd0962149442c43a594e6037c5b1823f0eee1c5a1c7c5850f0d0e261c7835485370a6c2588529026d0e1e0138e6286ff182c635437d8ae210aa085c45f02150db6223876d08910da63e58c58868b0aa4634432b98ca0c5e0718bca8553230c15442f981c22d9a160c69307710ac606784630c8d0aa62e9817118e50a7e0708b6484b3037c5b042478c12317a0f1cb91010e2a1a0d6c001175904ae1e0878e80df0f042cc85cf00dd03760098383004a000448f83690a4a12b42a480dc82330f042e7855b11fa1d1c1f087d50f8103f60f981e080c30d8c31486cf0362018206ec4c30a820372079cce70b9a35b203ecc4500b63402037c47d0e4606c43928061936a19b2018ccb90afe35c2001c5cf19dd000600080290ffe1644001800100520dfc0188246800703cc61680f305ca03f4000806100020a7c001403b81be01f45df400384b203cc154800100de0d5c08c812b05660bac0018d6f19d220c46368d6b174e17344a040038552046403780f3056204ac15984570b9e000401488c500be100c438859106de00ec00180c309b6083c22381e3089606b2158c0f3055234d46298d2b199e0004479806f150a328402d896b0afe134c69c42a98a42164400140f3800203cc14fc0110d31060e402828f030503ce000806101e50a5e5c080df17dd09de306838684730aa45ff4217830e1852079c001141603ca0e6ca1b17c503ce07981cd042e0bac11c8277053e31e4641860d06da080c634427783e60a7c2c182970c1a361413b8c2e853f080c5094297800200a42188629036e080c6ae42398472311213bc1b7090108e62c18cf71a0206dc306819d0406198210bc1cd01e6085c6658c5103e609dc2e6823884ef2ffc2a38d2c8473160c6948d33036e1834314421780b631420e6c0f3000223cc19982eb092229d455685cd0b062a8c17c8aac81e7000450580f300de080c65740f380de0004479887106de327c53b83c1067a1d1c6498627187103c61348c3e81b71b84673409f83a23822001c0010052000a037ca3b0001000e001851e806300a41f8400389461274000864f042d00061018003164601bc0018333013e007c2ba80db06561884018831f182a098460b80010896304434a85c91c69036e037809f0aea000c21580db00620de206dc06f013e15d400f862104e60a5c31a800101b603c2000c06f003e0cac00040f181e201bc04f8575003e0c7c3108273052e112c130842b0656000c330827719621a5465640f180de122c04fc003182608e4079806f013e07342b7858b000603c437283890ff226b42e4837904ef0a1c08883ce847301bc04f81cd00062f64001806f013e07342b786e506f903ce037809f0ade162c0c0409f83de164417580f3013e01bc11c82b101e108e60378661032e000c4108ce91ade0e2431d84111ad503ce04f819700de000c31a82eb071207bc08885830cc20d8c079863b050e2f8a088c60d062d03ce330897119c902d63068c18813f000c657859100de00ac27f885e810720142d9406f80de020c0378501000602d4570806f1642027c0888aef127e2ca401881b7164e183456882870b5e0f2204fc0b500de1664015809f01e502d60378083016a000c63440b580de020c03780030062359c0378031047202d403780310006304c02d8583032e0a1c06d8d690cc218343de83c9036e338a05ac06f04ee020e04182c1016a112213bc277000632ba13bc02b0b32) (ReplayFast.packedGroup 6 0xfc438b402b80022fc2001c10f165a0a5408780031af5001606b85bc800701840158581021e053424c800302ba1bdc3a98153142a02f46be4003805612642c98581021e05342e880b100de1bdc3a58de70e3a0b2c130817d0362000c2e384d1098a1a6c10e86af035600143bd406f829a043c2c980df004603745cf402b805601860878c1c8057043c6a1815d0436043c030802b00de0ccc54d80870359086e087823719dd0576087814d1aa9043e4e18295092205340308153021e160424682250652057407185cf039a0b2c26f843b17d5043e0718c070592088407185930c1e00ac11285cf021e217c1478289042e30bc44787c509aa0f84612857b1bb5043e0308221029a054c07182c9044a0b6c22685cf005601bc199833901c2086c26a8dc716aa021c087421b80560ccc10d808709390b6e015806f066629b4043846a844b05344dc422181c6301c071815300c20534199802b08ee0884112806f01fe021c31242258b2600ac07080dd169d08862c9802b01ba137a0a6c14d183a01840a682210672089416d8293114e097c47d825b073e09bc161810285b705341108d7a844b35ec4a285770d0e0e7a110c221029a3072110c061029a088411285d70b0218d40ed85d30b260cd401182db0d12073c3df828506ba16b41ed855b06c612a43a9854b082203fc23842db8bae164c011841103b616b424c858108f20d8c0b4847c844b05341018d4284430534677859300d2088411282e112f90a9e3048c1e829b05342eb82c9054e038c0708067066a0a546dd8b58854f183c2c080e30b2630bc0708067066a008c2088dbb054e2932164c0e302a62fa20a6c0e30406301a030c061029a34820bdc8a702050536030814c80ff18441d3406180c205ec03f8b2c83d316a4395407f852a01fc0a9833105b60b2419d8c1d0006164c01181e9028212bc39e828f0512104c18e82bb042e0d74242433b80fe0b6c2c980230662174420e80dd13a61bb414484130f02098460e8003028212bc0bf80df1bce2ec42d3861885b716042be8d7483d333cc50080ed19c1077e30488b482f7018414a835702a6164c03f802305920b6c1b98745067607a41b187090d9e1cd425d817b036223a410781de8677164c19885d1083a1bb414280e315b6123426542db82a60b242c982db067618443078d8a867701fc33080230e6a038c1c083570676305c4878218870316040ae83630e121b3c5f184b708b90b6e2c9802301ba0a820efc0e303be2b2a164c02300261c620f4c6110c1e2d1a0f1c0e303b32fa42e68c2e82db18443058d0481bb274c425885f0512104a030c06101ba350a0a9c2250baa116a06ec06103b902ae66e857b19ad0186015847f02a601840b68d2080c3080c11b815301562854015833301ba347c6938d151a4a33242bd860d00c22a045fa80df0e35054e0a9814d02db00ac2c98381095a0b6c1c088790406150447081d90f85054e11b815302da038c06e85cb0c2200ac1998bf717fa2f7c2bd806114c2021c2db416d84061c3c06ec02b0e6a164c06e4153846e00ac19980ab02da07a46968d3919a2054c307857b00c203840f141e981c607a2135c0e114b507a60158c350c3a30a45f78a1b0af6018439a8a6e82db080c24940ab8bae02ac08dc1dd1a8502c60588005023502ae4e985930ba225fc199802b04d60a2408d80ab0f5614f43e281470882040c13082571102212c26286af09a2145c1f085e70cda06c40be87071ba60eac0b68d14815711dc055814d17ea15dc06f8765170d05360718bf88237274c2e88225059228f40f484f4815717442c9826b050a11dc01589d312fe107444386510ef2141c08d851f000635c46bd89810156181c353814d0566028228fc0e31826173c612851f0b2d046e2c9897f0056221c32887790ba2274c23b826b0a0e0a145f480e319e6000c08d851f8906247a28bc02b0b3d141e1128a3d12d2153a27ec7c71a150e263a487550711138e63e84e318dd119e45c8c4484d3119c62240f184d203c42e68c6e89c715f42fa44d38b0215f469544c38b0215f455244bf94fa173455644bd922a24aa25ccba916ea0a9c5284003800635520a3c1471a31036e1ce85cf01b512de0f98a90895f05ac677428d8c1217d20dac28d036a040a11ac2cd0469129e03385d310450ac615886b4846b0cd42c982348947157c2154461866e36ea113c137044e1cba22ec6dd03bd0fd619883f4887f142c1ec441d8b261f221d1c3c114e904fe1e0813e861f16042be8c7a857b16042be8cfa84a735142bd8d4a84a3072469f857b1a7507262c0857d1ac106b606f81ac819710742f881c9019633ba08dc7ab0f9233b43968cf08197046c4bf84af0392350c08d87570ed6164c117897f013a31cc0b38c1d1af6160424c80cb1c5209442bb871d01be09f45d642518b2638a42cd853d0152181c25f41c9839207760718c0683930774013847f1186046c12981c904a2183c3ad42518ba2009c117854f08fe0e8c353875703621dac1428581091a190c3d78de70d3e1a9c3b58285045e1d5c220830f04a203141f084b68393046c0ee87570ed6009c23f89d3094e0722129c76b050a164c2e88757045e009c23f868508c2094c2a785ed0d4e0f8415e860f19fd0af6013847f096e33fa0eec11b118612e4013847f0b2612bc2e887570ed6)))) (q (q (ReplayFast.packedGroup 6 0x4040b3826284472c5c4938a8a821b0904086830282db05b467a860919e1043615681670219077e54e8609154104360ef866100f60574151810d095e1e5c596410d821a0ef4330836304461b3c59184b70f15077e0ef82ad8b0a01ec08d41df8cc201ec198892703be0a8e08683bd0ada198403d801d054609dc138863b0eaa1d9c2438d42854718443058c331aa235b45a2848f0c35077e2b6801d054635546be8d791a86077c59642a3821a0ef44dc82238ab6374c1118985111109c66ad86091aad01ee101830300f60574280851b0cc2065c13884af00620e0c43882a3055a06dc3648276855b35cc3048d76854718643cb8de70ee109c600e833105a609c2141cd7d165a35c46bc8609020109de5978609166501ee48e8383004a00742c88887117e247c1ff807b05b2253c320427182ba140428d8661046e094e30586111b1108de4e18101046b038c61242298cd613042f742258b0616146a5422389aa1ae2110c5830b0a2c6a10ec2290bdd086e2c1858519b907361f380b082d3172c0b4414d829a096a055c2bd015506d6000878881e7015c48c40db81b603ca0d6c0010c8906ae1e883fa8313198c058417b90220d72025c0210095000e0bb80028197032c02040b181622b920b4c611072903de07b8b62816302c40aec8c318e5054e2b8832c8143174435682cb014103e62e984fa81ef037c05a40f18c9210aa076c3370ba6163c2b480ed0c8e15241e583b881db117c1a483b88193168c39740b1816207bc62240c78b9617d2058c0c7008202c42c28c38816301041a28c3900df173c1f283ce808301040018ae4808301bc02080030162054c11a8295187e000461e8bc505d6119c0c480ed189102c60018bd10006000462e8003046a31a4001804101e214d4149825f058603240a6848308fe0ad44a486a705660bac45c823503b6164c1f280b10aae15f427185f709a2389c28740f185d608d40c48c69117203b46448c850c1217d41878853070903b62c0849904ee1f42020c00315ca01bc0208003018f000462e4041852a010400180c7189e2f1c0788c530b020bac11a8c55189a18140ae40c780062f440018295018e03b4078c2eb02a608d40788c4b18920d2c61f40ed85d603dc11a81db01e2164c011885f051e0a24209831d12f2223413880df16d20bb407640f7846a31a2063c0030082031c0a98c40818f000c14a804118ea12642c080c718ca173c37b881f0f061d3c26883bd078236a41d240c780060a540208c75093216042788c770c1a17340b48c7106c61b3c35f8411041e05ac49240b5979a00045e440718932171a037c041000631ca020c003118500ee3048b1880070a54001803b00de0bac0a98041046a2c3459f80bd0b0201c427580c680e32ca405a82f101ed010611a83bf00022be457d8b0300e22bf42c0870b0082290a07bc041148902d6593860d165101c6581860d160901be01d8ad7000601c40ed803b000201bc05a89b7046a062412a80f70b021d1442985a081ef000c6d28da90c32379c37c803b018f010452540bd80022c5a05ac2eb000501c601d807102a62b2a038c03b0006000403882eb02a626dc5828afb160602f4267836f1ba6037c55a846d003a389c3c6834e80e300ec001823502a62bf201dc29500e2000c037823500760bac6168a130b0202d42fa860d185d02d6616858105d602d407b403b8076000c038806f046a031c2c0817b0b0208d46b340c785d6031c15180f906f205ee69884eb00822aaa07cca1306d618340bd40c785d6284c2ec85f51b4a18646d48de70df203e201dc003046a0bac038806f031200ec11e8235018e03da01dc00305d601c40378235031200ec2c081ab10a60b920d5c57d0b02360a0c4c0010a4220b44c387f109ca12c42a4851507ba0d320bdc5f502df037c5d1403b82de00ec2368e27088a1344241881f022304446b3403b86ce00ea0b7ca130bea35a417880f980822a4207bc3430bea304a063c581185901c6038816f17d2000c038829304be23e429a82c3018e120c2228e1f055a05ec31140c780de000c03888f90a6a05bc11a829304be0b0c0c480c712fe198407b857d19ee229c081828b01f103de2e384d1088e168c39780f701f106260b78ce4829b11143118e1e819311fc15a829311f214d42c9879d10a615b44538283036a260c335865881630f9423f82b50a6a031c47c86f70b8e1d3c26886e30892111c2d18e270e5e0d541418223064602c4104820f0192101a038c00300de0bac11a815300e22fbc5f681cd17c616040ae407182a601bc038849919fd01c60a9806f00e2160467f40718356054c001823505d601bc0d6821b07ca1bdc2e3875309a2111c22587d1031201c40a680bd1a01086e0a98003046a0bac2c98ceb19d21834011804101be217c21084b8835b164c0d686f70b8e14c46d684d106f6389c2f08360835b33a40d68ce310a60eea0d6c0230766217c33e8ce68357054c001823505d619820c4cccf017a334205ac0b5182d057630685f4829b010453f406f800600040378c06821f0004603406f852a000c03780011a9501be001800100de053408784eb02b9053600182eb021e00046a6842f029a343406f8188829b1834000814d05e200040aec0411515053631a8252821f00040a98cd88163260c1b8406f8006000411a8d3c80c3) (q (ReplayFast.packedGroup 6 0x31a074c609052d029605286610b0a005c074813d0ab61e1c3a38dd30022055c25e8031806205cc590413d803618241088bbc81d3006c00886610b0a03a43c38157161903a63048238814b0cdc2b7812d0149031e2c280e901be079a052c0110c26026204fc27312f1026600b801b013200ee00d803b11a605dc2b785870a2a131c0ea85c28077006c223844509ca00ec28a8176807715bc19b85870ad2005c3d0803a813315bc310826d04e60cdc120810303a618040c8883907de395c33488eb083217bc0ab8364812f025c2d140858c12031a038c5d51069005e00b8059010a01c42ba831f0caa188422f827304da027c18082c3027a13941c9864b0209021602c80170c920b1c49d8299092e07fc0528305020501c600d801700660bac04c8337124e061411e84d109da13940bb85151b1e02142f18001043601c43308cd90002086c0cd8ce30346339a038ccc5199e331c0a38bdf00e22be2074cb7517022df41468ab48133005c019801b0132233c02e80e909da0b34100862107a60544136864d128e07aa096c5d3106903a600b857503560c7a04cc01b002e00cc0748337124e0b4410084e5030a05dc28a8d8f010a0004401854909de01640ed819707b2091c38086b3025a02644ac86d10bdd091e18a82c31ca20b3c12f408580b228bc0ea863d04da014c0f58085128d061600b8033066e249c168820100b200045c68db1048207ac31e827f04ba09cc04f8103030a035c04a824700a509fe15d812d04c7040c06b8e46848f14541cd41e983d23472120c291021d08f622388d3036907a63048d1a82ef00046d7414d90fe2fea074c2eb011215d400b862104e609b404f8337124e05dc0ed8661063e03a4019814d040a08dc1bd88bb166e2d146cb8b4315b2133c44e8287093207a211bc1db0cc215d43108261063e112c019820511762cd434a8b3e8423037c61741d183a20c4a102c25500de04420e8c0df04790536148814d094a0bcc1ea8354813f040c0f5809e8383181c3048d5282ef006c03d410f8586097a074c01b0b0a01ee0008b9701be043a01dc01103aa1cfc31e403182ae292200dc0310dca000400d857f0b0a259a00dc93501e200c4000801d003605dc686401b806209e407480a3000205dc00d855900f6202447b803a831b18246a4403b80762c7203dccdf0c12336a00dc177006209e412d801b0966234417e86e50abe157400080e9059a0aec3308d3d020601ec0e88889031a0f840e04177806209e412d801b0966234417e86e5056603a40bb88f7059a0aec330810303a206340f88205042220244fa8609168108464eb86091a0108161b186cf03c233940cdc5f51601064e66886091999028e2b980a30336064a0fec36f0e41066e0fe819a83cf079c5f140a38146066e01e88a50335079e2fa8aca833711bc1408632832b13b4039419380360a040c9819a806324d401840a583f2064412281e6812f14e428e83e8806303a400d80310066094c01880e9003600cc13c825b04ba1fdc2ac8557050a05b415980a50cca09da018c031012e06542bf8585040600fc6a041958036025c018808d04f203a412e872905660a142d68cef014a2cb204bc031012e080c2c2857f007e1d6208cc0e30231025e07481e30dd609e412e82b3012d04661018be08063006c019803101e309e412d825d05fa006c446840d12ea22ba051c01b04fe08140ca403181d200743728661042208dc078807b01fe15bc2ae8197014600c42ad87470f8235c41ba8d43004a0462051c24109aa154c051857f1b010906074812b0afe3612078cd5502ee03c42bf89cc81e305dc2ad874713be006c0bb84b5139a0dd469e80f1164609e44044237803a03a437282110cc208dc69080e902ee007469982410afe1eb2120c4d50abe157421683e104f209741598d9f0ec6105a11bc1770d1908466658cef0cc2339403d8d0109aa154c051857f140d073617a8af883472f8c0d18ce8833711bc4504173878221a43c940f186660b4a074c2790e39025e13c825b050a006c1b183c90d9e06c4459818c80f70f0407f401d82ce007402d81cc803b01ec1c5807b11ee0072022c24718c5007603d846d088e1114074804508da00741a7898b0b3a0522022c0e900f610ac078823708da11142b6855d088e1474251801d07220d940b983930a1221f407d8275008a025c1048959048617b2074c23700f611b42228483085615b4223851d09a203c41be84a30002007426d8393069e03a41de841b084a090405886610aba0004131819b04221ae43af87671bce1b3c37c80fe842302c43308211096e06dc3648b228337198413883a90ec2365c14189e503350a0e57f85c719ad09c6675860919cd098e6d2861906c636a46fd8de704c618ec35c86f91489098e6f28ce4846f216c03d40f181e201ea11aca8f0c122a32108cd5f0c12358a0aec15d04e107661538c2282bb18443058d6c825f06dc097407b83de01ea097c17d12620c2203dc3e706060ab403d410d8ae2251203dc235021a01ec0ae851b025e07642d6828283b304bc12982370b9217344db8d851a9a08443a6819b097e1c4c16e87530d16076211ac20b021b0c0c086807b046a09062bf85851a8908d628d810d0cc2057419882351ae235e46be81b70c1218a40808a9b124e2cb211ac6610a3605740868253046a) (ReplayFast.packedGroup 6 0xdc0a2406f814e067c037805b0b0a1e1c5968b3d02d22d02037c5850672076c00b806f09d6224c390819d14962cd41b781b10092161c2e085ff0c02074c11f86d307b1067e05388f700b616140cf81470381067e0cc812b155205a455641999afa0bc454d41738782067a053c05b04a6016c0b9895500b6161403780a682e7016c4aa805b066e13ac49380ee821b004c044810d028e05cc2c283630c76016c55f8bbd05e2070452b41478b0a18646f38198821b004c044814700b60434009808902e7051c0b941a38b0a0dd40db8def0b560cfc13089fc830b2cb43088b4082e703841cb416f95361844556414789d616140378147066e2afc4938a56828f051c2c2806f05ed051e19b892709d6103a0a0c099013f051c04f409981c20262053c0a71681028602f86168113005c0098089014205041a280170b0a31cc17c843b0eca0acc64180b100be04ac6d0855314ea07c41de80150349050600b8345002e161419b80b110d6249c1d140a18112005c00981410656005c2c28c7318fe0d640b48c810142320a0a0c5850112004c00b855b1ba61d1c1a28337016205cc4938a748113005c47140339bc2099c37a83f3087d00ae6cd84a080330dfc632401380260064044803309fa2c340158787101a0502015c0170162016c6898557030a184440a8d0b1706037c015403380260224586838f00260064044803280ff01fc692860d1a4d00ce00b80b100b6129c0198d328113006400b80130162007404484a702de066c080820b1a8203845ca419b80b6350c3088d4c82df0e3c2c2801701622024130801d00b6005c0ac810d108e03840fa816a82b3016c08687bb02dd04365de8611175903be55686091551022658b84a70111025e4588b2a8113082c0448585002e02c430c8de7025e2cd2044c01d002e02c402d8097002e02c402d86110c1a09dc0868b3080f70f4402e82c08033004c00c807b1a122c1c2c280170162016c5f980df170a20540f4878680f7005c0588b0d1a1a016c2c283e500de01ec69380e117222054405821880f71614037881d1a4100ce3088d208033004c04481a3003a005c058819b0066040403d80190f0e10c40778b950ada0cbc32a831f02b21a4203dc01d172e066c00b80b107662a2c0f9884704ca3522019c01d002e02c402d8557101209840d5882d00f6182401941ab80b6211c0f983b30469066e00e84528113004c0cd8089071e007415b4089803a005c058805b0112055400c8097035603846be41ab803a2ecc0a381d9175105562c280170162016c04b880904c2211c0f9826b1541025e04b8b328113005c058805b0c2218240d5801902aa079c06f87bb12ee022460741e7803a2e7c04f81d98ae202220d5c6110b0a005c0588155101209840b5884682ab007430881548337066c1c7801d0621029e30480a68337161400b80b100b6066c6b4806f1681066e30483b3014f16146b2806f1679004e009819b0356029c27e41d38412084c27c40a79a42074c0ea80a704be0a140e040a797f20acc2c28d9f0d3a029a0eac05b0be5074e02d85f30b0a038c53082f117fd07062c2837b079236b46cb81b10d9a2af4107836f03ed06ae00b819b0026313c00b86ee8337004c0cd41a3803a122a0cdc19b003a0a820cdc01d087105e600b82f881ab008408280d502f1065e0e08d510c1a353a0c8c02100c614842768241064e257415d83ed020a040c1da80d50846030c1228052831f0a2c19b86fb00c613b4120888d0296112438b85a3020604dc24f80d3017202ec04083248027055c009800f0b7502d612c80b4830b343c3048d1282ef0cdc49341758f4e119422f82d682df03846b840c180b2034401084050181058622a849a82b7015c445415184f6097444c85730c5a1434351854110a905361638497125a0c1a032c2c700ca04ea0a3c60b0c222f020a0c5830b0a344209ec611093904e63058b4481df160c0b040e98afe2d4a06dc333018f00940a040b788a21162052c4d71835027e5d98609175d026606f81d8812f0384562401b8c1618445574017802e006a044c5850e620e6200dc01b0112189460e40898036037c0718bac8063291c0708a40802f006c00b809f011200c416380b7125a0c040e5810303f22ce40ba816281130b2c42e84ef11960c9c3d18098806700cc5cc407b973a037c606403b826e072c340403381be3022018c01b00f600c42ba801f063e119401984ed00ce0b8c224835101de0ed2019c03300360a72019c661007600c400f80330b0a19bc0448205046e1e1c59e403b813e00c42ba801f0c4209b4120810300360c7c3d3801708be1194019858f0076025c08283911145026602f8138808f05bc609403b8aea163c04f801f0c4209b41208103063e119401981d30c02011c41c8bd71cae1a440ad82288063129c00d80a500621b545f580df16f900c636a80a501b6026401d801b029a0744018403b8076026636a80a501b6031c04c858501d2027c1208b8d020615bc0e9860103fa0fba04cc0a50ab2031c04c86d501d3005c00d80e9174a037c60a40e99b020dd41b684d11bb2296406f8a6c8133027c1208b8d020615bc0e9809904f6199c177818e8133004404c40c7803616ea052c4a7014900c62c280170ab61e1c3a38dd30022055c390837500610296052801b0c261984074801102ae))) (q (q (ReplayFast.packedGroup 6 0xa600282030052008400d800501b6000401280170b2200ac0b587968057000452381af163d00a601480db000900a600282030042006c00c805b000a0004012802903be291c40a87a88053164400081f300c61c9c1068b1e8043001447980050032006c014820300420ccc015883b01c204ac0508a0b174100ae01083630e1204bc5058aa28043016c01040298036001410180050052006400083330056018c2c88727181e037c0508b9e8057299c06f80a114a5008607184370c2229bc03181730e8e0d0460c833f077a0fdc55c836f076d006e0028333018e001400c8021003600ac0f981d50e1900ae15f801b8e76140400e801b03e600ac41d8797116100ae280801d00b600042c8815302b2015200dc73b0a02007402d800100361bf408080308037000400d80770b2a054a010c0050032036c010859100b60004015804503e6011c68f8b09071a195c3cb81b110161f9403f4047800214046b8404580022a042808a988057016c000802b0e9a20ec584815300a900ae540801d0f51008600088710706348200cc0050032080c00b80b100520ccc0108057037605e400b800106ae03da010c5790afe00ac000801700420c5c1998001002e02c4438836f00420d1c6ec84d501c627ec7148bd28057005c2bf802b008a005c2bf802b002e02c402385270f9d011e00b829e805702c40008c710a4e313a00cc005040600ac00b80b1000a21c41b78047003201843738017122e113c5b34061802e31a400c8017016221c41b783a31cf9006600b80b1066618443078019124e018200cc0b100020ccc00c8c6f18da14f410a4061802e0e8c058887106de0cf43a18dfb087a1ae2023c02b02f2005c022c01d0ddd00ae00280010043005c6394005800a077400980050056008201bc3fd043e17b2015cd43101a0892010c00500560084022805b15160bc46a64013802600140108037005501160308d42806f046c0238061008a34f40ed8017180e037c5cb8059029605dc01b80c90e4a00cc268894c80c301ac19b87870445011e69e84eb151501162c18d4a806f2c5c70c82b300c2097a015c005002e3172010c0050042066c00b836880430014010802b11b2110a015c05b031a3532010c005002e008421788d90169008600b82eb0089003e02e814b09da089a002c013001e00840028037005500f61de8032806f161401b814b002a1d4403386191bce076c00b8033077a116422580fb0dea00b413089090b7900de01b85850ab600f42eb85850f0e270c52382f1166500ae0028021001e004c023802b0b0a1e1c30c8de7025e156c01e833501f2025a015c04700260084002800f00560cd449385850c32379c097855b0dbe175c19a86f301f20ef422c806f03e60bc403c80e7176d01be19a8a9901c208ea023c01300420014007804700de16142ad803d0c32379c00b83350f0e04bc024812d012d01be2c2855b007a175c3c38b2d01c200c41788ac4808f004c002800f0b0a00ac19c86f3077a02da015c585007a156a002c021001e00ac2538005006e161440a85d7030900de0338046800b223403384a70bae0cd42c2817b051600dc0a589470206185c02a880904c2211c0f88004806f129c2eb8037008e015613b86110271011e19a8616806f175c2c2880904c2211c0f980ee8057004c010800f0056129c02380370bae161402a8399165a18445628add0bae0cd432e80f9167501562eb813d006e017419a85850ba603e402a81591365011e007802b066a249a01bc5d7013e175c04c402b802600840078335005600dc253804702aa183430880f900de0564595406f83e6018c36f80750e8e1d4c2c28375037a1eec17d8a3506b60cfc1e183c5157625bc28c811302c1011e25385d7008d00f63a3875300ce13b422484470906112c1af4037805600dc383879500c600f4037407788ae18443078ab080df175c19a806f01f22a643088aa680df06dc44d80ff0345018e39287070df100f619c806310ae00ac1d688ad1b62064201bc02b0e8e00dc2eb85850079011e2d28a530c22296a01ec74700c6174c3798055077a0dd41a0833501f2184c21b84810152251201bc063067214841d684ed088e257422583ed141e0d02015c5d30bae05c40a04021802e0aa4007c0130112008401b800f00de00aa019c14b002a08fc04980d703a500ae023800f80b6003c3088492801f003c02d8585067200ac40a881b04fa10ec46c82fd0efe2c7c14580d1111a16f40818243006500ae00a805b0b0a057408883370516249c015880904c209d442381f10482052c131400f80ee003c6aa843b04fa11bc466803c80ef016c2c2815d00ee07cc47b820d005501de54b8609152501be2c28787028e070459140478b0a016c6b482f1152100de010804680572c943048b288043004c044810d00de206c142843b056600ac1078585102a039446c8021006e01dc071821907c22b5c6f08a6a80ef016c2c2819903822cb2010c06f11b2161440a805b030a01bc40d828508760acc015820f04fa016c03b861102e62ab400a8057004203446f088d5017e1df429682670cee1bd203bc06f11b2206c142843b056600ac107827d067201dc13e803280ef016c00b816b03c21c7c007813f02dd00de2c286191bce156c6e986df03e618a41d783c100ee01e4576817f03660f8c06684f705aa) (ReplayFast.packedGroup 6 0x9740788059000e002c021803313e61da2027c14b0a260b1c032896d0a4613cc28185050dea08fc13a81fb029900ee00e800500d60cdc00084090052236401d8cc50326161403a81cc807700a407880590076052437a844704c213440058033007b002405883bd03e22094027403b829601642258077007a00ec38b403d81e2016401484d1007a01a203bc33700b2185a009c00f005201e40788001195e004c03b402980b2052c4a38337010e00a4201407981e2061c020400f88c6052c02c800109da003c224818f053501de237844b05d60164000827119a6161401e8066801301642de802d001100a644689a5058e09bc3eb86a4800b00a400240138052004a03ac0290be901c601480fc80df00a4385406d805218a2034c0291b8d019e014845880c700a46ed40618052045a029c02906c501460148618809f00a41d4404d80520eaa025c02903c100862398c92801b003413c88ae8017001c4934009801a002c003c0090042001c40b833700a2008400b8bdb01c610a2023c00915a5008619b8051008e32e419b80510041011e023856703da013402580290ace07b400283370666013c66a8029000a14aa027c04f00520cdc2b381ed000a33ba027c0290b0a159c0f6804f000a038c40e8bee809f00a40028337066a1aec670404b8052001458040478096159c0f6833700a2001c198833300120cd4006809d01a2378405f83e10a5a014c03082b3024e04c407987d9077a106c0f8824b049e013c1ec84ab0a8a150c2cd804700c610d421987ec80c700a4677800503ca32aa030c02900a60c8c003804b0012034405f815f1bc20f842b381ed066e01441988333001a01ac12e8061029619e408381d7012a0ef4031806700d200143cf40699936328c1ba8cb680c7159c0f6833706620ccc19a806300cf0084014800509bd018e0148063000a049466a853319d9018e64d8cab0456323a030c33100120cd4006813b01e6141424a4053800e012c00480d1017e057c006805304ba24b4081814f05ce056a029c0070096002406880bf0ace07b400682bb024e08240ad404b8ace07b4030832306360824029833700a2159c0f6832304620304068892d0012003404a8e470a22049c06a812100960aac18c406180a6159c0f6833700a20034030823102060aec0a786ab02b50186003800d048a035c121811e80af322c64a865f192d014e182810e80a315842b280eb01950116402804504b61b14028828f03d50126014855a803f052c37a840d099211ec29b84dd0e5d006e014801f0036012457a800503de2c02024c041038a014a00dc029003e018457a8005160200a400d82eb00ae095400f806115ea005c0008221066e012438589e100e1012600f882f1619006e0148b230092007c0308af5000a2c042ed801a809300a400f806115ea001400b82eb00ae095419b806315fa01c44178049160d018e00f81f500c22bd400b82eb00ae095419b812d00922c32030c7d30081015e00f833700c215ac038401f803e2bd400b80b100ae007403181b71091018e00f8af500020f340318029003e2bd400b80b100ae00740028001079a0bac0308aff160a2ad459e81b70c1208ca00fc0570082019c00f85750c4209cc034805312921ac40df40698052010402b801f0aea188418f844b04c200043a28067167a0bac12a83e70c322cd436d87850b89015e02b8af500822014034825b034e097a034c029017a015c57a8067167a0a14149806916162b3439c8b1080d32cd4014833700ae2bd4000806705d60a4c12a874506f636b405e8041002206e430c8dc3167a0dd433d8ad710521ba42418ac3089204cc4684067808201840c1889880af07bc01480050002015c57d4063802e02c424b879b1349018601482eb0002018c57a800515f601841d9805680c300a4175806315ea00140304063808204542b9827b0d860974483850d0c6101860d681a080af00a400b80b1000a2be44498afe80ab226413d8979022a0a4c0a84053900a11fc1498535015e0c8412f830d03522522026c01700b602c2022c1c31459006e03486b509c20ddc15c8165008a15241f583b90212109c21280530246006c08e8b150439011603486b500da01340674029808a00a2026c1650a2a363c02940458b9207b2014c029002e01142eb805b04d1011e3f5808f0fb9011633085c902e2078c2d64029805201142c9841f008203ac2088050808b00a42e486610b26008c02280cb00820cdc0c0876b0eae08bc4938da701ba0b142208289039e071c2a786851b620b7c2bb86af098a01340ba84d9126e011c0a18938808b1984011859311de08b40414029992600a4022404782161112022c5cf195d00a664985cd0052330c1038cb8805300a4649402b8056323a014c5cd01c600a2018c3f900ce139c494402b81c62f52014c5d717b9009665c802181c62f6a00dc94506ee0ae403484890baa163c14582b107d614fa00cc60919f9001600d8019000a036c01480e30042080c2bc8a6b00c600946094029840600842bc80010052018c6aa8025804a1c9a014c0011535008601080e301c200a42808bf8805315fc074801d17ed00862bf80010042140469040219a3e0074052401b8032006c00280210052080c01587870666031c0158a4b01c604ac568402b80b600ac09e881504a500ae308805b1351)) (q (ReplayFast.packedGroup 6 0x400280090871001600482a0800700140f786eb0005002600080cb04f20112003c0010049000e6778001800607bc0008007000a3362003c00b0036001c014800303de001467e400783de001c00484a719c900260028002800f000c00780030b0a0212001c003094e32bc0168009001a327c00f800705d10026001801d001200440018001194e327c65d83b30afa32fc00986090055004e001800b15ea000465381ef192600340298075195e03b4009805d00410026008800d0006002c57a81ef000200246498ca7193e32ec66083b3197e181c00a801300ea008403d8cae8027003438486cf02fe1bfc0254011800609240018001194e003400181ef19262dc465d83890e121b3c019800714ed0036001800b0162005c011800b01620f9c0068003002e009c65f800b15ea00046538cc10026181c03a84a7195d00360018017193e00046538b8d11a21b94394803f05fa157c65d83750afa00340b88cae801b000c005801715ea00046538027197e01d403086091432330c425800c8017004400b81ef00160014622400b8022002c0f7800100b600bc53e8cd91a0216143378ccb032a3394014801900dd00be002801080570bac6614011805600440018c39001607bc6498167003e327a015c003005500b60018036802300440ab402b832a32ba011cb710006092200ec85305d1004e0018001003a329a007c0050069000e0158003004613fa001c3370082003c3ab822f00be0e1c00180390185000e14a802b0082003c3ab822f066e0e1c01d81cb036a04a4268828f005a097408382610362017c25382eb03de0f841f980b303161afc1fa84610006004c26184d3057a0c3c27581c8802700a40f7802f02fa004c3838111078e178a017c02903de026c01781d100c500be633811114e230fc1ba80308007129c0148041045e1afc14a802b001e1d5c19b83870076072c0da828f005a097408383f300be04a4059818b07c2134413081b105d607bc00081970bba000c009806318ad000e14a8041001e1d5c1178337070e00ec0e581b509a2129c0f78001015600bc1288003009900ee02f8039017d00ae3b5825b11f60104136802b0ed601042c981bf0116040a01bc1ef192500d600b81ef00f900ce20086ff00e100c602886d700da16ac636865b18d500be0c48c5a805b072c09881b480570b0c4e7400987be0022014c02b11b200bc014802c805f0bac02a802d800a0ba2015c8d903de0a72014c593008208bc007861f0ed60a3c6d38216804f15cc19b80a308de0a043cc853d0302267c41582af1391007e00284eb14ed00762c08cc08013209c0048ca88007000c2aa40098b0a002200ac57d00a5004e20a80508007009c001400f804e0102004c357104e15f465e400781e201e4003801500021024014800f195e2364002801d04e230fc6638cd3002616140a486f500a6098438489090011003e00a84ed001e111a00ac14b002a0b1c032804f12da148c1a9875101720c2a00ac015111a00aa00ac00700f200bc00a80310059005602c80150066023400f40338bae01ac002816d01e21d440a58059002a09841378275006a00cc056815f1c8e024c08181f1049e0ef403983b1006e014c02487090e8e05fc43a8341187500de2bc8036806b03c405880350e2e25b4291876904bd00d613a826f04c2175c035800502da052c00a82c3020601dc1de80350076014c38480d7011d00ee2c2820319b500d66658cef089a019c2c28118805b1d440a58059002a09f437a802d08ea0204049403392da0b0c02c814b026e04d400a826f020601dc3ec80d30ff60bfc062402d805a1032017ccaf000a3392015c00700f203c40a58059003a32bc1e88086800f00ac003840d0296016412d888d128e0a94081402b800e1bd4206803b073a01e40a58059002a00ac463802908da097401982b3005a04dc2688091192500ae1ce804f000e1bd403b850b0e3a016401585fd037600cc03480468057001c12e82b3073a013c03b83bd081a00ec03c814b00b200540168e4703e2090c127802b0122079426883e1026e002c46085ee800f052c02c826f04ea251c0818077062a00f404180f5073a052c02c8015000e15042a48539099a00d40b187d9005e093c1ec87351c9a02ec2ae855f0bd900d629c85411cd226ba003c00b010603d41ce805700b2052c09b803500b2052c09b87170e5e001c02189f2806b005439a83d707aa00d40828e4d0d8e14b429785b880af0e7401e804f010603d413e803b00f2052c02c801509a201fc274852312da0acc12b80890e6a24740058035005a1ed457a8e4d0122102c02b8c8e811f24247234089873a00f403f853b074101fe28284f300fe39c201ec08301ea09d4137826101e2052c02c8447128e13440818077001600f2041c27504de01640a58083128e040c03b83bd002a0524234846d089601e401d8261073a03c41ec80d91c8e07c461c8e87193d021e35b80770411020e01d806b80f2009201dc39d007601ac44680590296251c137810300ee01fc73880870a6e1414041408780b2052c00e894707b214ec2798083826e002c0b1407f84ae1c5c4b6852300161da203bc14b00b2005403b406b80b2052c4a3888d002a096c20682a5020601ac03bc093049a08fa035c059029600740278033026e1c7437a850300d327cc279403384b6) (ReplayFast.packedGroup 0 0x3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27401 : (runProg 6 (evenMask 217) (s27401,get4 s27401 0) p27401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h54 h68 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u4 := (R u68 Z141 68)
  have u73 := (R u9 Z406 9)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s27401 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4751,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,(R (R Z6552 u54 54) u118 118),Z1129,Z1129⟩,⟨Z2021,(R Z7362 u75 75),Z2021,Z2021⟩,(R u119 Z2873 119)⟩,⟨⟨Z282,Z5353,Z282,Z282⟩,⟨Z1353,Z6994,Z1353,Z1353⟩,⟨Z2188,(R (R Z7559 u54 54) u118 118),Z2188,Z2188⟩,Z3109⟩,⟨⟨(R Z510 u73 73),Z5786,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1601 96),(R (R Z7113 u54 54) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R (R Z7681 u54 54) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3488⟩,⟨⟨Z920,Z6166,Z920,Z920⟩,⟨Z1847,Z7237,Z1847,Z1847⟩,⟨(R u49 Z2589 49),(R (R Z7834 u54 54) u118 118),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4807,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1185,Z6632,Z1185,Z1185⟩,⟨(R u112 Z2065 112),(R Z7381 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2987⟩,⟨⟨Z309,Z5473,Z309,Z309⟩,⟨(R u96 Z1440 96),Z7021,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,Z7595,Z2223,Z2223⟩,(R Z3206 u118 118)⟩,⟨⟨(R u68 Z611 68),Z5849,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1651 96),Z7146,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),(R (R Z7749 u54 54) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3519⟩,⟨⟨Z967,Z6228,Z967,Z967⟩,⟨Z1874,Z7266,Z1874,Z1874⟩,Z2636,Z3830⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4928,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u32 Z1221 32),Z6884,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,Z7505,Z2110,Z2110⟩,Z3023⟩,⟨⟨Z348,Z5586,Z348,Z348⟩,⟨(R u89 Z1503 89),Z7050,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2274 112),(R (R Z7625 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z689,Z6032,Z689,Z689⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7166 u54 54) u118 118),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z7776,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3633⟩,⟨⟨Z1017,Z6370,Z1017,Z1017⟩,⟨Z1931,Z7291,Z1931,Z1931⟩,Z2677,Z3862⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5107,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R Z6922 u75 75),Z1307,Z1307⟩,⟨Z2165,Z7537,Z2165,Z2165⟩,Z3075⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5706,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1547 96),Z7087,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,Z7660,Z2332,Z2332⟩,Z3384⟩,⟨⟨(R u77 Z765 77),Z6120,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1796,Z7206,Z1796,Z1796⟩,⟨(R u113 Z2509 113),Z7806,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3663⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6440,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1977,(R Z7334 u75 75),Z1977,Z1977⟩,(R u119 Z2817 119),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1143 u118 118),Z6576,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u48 Z2032 48),(R Z7367 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u49 Z2898 49)⟩,⟨⟨Z289,Z5362,Z289,Z289⟩,⟨(R u89 Z1388 89),Z7002,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2198,Z7566,Z2198,Z2198⟩,Z3121⟩,⟨⟨Z518,Z5806,Z518,Z518⟩,⟨(R u96 Z1605 96),Z7130,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),Z7733,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3496⟩,⟨⟨Z926,Z6186,Z926,Z926⟩,⟨Z1852,Z7251,Z1852,Z1852⟩,⟨(R u113 Z2603 113),(R (R Z7847 u54 54) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4840,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u119 Z1189 119),Z6648,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u112 Z2073 112),(R Z7387 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2992⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5480,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),(R (R Z7028 u54 54) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,Z7603,Z2236,Z2236⟩,Z3223⟩,⟨⟨(R u77 Z648 77),Z5859,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1655 96),Z7151,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),(R (R Z7754 u54 54) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3528⟩,⟨⟨(R Z984 u81 81),(R Z6248 u75 75),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7271,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2648,Z3843⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5001,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1236 96),Z6895,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7510,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3035⟩,⟨⟨Z353,Z5652,Z353,Z353⟩,⟨(R u89 Z1510 89),(R Z7055 u75 75),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2281 112),Z7645,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3320⟩,⟨⟨Z697,Z6062,Z697,Z697⟩,⟨Z1755,(R Z7176 u75 75),Z1755,Z1755⟩,⟨(R u112 Z2481 112),(R (R Z7788 u54 54) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3641⟩,⟨⟨Z1022,(R (R Z6384 u54 54) u118 118),Z1022,Z1022⟩,⟨(R Z1950 u54 54),(R Z7311 u75 75),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z2681,Z3869⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5177,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1330 u25 25),(R Z6926 u75 75),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2169,(R (R Z7541 u54 54) u118 118),Z2169,Z2169⟩,Z3086⟩,⟨⟨Z471,Z5749,Z471,Z471⟩,⟨(R u96 Z1557 96),Z7093,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2337 77),Z7665,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6138,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1814,Z7213,Z1814,Z1814⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z7811 u54 54) u118 118),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3672⟩,⟨⟨(R Z1090 u81 81),Z6460,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2004,(R (R (R Z7338 u54 54) u75 75) u118 118),Z2004,Z2004⟩,(R u119 Z2834 119),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4769,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1160,Z6596,Z1160,Z1160⟩,⟨(R u48 Z2044 48),(R Z7371 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u49 Z2910 49)⟩,⟨⟨Z294,Z5413,Z294,Z294⟩,⟨(R u89 Z1399 89),(R (R Z7011 u54 54) u118 118),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2205,Z7572,Z2205,Z2205⟩,Z3141⟩,⟨⟨(R u9 Z525 9),Z5812,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1642 32),Z7135,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z7739,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3503⟩,⟨⟨(R Z932 u81 81),Z6200,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u68 Z1857 68),Z7256,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u119 (R u113 Z2613 113) 119),Z3793⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4873,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1195,Z6664,Z1195,Z1195⟩,⟨Z2086,(R Z7395 u75 75),Z2086,Z2086⟩,(R Z2996 u121 121)⟩,⟨⟨Z333,Z5508,Z333,Z333⟩,⟨(R u96 Z1458 96),Z7036,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2240 u75 75),Z7609,(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u119 Z3255 119)⟩,⟨⟨(R u77 Z660 77),Z5865,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7156,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2462 48),(R (R Z7761 u54 54) u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3589⟩,⟨⟨Z989,(R Z6268 u75 75),Z989,Z989⟩,⟨Z1905,Z7276,Z1905,Z1905⟩,Z2666,Z3852⟩⟩,⟨⟨⟨(R u68 Z191 68),Z5056,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u96 Z1244 96),Z6909,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2146,(R (R Z7526 u54 54) u118 118),Z2146,Z2146⟩,(R Z3047 u121 121)⟩,⟨⟨(R u68 Z380 68),Z5679,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1523 32),(R Z7060 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z7651,Z2295,Z2295⟩,Z3331⟩,⟨⟨(R u77 Z706 77),(R (R Z6084 u54 54) u118 118),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1761,(R Z7181 u75 75),Z1761,Z1761⟩,⟨(R u112 Z2485 112),Z7795,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3647⟩,⟨⟨(R u68 Z1027 68),Z6402,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1957,(R (R (R Z7315 u54 54) u75 75) u118 118),Z1957,Z1957⟩,(R u119 (R u113 Z2718 113) 119),Z3875⟩⟩,⟨⟨⟨Z263,Z5249,Z263,Z263⟩,⟨(R u89 Z1337 89),Z6951,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2176,Z7546,Z2176,Z2176⟩,Z3099⟩,⟨⟨Z497,Z5776,Z497,Z497⟩,⟨(R u96 Z1561 96),Z7100,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2341 77),Z7670,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6148,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1819,(R (R Z7222 u54 54) u118 118),Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R (R Z7818 u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3703⟩,⟨⟨Z1095,(R (R Z6476 u54 54) u118 118),Z1095,Z1095⟩,⟨Z2010,(R Z7353 u75 75),Z2010,Z2010⟩,(R u119 Z2838 119),Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u119 Z1178 119),(R (R Z6612 u54 54) u118 118),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u48 Z2050 48),(R Z7376 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2962⟩,⟨⟨Z298,Z5417,Z298,Z298⟩,⟨(R u32 Z1426 32),Z7016,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,Z7589,Z2209,Z2209⟩,(R Z3156 u121 121)⟩,⟨⟨(R Z590 u4 4),Z5816,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1647 96),Z7142,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2406 48),(R (R Z7743 u54 54) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3510⟩,⟨⟨Z941,Z6212,Z941,Z941⟩,⟨(R u68 Z1864 68),Z7262,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u113 Z2617 113),Z3826⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4904,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u32 Z1215 32),(R (R Z6684 u54 54) u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u9 Z2096 9),(R (R Z7496 u54 54) u118 118),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3006⟩,⟨⟨Z343,Z5574,Z343,Z343⟩,⟨(R u89 Z1497 89),Z7044,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2259 48),(R (R Z7613 u54 54) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5871,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1712,Z7161,Z1712,Z1712⟩,⟨(R u112 Z2473 112),Z7768,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3618⟩,⟨⟨(R Z1010 u4 4),(R Z6284 u75 75),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1922,(R (R Z7284 u54 54) u118 118),Z1922,Z1922⟩,Z2670,Z3858⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5067,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6914,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2154,Z7532,Z2154,Z2154⟩,Z3052⟩,⟨⟨Z395,Z5697,Z395,Z395⟩,⟨(R u32 Z1533 32),(R Z7065 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,(R (R Z7655 u54 54) u118 118),Z2327,Z2327⟩,Z3339⟩,⟨⟨Z741,(R Z6106 u75 75),Z741,Z741⟩,⟨Z1770,(R Z7186 u75 75),Z1770,Z1770⟩,⟨(R u49 Z2499 49),Z7801,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3656⟩,⟨⟨Z1037,Z6422,Z1037,Z1037⟩,⟨(R Z1971 u118 118),(R Z7324 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u113 Z2725 113),Z3881⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5309,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1341 89),Z6972,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2182,(R (R Z7552 u54 54) u118 118),Z2182,Z2182⟩,Z3105⟩,⟨⟨(R Z506 u73 73),Z5781,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1580 32),Z7108,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),Z7675,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3452⟩,⟨⟨Z894,(R (R Z6152 u54 54) u118 118),Z894,Z894⟩,⟨(R Z1843 u4 4),Z7232,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2575,(R (R Z7824 u54 54) u118 118),Z2575,Z2575⟩,Z3759⟩,⟨⟨Z1122,Z6542,Z1122,Z1122⟩,⟨(R u119 Z2017 119),(R (R (R Z7357 u54 54) u75 75) u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R (R Z2864 u54 54) u55 55),Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4753,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1133,Z6560,Z1133,Z1133⟩,⟨(R u119 Z2022 119),(R Z7363 u75 75),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u119 Z2876 119)⟩,⟨⟨Z283,Z5357,Z283,Z283⟩,⟨Z1359,(R (R Z6996 u54 54) u118 118),Z1359,Z1359⟩,⟨Z2189,(R (R Z7560 u54 54) u118 118),Z2189,Z2189⟩,Z3111⟩,⟨⟨(R u9 Z513 9),Z5787,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1602 96),Z7116,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),Z7685,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3489⟩,⟨⟨Z923,(R Z6172 u75 75),Z923,Z923⟩,⟨(R u68 Z1848 68),Z7248,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2590 49),(R (R Z7835 u54 54) u118 118),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4810,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1186,(R (R Z6634 u54 54) u118 118),Z1186,Z1186⟩,⟨(R u112 Z2067 112),(R Z7382 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2988⟩,⟨⟨Z310,Z5477,Z310,Z310⟩,⟨(R u96 Z1444 96),(R (R Z7022 u54 54) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z7598,Z2226,Z2226⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z614 u75 75),Z5852,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1652 96),(R (R Z7147 u54 54) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z7751,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3521⟩,⟨⟨Z968,(R Z6240 u75 75),Z968,Z968⟩,⟨Z1879,(R (R Z7267 u54 54) u118 118),Z1879,Z1879⟩,Z2645,Z3831⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4952,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1229 96),Z6889,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2130 u121 121),Z7506,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3025⟩,⟨⟨Z349,Z5597,Z349,Z349⟩,⟨(R u89 (R u77 Z1504 77) 89),Z7051,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u112 Z2275 112),(R (R Z7626 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z690,Z6034,Z690,Z690⟩,⟨Z1749,Z7170,Z1749,Z1749⟩,⟨(R u112 Z2478 112),(R (R Z7777 u54 54) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3635⟩,⟨⟨(R u68 Z1018 68),Z6372,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1937,Z7292,Z1937,Z1937⟩,Z2678,Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5137,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1325,(R Z6923 u75 75),Z1325,Z1325⟩,⟨Z2166,Z7538,Z2166,Z2166⟩,Z3077⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5707,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1548 96),Z7089,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,Z7661,Z2333,Z2333⟩,Z3385⟩,⟨⟨(R Z775 u75 75),Z6124,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1798,Z7208,Z1798,Z1798⟩,⟨(R u113 Z2511 113),Z7807,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3665⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z6444,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1978,(R Z7335 u75 75),Z1978,Z1978⟩,(R u119 Z2823 119),Z4400⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4760,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z1145 u118 118),Z6580,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u48 Z2038 48),(R Z7368 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u49 Z2901 49)⟩,⟨⟨Z291,Z5381,Z291,Z291⟩,⟨(R u89 Z1390 89),(R (R Z7004 u54 54) u118 118),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2202,Z7569,Z2202,Z2202⟩,Z3130⟩,⟨⟨Z519,Z5807,Z519,Z519⟩,⟨(R u96 Z1606 96),Z7131,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),Z7734,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3498⟩,⟨⟨Z927,Z6188,Z927,Z927⟩,⟨(R u68 Z1853 68),(R (R Z7252 u54 54) u118 118),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2604 113),(R (R Z7848 u54 54) u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4848,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u119 Z1190 119),Z6650,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u112 Z2074 112),(R (R (R Z7389 u54 54) u75 75) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z2993 u121 121)⟩,⟨⟨Z329,Z5493,Z329,Z329⟩,⟨(R u96 Z1451 96),(R (R Z7029 u54 54) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2237 u75 75),Z7605,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u77 Z652 77),Z5862,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1656 96),Z7152,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),Z7757,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3536⟩,⟨⟨(R Z985 u81 81),(R Z6260 u75 75),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7272,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R Z2652 u50 50),Z3847⟩⟩,⟨⟨⟨(R u68 Z188 68),Z5023,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R u96 Z1238 96),(R (R Z6896 u54 54) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,Z7511,Z2136,Z2136⟩,Z3044⟩,⟨⟨Z377,Z5668,Z377,Z377⟩,⟨(R u89 (R u77 Z1511 77) 89),(R Z7056 u75 75),(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u112 Z2285 112),(R (R Z7647 u54 54) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3322⟩,⟨⟨(R u77 Z702 77),Z6074,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1756,(R Z7178 u75 75),Z1756,Z1756⟩,⟨(R u112 Z2482 112),(R (R Z7789 u54 54) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3642⟩,⟨⟨(R u68 Z1023 68),Z6392,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1951,(R Z7312 u75 75),Z1951,Z1951⟩,(R u49 Z2698 49),Z3870⟩⟩,⟨⟨⟨Z247,Z5189,Z247,Z247⟩,⟨Z1333,(R (R (R Z6927 u54 54) u75 75) u118 118),Z1333,Z1333⟩,⟨Z2170,Z7543,Z2170,Z2170⟩,Z3087⟩,⟨⟨Z472,Z5760,Z472,Z472⟩,⟨(R u96 Z1558 96),Z7094,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,Z7666,Z2338,Z2338⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6139,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1815,Z7217,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z7815,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3677⟩,⟨⟨(R Z1091 u81 81),Z6462,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u119 Z2006 119),(R Z7340 u75 75),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u119 Z2835 119),Z4660⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4775,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1172 u55 55),Z6604,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u48 Z2045 48),(R (R (R Z7372 u54 54) u75 75) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2946⟩,⟨⟨Z295,Z5414,Z295,Z295⟩,⟨(R u89 Z1401 89),Z7013,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2206,(R (R Z7573 u54 54) u118 118),Z2206,Z2206⟩,Z3147⟩,⟨⟨(R u9 Z528 9),Z5813,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1643 96),Z7138,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z7740,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3505⟩,⟨⟨(R Z933 u81 81),Z6202,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u68 Z1859 68),Z7258,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u119 (R u113 Z2614 113) 119),Z3794⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4875,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u32 Z1209 32),Z6668,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u9 Z2087 9),(R Z7396 u75 75),(R u9 Z2087 9),(R u9 Z2087 9)⟩,(R Z2997 u121 121)⟩,⟨⟨Z335,Z5526,Z335,Z335⟩,⟨Z1466,(R Z7037 u75 75),Z1466,Z1466⟩,⟨(R Z2241 u75 75),Z7610,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3260⟩,⟨⟨(R u77 Z664 77),Z5866,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7157,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2465 48),(R (R Z7762 u54 54) u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3595⟩,⟨⟨Z990,(R Z6272 u75 75),Z990,Z990⟩,⟨Z1918,Z7277,Z1918,Z1918⟩,Z2667,Z3854⟩⟩,⟨⟨⟨(R u68 Z192 68),Z5058,(R u68 Z192 68),(R u68 Z192 68)⟩,⟨(R u96 Z1245 96),Z6910,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2150,Z7529,Z2150,Z2150⟩,(R Z3048 u121 121)⟩,⟨⟨Z382,Z5692,Z382,Z382⟩,⟨(R u32 Z1530 32),(R Z7061 u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2309,Z7652,Z2309,Z2309⟩,Z3333⟩,⟨⟨(R u77 Z707 77),Z6092,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1762,(R Z7182 u75 75),Z1762,Z1762⟩,⟨(R u112 Z2487 112),Z7796,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3649⟩,⟨⟨Z1028,Z6404,Z1028,Z1028⟩,⟨Z1959,(R Z7319 u75 75),Z1959,Z1959⟩,(R u119 (R u113 Z2719 113) 119),Z3876⟩⟩,⟨⟨⟨Z267,Z5277,Z267,Z267⟩,⟨(R u89 Z1338 89),Z6952,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2177,(R (R Z7547 u54 54) u118 118),Z2177,Z2177⟩,Z3101⟩,⟨⟨Z498,Z5778,Z498,Z498⟩,⟨(R u32 Z1575 32),Z7101,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2342,Z7671,Z2342,Z2342⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6149 u54 54) u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1820,Z7228,Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z7820,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3704⟩,⟨⟨Z1101,Z6484,Z1101,Z1101⟩,⟨(R u119 Z2013 119),(R Z7354 u75 75),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u119 Z2839 119),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4801,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1180,Z6624,Z1180,Z1180⟩,⟨(R u112 Z2058 112),(R Z7377 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2967 u50 50)⟩,⟨⟨Z299,Z5422,Z299,Z299⟩,⟨(R u32 Z1430 32),(R (R Z7017 u54 54) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2212,Z7590,Z2212,Z2212⟩,(R Z3157 u121 121)⟩,⟨⟨(R Z591 u4 4),Z5834,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1648 96),Z7143,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),Z7745,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3512⟩,⟨⟨(R (R Z959 u3 3) u17 17),(R (R Z6214 u54 54) u118 118),(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1865,Z7263,Z1865,Z1865⟩,Z2628,Z3827⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4906,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u32 Z1216 32),(R (R Z6688 u54 54) u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u9 Z2099 9),Z7502,(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3009⟩,⟨⟨Z344,Z5576,Z344,Z344⟩,⟨(R u89 (R u77 Z1498 77) 89),Z7046,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R u48 Z2261 48),(R (R Z7618 u54 54) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5872,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1723,Z7162,Z1723,Z1723⟩,⟨(R u112 Z2474 112),Z7770,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3619⟩,⟨⟨(R Z1014 u4 4),(R Z6288 u75 75),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1923,(R (R Z7285 u54 54) u118 118),Z1923,Z1923⟩,Z2673,Z3859⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5094,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6916,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2155,Z7533,Z2155,Z2155⟩,Z3054⟩,⟨⟨(R u68 Z398 68),Z5702,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u32 Z1534 32),(R Z7066 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2328 77),Z7657,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3341⟩,⟨⟨Z742,(R Z6108 u75 75),Z742,Z742⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z7187 u75 75),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z7802,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,Z3658⟩,⟨⟨Z1042,Z6424,Z1042,Z1042⟩,⟨Z1972,(R (R (R Z7327 u54 54) u75 75) u118 118),Z1972,Z1972⟩,(R u113 Z2726 113),Z3885⟩⟩,⟨⟨⟨Z275,Z5312,Z275,Z275⟩,⟨(R u89 Z1342 89),Z6975,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2183,Z7555,Z2183,Z2183⟩,Z3106⟩,⟨⟨(R Z507 u73 73),Z5782,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1581 32),Z7109,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),Z7676,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3455⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6158,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1844 u4 4),(R (R Z7233 u54 54) u118 118),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u49 Z2577 49),(R (R Z7825 u54 54) u118 118),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3760⟩,⟨⟨Z1124,Z6544,Z1124,Z1124⟩,⟨Z2018,(R Z7359 u75 75),Z2018,Z2018⟩,(R Z2865 u55 55),Z4736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4754,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,Z6564,Z1138,Z1138⟩,⟨(R u119 Z2023 119),(R Z7364 u75 75),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z2892 u118 118)⟩,⟨⟨Z287,Z5359,Z287,Z287⟩,⟨Z1360,Z6999,Z1360,Z1360⟩,⟨Z2193,Z7564,Z2193,Z2193⟩,Z3115⟩,⟨⟨(R u9 Z515 9),Z5788,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1603 96),Z7117,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),Z7686,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3491⟩,⟨⟨Z924,Z6182,Z924,Z924⟩,⟨Z1850,Z7249,Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R (R Z7836 u54 54) u118 118),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4812,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u119 Z1187 119),(R (R Z6636 u54 54) u118 118),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u112 Z2070 112),(R (R (R Z7383 u54 54) u75 75) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2990⟩,⟨⟨Z320,Z5478,Z320,Z320⟩,⟨(R u96 Z1445 96),Z7025,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,Z7599,Z2227,Z2227⟩,(R Z3210 u118 118)⟩,⟨⟨(R u77 Z646 77),Z5857,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u96 Z1653 96),Z7149,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z7752,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3524⟩,⟨⟨Z979,(R Z6244 u75 75),Z979,Z979⟩,⟨(R Z1892 u33 33),Z7269,(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z2646,Z3832⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4957,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1232 96),Z6893,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z7507 u54 54) u118 118),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3031⟩,⟨⟨Z350,Z5624,Z350,Z350⟩,⟨(R u89 Z1505 89),Z7052,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2279 112),Z7643,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z694 u13 13),Z6046,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1753,Z7171,Z1753,Z1753⟩,⟨(R u112 Z2479 112),(R (R Z7782 u54 54) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3637⟩,⟨⟨Z1019,Z6374,Z1019,Z1019⟩,⟨Z1942,(R Z7308 u75 75),Z1942,Z1942⟩,Z2679,Z3866⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z5157,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1327,(R Z6924 u75 75),Z1327,Z1327⟩,⟨Z2167,Z7539,Z2167,Z2167⟩,Z3078⟩,⟨⟨Z459,Z5724,Z459,Z459⟩,⟨(R u96 Z1549 96),(R (R Z7090 u54 54) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2334 77),(R (R Z7662 u54 54) u118 118),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3388⟩,⟨⟨Z777,Z6136,Z777,Z777⟩,⟨Z1809,Z7209,Z1809,Z1809⟩,⟨(R u113 Z2513 113),(R (R Z7809 u54 54) u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3668⟩,⟨⟨Z1070,Z6448,Z1070,Z1070⟩,⟨Z1990,(R Z7336 u75 75),Z1990,Z1990⟩,(R u119 Z2827 119),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4762,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1147 u118 118),(R (R Z6584 u54 54) u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2039 48),(R Z7369 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u49 Z2904 49)⟩,⟨⟨Z292,Z5388,Z292,Z292⟩,⟨Z1395,Z7006,Z1395,Z1395⟩,⟨Z2203,Z7570,Z2203,Z2203⟩,Z3131⟩,⟨⟨Z522,Z5808,Z522,Z522⟩,⟨(R u96 Z1607 96),(R (R Z7132 u54 54) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),(R (R Z7736 u54 54) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3500⟩,⟨⟨(R Z930 u81 81),Z6194,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u68 Z1854 68),Z7254,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2605 113),Z7852,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4868,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u119 Z1192 119),Z6652,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2076 112),(R (R (R Z7390 u54 54) u75 75) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z2994 u121 121)⟩,⟨⟨Z331,Z5505,Z331,Z331⟩,⟨(R u96 Z1452 96),(R (R Z7030 u54 54) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u75 75),Z7606,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u119 Z3248 119)⟩,⟨⟨(R u77 Z654 77),Z5863,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1657 96),(R (R Z7153 u54 54) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),Z7758,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3564⟩,⟨⟨(R Z986 u81 81),(R Z6262 u75 75),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1899,(R (R Z7273 u54 54) u118 118),Z1899,Z1899⟩,Z2662,Z3848⟩⟩,⟨⟨⟨(R u68 Z189 68),Z5028,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨(R u96 Z1241 96),(R Z6901 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2144,Z7523,Z2144,Z2144⟩,Z3045⟩,⟨⟨(R Z378 u4 4),Z5669,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u77 Z1512 77),(R Z7058 u75 75),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2286 112),Z7649,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3326⟩,⟨⟨(R u77 Z703 77),Z6080,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1759,(R Z7179 u75 75),Z1759,Z1759⟩,⟨(R u112 Z2483 112),(R (R Z7790 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3644⟩,⟨⟨Z1024,Z6398,Z1024,Z1024⟩,⟨Z1954,(R Z7313 u75 75),Z1954,Z1954⟩,(R u49 Z2699 49),Z3871⟩⟩,⟨⟨⟨Z261,Z5192,Z261,Z261⟩,⟨(R u89 Z1335 89),(R Z6929 u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2171,Z7544,Z2171,Z2171⟩,Z3092⟩,⟨⟨Z475,Z5764,Z475,Z475⟩,⟨(R u96 Z1559 96),Z7098,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u77 Z2339 77),Z7667,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6142,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1817,Z7219,Z1817,Z1817⟩,⟨(R u113 Z2551 113),Z7816,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3684⟩,⟨⟨(R Z1093 u81 81),Z6466,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2007,(R Z7341 u75 75),Z2007,Z2007⟩,(R u119 Z2836 119),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1175,Z6608,Z1175,Z1175⟩,⟨(R u48 Z2047 48),(R Z7374 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2958⟩,⟨⟨Z296,Z5415,Z296,Z296⟩,⟨Z1404,Z7014,Z1404,Z1404⟩,⟨Z2207,Z7576,Z2207,Z2207⟩,(R Z3152 u121 121)⟩,⟨⟨Z565,Z5814,Z565,Z565⟩,⟨(R u96 Z1645 96),Z7139,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),Z7741,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3506⟩,⟨⟨(R Z934 u81 81),Z6206,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u68 Z1860 68),Z7259,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u113 Z2615 113),Z3799⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4900,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u32 Z1210 32),Z6672,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u9 Z2090 9),(R Z7397 u75 75),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z2999⟩,⟨⟨Z336,Z5529,Z336,Z336⟩,⟨(R (R Z1487 u13 13) u25 25),Z7041,(R (R Z1487 u13 13) u25 25),(R (R Z1487 u13 13) u25 25)⟩,⟨(R u48 Z2248 48),Z7611,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3264⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5869,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7158 u54 54) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),Z7766,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3614⟩,⟨⟨Z991,(R (R (R Z6274 u54 54) u75 75) u118 118),Z991,Z991⟩,⟨Z1919,(R (R Z7278 u54 54) u118 118),Z1919,Z1919⟩,Z2668,Z3855⟩⟩,⟨⟨⟨(R u68 Z193 68),Z5064,(R u68 Z193 68),(R u68 Z193 68)⟩,⟨(R u96 Z1247 96),Z6911,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2151,Z7530,Z2151,Z2151⟩,(R Z3049 u121 121)⟩,⟨⟨(R u68 Z386 68),Z5694,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1531 32),(R Z7062 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,Z7653,Z2312,Z2312⟩,Z3335⟩,⟨⟨Z715,Z6102,Z715,Z715⟩,⟨Z1763,(R (R (R Z7183 u54 54) u75 75) u118 118),Z1763,Z1763⟩,⟨(R u49 Z2495 49),(R (R Z7798 u54 54) u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3651⟩,⟨⟨(R u68 Z1031 68),Z6418,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1963,(R Z7320 u75 75),Z1963,Z1963⟩,(R u119 (R u113 Z2720 113) 119),Z3878⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5279,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 Z1339 89),(R (R Z6954 u54 54) u118 118),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2178,Z7550,Z2178,Z2178⟩,Z3103⟩,⟨⟨Z501,Z5779,Z501,Z501⟩,⟨(R u32 Z1578 32),(R (R Z7102 u54 54) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z7672,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6150 u54 54) u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1821,Z7230,Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z7821,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3719⟩,⟨⟨Z1116,Z6488,Z1116,Z1116⟩,⟨(R u119 Z2015 119),(R Z7355 u75 75),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R (R Z2861 u54 54) u55 55),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4804,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u119 Z1181 119),Z6626,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2061 112),(R (R (R Z7378 u54 54) u75 75) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z2970 u50 50)⟩,⟨⟨Z300,Z5433,Z300,Z300⟩,⟨(R u32 Z1431 32),Z7019,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2217,Z7591,Z2217,Z2217⟩,Z3165⟩,⟨⟨(R u68 Z605 68),Z5837,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1649 96),Z7144,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),Z7747,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3515⟩,⟨⟨(R (R Z960 u3 3) u17 17),(R (R Z6216 u54 54) u118 118),(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1871,Z7264,Z1871,Z1871⟩,Z2633,Z3828⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4912,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u32 Z1218 32),Z6708,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u9 Z2102 9),Z7503,(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3018⟩,⟨⟨Z345,Z5583,Z345,Z345⟩,⟨(R u89 Z1499 89),Z7047,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2269 112),Z7621,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5930,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7164 u54 54) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R (R Z7771 u54 54) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3620⟩,⟨⟨(R Z1015 u4 4),Z6356,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1924,(R (R Z7286 u54 54) u118 118),Z1924,Z1924⟩,Z2675,Z3860⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5101,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6918 u75 75),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2156,(R (R Z7534 u54 54) u118 118),Z2156,Z2156⟩,Z3056⟩,⟨⟨Z403,Z5703,Z403,Z403⟩,⟨(R u32 Z1535 32),(R Z7067 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2330 77),Z7658,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3372⟩,⟨⟨(R Z747 u13 13),Z6114,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R Z1789 u3 3) u33 33),Z7203,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u113 Z2506 113),(R (R Z7803 u54 54) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3660⟩,⟨⟨Z1044,Z6428,Z1044,Z1044⟩,⟨(R Z1974 u118 118),(R Z7331 u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u119 Z2815 119),Z4024⟩⟩,⟨⟨⟨Z276,Z5326,Z276,Z276⟩,⟨(R u89 Z1343 89),(R (R Z6977 u54 54) u118 118),(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2184,Z7556,Z2184,Z2184⟩,Z3107⟩,⟨⟨(R Z508 u73 73),Z5784,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1599 96),Z7110,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),(R (R Z7679 u54 54) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3456⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6160,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1845,Z7235,Z1845,Z1845⟩,⟨(R u49 Z2578 49),(R (R Z7826 u54 54) u118 118),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3761⟩,⟨⟨Z1126,Z6548,Z1126,Z1126⟩,⟨(R u119 Z2019 119),(R Z7360 u75 75),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z2866 u54 54),Z4742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1142,Z6572,Z1142,Z1142⟩,⟨Z2025,(R (R (R Z7365 u54 54) u75 75) u118 118),Z2025,Z2025⟩,(R u49 Z2895 49)⟩,⟨⟨Z288,Z5360,Z288,Z288⟩,⟨Z1380,Z7000,Z1380,Z1380⟩,⟨Z2197,Z7565,Z2197,Z2197⟩,Z3117⟩,⟨⟨(R u9 Z516 9),Z5801,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1604 96),Z7129,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),Z7687,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3495⟩,⟨⟨Z925,Z6184,Z925,Z925⟩,⟨(R u68 Z1851 68),Z7250,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z7846 u54 54) u118 118),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1188,Z6644,Z1188,Z1188⟩,⟨(R u112 Z2071 112),(R Z7386 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2991⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5479,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),Z7026,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R (R Z7600 u54 54) u118 118),Z2229,Z2229⟩,Z3211⟩,⟨⟨(R u77 Z647 77),Z5858,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1654 96),Z7150,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),Z7753,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3525⟩,⟨⟨(R Z983 u81 81),(R Z6246 u75 75),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7270,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2647,Z3842⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4993,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1235 96),Z6894,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7509,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3034⟩,⟨⟨Z351,Z5649,Z351,Z351⟩,⟨(R u89 (R u77 Z1509 77) 89),(R Z7054 u75 75),(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u112 Z2280 112),Z7644,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3318⟩,⟨⟨(R Z695 u13 13),Z6054,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1754,Z7172,Z1754,Z1754⟩,⟨(R u112 Z2480 112),Z7785,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3639⟩,⟨⟨(R u68 Z1021 68),Z6380,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1948 u54 54),(R Z7310 u75 75),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2680,Z3868⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5164,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R Z1329 u25 25),(R Z6925 u75 75),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2168,Z7540,Z2168,Z2168⟩,Z3080⟩,⟨⟨(R u9 Z466 9),Z5748,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1556 96),Z7092,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2336 77),Z7664,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6137,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1812,(R (R Z7210 u54 54) u118 118),Z1812,Z1812⟩,⟨(R u113 Z2516 113),(R (R Z7810 u54 54) u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3670⟩,⟨⟨(R Z1089 u81 81),Z6454,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z2001 u55 55),(R Z7337 u75 75),(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R u119 Z2833 119),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4767,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1148,Z6592,Z1148,Z1148⟩,⟨(R u48 Z2041 48),(R Z7370 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u49 Z2907 49)⟩,⟨⟨Z293,Z5389,Z293,Z293⟩,⟨(R u89 Z1397 89),Z7008,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2204,Z7571,Z2204,Z2204⟩,Z3140⟩,⟨⟨(R u9 Z524 9),Z5809,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1608 96),Z7134,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),Z7738,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3501⟩,⟨⟨(R Z931 u81 81),Z6196,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1856,Z7255,Z1856,Z1856⟩,(R u119 (R u113 Z2612 113) 119),Z3774⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4870,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u119 Z1193 119),(R (R Z6656 u54 54) u118 118),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2083,(R (R (R Z7391 u54 54) u75 75) u118 118),Z2083,Z2083⟩,(R Z2995 u121 121)⟩,⟨⟨Z332,Z5506,Z332,Z332⟩,⟨(R u96 Z1457 96),Z7035,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2239 u75 75),(R (R Z7607 u54 54) u118 118),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u119 Z3251 119)⟩,⟨⟨(R u77 Z658 77),Z5864,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1658 96),Z7155,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),(R (R Z7760 u54 54) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3566⟩,⟨⟨(R Z988 u81 81),(R Z6266 u75 75),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1901,Z7275,Z1901,Z1901⟩,Z2665,Z3850⟩⟩,⟨⟨⟨(R u68 Z190 68),Z5053,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨(R u96 Z1242 96),Z6907,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2145,Z7524,Z2145,Z2145⟩,(R Z3046 u121 121)⟩,⟨⟨(R Z379 u4 4),Z5671,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1521 32),(R Z7059 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z7650,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3328⟩,⟨⟨(R u77 Z705 77),(R (R Z6082 u54 54) u118 118),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1760,(R Z7180 u75 75),Z1760,Z1760⟩,⟨(R u112 Z2484 112),Z7794,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3645⟩,⟨⟨(R u68 Z1025 68),Z6400,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1955,(R Z7314 u75 75),Z1955,Z1955⟩,(R u49 Z2700 49),Z3874⟩⟩,⟨⟨⟨Z262,Z5213,Z262,Z262⟩,⟨(R u89 Z1336 89),(R Z6931 u75 75),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2172,Z7545,Z2172,Z2172⟩,Z3093⟩,⟨⟨Z478,Z5775,Z478,Z478⟩,⟨(R u96 Z1560 96),Z7099,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2340 77),(R (R Z7668 u54 54) u118 118),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6143,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,Z7220,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z7817,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3699⟩,⟨⟨(R Z1094 u81 81),Z6472,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u119 Z2009 119),(R Z7342 u75 75),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u119 Z2837 119),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4790,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1177,(R (R Z6610 u54 54) u118 118),Z1177,Z1177⟩,⟨(R u48 Z2048 48),(R Z7375 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2959⟩,⟨⟨Z297,Z5416,Z297,Z297⟩,⟨(R Z1411 u75 75),Z7015,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2208,Z7577,Z2208,Z2208⟩,(R Z3153 u121 121)⟩,⟨⟨Z588,Z5815,Z588,Z588⟩,⟨(R u96 Z1646 96),(R (R Z7140 u54 54) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),Z7742,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3509⟩,⟨⟨Z936,Z6208,Z936,Z936⟩,⟨(R u68 Z1863 68),(R (R Z7260 u54 54) u118 118),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u113 Z2616 113),Z3823⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4903,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u32 Z1212 32),(R (R Z6680 u54 54) u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u9 Z2093 9),Z7492,(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3005⟩,⟨⟨Z342,Z5573,Z342,Z342⟩,⟨(R (R Z1489 u13 13) u25 25),Z7043,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u48 Z2254 48),Z7612,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5870,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7160,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),Z7767,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3615⟩,⟨⟨Z993,(R (R (R Z6276 u54 54) u75 75) u118 118),Z993,Z993⟩,⟨Z1920,Z7282,Z1920,Z1920⟩,Z2669,Z3856⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5065,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1281 89),(R (R Z6912 u54 54) u118 118),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2153,Z7531,Z2153,Z2153⟩,(R Z3051 u121 121)⟩,⟨⟨(R u68 Z391 68),Z5695,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1532 32),(R (R (R Z7063 u54 54) u75 75) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,Z7654,Z2326,Z2326⟩,Z3337⟩,⟨⟨Z723,Z6104,Z723,Z723⟩,⟨Z1765,(R Z7185 u75 75),Z1765,Z1765⟩,⟨(R u49 Z2496 49),Z7800,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3654⟩,⟨⟨(R u68 Z1034 68),Z6420,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1968,(R Z7322 u75 75),Z1968,Z1968⟩,(R u113 Z2724 113),Z3880⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5284,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 Z1340 89),(R (R Z6966 u54 54) u118 118),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2180,Z7551,Z2180,Z2180⟩,Z3104⟩,⟨⟨Z504,Z5780,Z504,Z504⟩,⟨(R u32 Z1579 32),Z7105,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),(R (R Z7673 u54 54) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3437⟩,⟨⟨Z883,(R (R Z6151 u54 54) u118 118),Z883,Z883⟩,⟨Z1832,Z7231,Z1832,Z1832⟩,⟨(R Z2574 u118 118),Z7822,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3756⟩,⟨⟨(R Z1121 u54 54),Z6490,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2016,(R Z7356 u75 75),Z2016,Z2016⟩,(R (R Z2862 u54 54) u55 55),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4805,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u119 Z1184 119),Z6628,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2064 112),(R Z7380 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2971 u50 50)⟩,⟨⟨Z308,Z5453,Z308,Z308⟩,⟨(R u32 Z1432 32),Z7020,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2218,(R (R Z7592 u54 54) u118 118),Z2218,Z2218⟩,(R Z3184 u54 54)⟩,⟨⟨(R u68 Z606 68),Z5840,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1650 96),Z7145,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z7748,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3517⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z6224,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1873,Z7265,Z1873,Z1873⟩,Z2634,Z3829⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4915,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u32 Z1219 32),Z6712,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2104 u33 33),Z7504,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3021⟩,⟨⟨Z347,Z5585,Z347,Z347⟩,⟨Z1501,(R (R Z7048 u54 54) u118 118),Z1501,Z1501⟩,⟨(R u112 Z2273 112),(R (R Z7624 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z671,(R (R Z5934 u54 54) u118 118),Z671,Z671⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7165 u54 54) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z7774,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3632⟩,⟨⟨Z1016,Z6362,Z1016,Z1016⟩,⟨Z1929,Z7290,Z1929,Z1929⟩,Z2676,Z3861⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5106,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6920 u75 75),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2164,Z7536,Z2164,Z2164⟩,Z3074⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5704,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1546 96),Z7083,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2331 77),Z7659,(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3378⟩,⟨⟨(R u77 Z764 77),Z6116,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R Z1791 u3 3) u33 33),Z7205,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u113 Z2507 113),Z7805,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3661⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z6432 u54 54) u118 118),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1976 u118 118),(R Z7333 u75 75),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u119 Z2816 119),Z4028⟩⟩,⟨⟨⟨Z277,Z5351,Z277,Z277⟩,⟨Z1350,Z6980,Z1350,Z1350⟩,⟨Z2185,(R (R Z7558 u54 54) u118 118),Z2185,Z2185⟩,Z3108⟩,⟨⟨(R Z509 u73 73),Z5785,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1600 96),Z7112,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R (R Z7680 u54 54) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3465⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6164,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1846,Z7236,Z1846,Z1846⟩,⟨(R u49 Z2579 49),Z7832,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3762⟩,⟨⟨Z1127,(R (R Z6550 u54 54) u118 118),Z1127,Z1127⟩,⟨(R u119 Z2020 119),(R Z7361 u75 75),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u119 Z2872 119),Z4745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27401 ok27401)
