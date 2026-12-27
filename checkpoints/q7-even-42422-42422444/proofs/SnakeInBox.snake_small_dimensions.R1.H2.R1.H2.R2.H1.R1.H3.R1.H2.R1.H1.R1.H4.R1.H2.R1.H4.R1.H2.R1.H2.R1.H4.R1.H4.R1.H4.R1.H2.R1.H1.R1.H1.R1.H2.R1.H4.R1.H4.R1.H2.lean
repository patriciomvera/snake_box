import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s28197 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 6420178585559972954128) (lf 2113540) (lf 2113540)) (node (lf 12685058227) (lf 7896134305132256542774) (lf 12685058227) (lf 12685058227)) (node (lf 12544308438262509879364) (lf 16777429004) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775538359) (lf 1126007670928080946) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 116560313417880) (lf 9298122867041077215256) (lf 116560313417880) (lf 116560313417880)) (node (lf 16845856947) (lf 127552006717452) (lf 16845856947) (lf 16845856947)) (node (lf 16711885001) (lf 107756703137806) (lf 16711885001) (lf 16711885001)) (lf 2105585)) (node (node (lf 1319057) (lf 9371927859933582409756) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 1044942876494856260) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 9076680872263355498518) (lf 1056857) (lf 1056857)) (lf 3506473)) (node (node (lf 1532077) (lf 6715398561528040243240) (lf 1532077) (lf 1532077)) (node (lf 745551) (lf 7231871349203642138632) (lf 745551) (lf 745551)) (node (lf 16980517093) (lf 1108013059601661978) (lf 16980517093) (lf 16980517093)) (lf 3375457))) (node (node (node (lf 9740061028098951421956) (lf 7600842263873569800208) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 101717107957911) (lf 9298140900131284402234) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 1098969576328445964) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 16778674226) (lf 2039929) (lf 2039929))) (node (node (lf 963870386419859607) (lf 9371657643955939688476) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685058221) (lf 270350) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 11945787406) (lf 6241869909) (lf 6241869909)) (lf 3211529)) (node (node (lf 1368103) (lf 9297933719155262193694) (lf 1368103) (lf 1368103)) (node (lf 125358554284229) (lf 1108000967859552338) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105553) (lf 1126035156840136726) (lf 2105553) (lf 2105553)) (lf 3359031)) (node (node (lf 1360121175547961382) (lf 8855337967672552390696) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 12322848423588720590862) (lf 1126007668109508616) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161131920359472) (lf 7305793448880598712356) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3482023))) (node (node (node (lf 24740957888517) (lf 9298086833846011674640) (lf 24740957888517) (lf 24740957888517)) (node (lf 9076653869361651826838) (lf 88519812939784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 1107993268392067084) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067032763) (lf 115462009143366) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 50031738724379) (lf 6862999529118679597084) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 891802896977936420) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 1099005860212703246) (lf 14832803997) (lf 14832803997)) (lf 3293463)) (node (node (lf 57728185999399) (lf 7600896314765679738910) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 675614712372756488) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 11140382746) (lf 15369543845) (lf 15369543845)) (lf 3342661)) (node (node (lf 11879702697) (lf 9371909852132142661672) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 16778330120) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 9076897052742051069988) (lf 2007157) (lf 2007157)) (lf 3506553))) (node (node (node (lf 26939175854089) (lf 6862900447727854010392) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416622745) (lf 141304022499336) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 137454523580428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345000124) (lf 16778936402) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 34636696870927) (lf 8043681221830785957916) (lf 34636696870927) (lf 34636696870927)) (node (lf 499761) (lf 1044926383820439590) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 7231862349700968775702) (lf 17114587355) (lf 17114587355)) (lf 3522845)) (node (node (lf 128105521160359) (lf 8043708244528061857822) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614601) (lf 7231799291609604079624) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 1098986069003108378) (lf 132506789404873) (lf 132506789404873)) (lf 3457357)) (node (node (lf 133602945179827) (lf 7379517380278345973806) (lf 133602945179827) (lf 133602945179827)) (node (lf 120410953392339) (lf 945838390622994444) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513076) (lf 115459861659686) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3539327)))) (node (node (node (node (lf 2483134469) (lf 7600770206279531741200) (lf 2483134469) (lf 2483134469)) (node (lf 12685058213) (lf 9150539923744552026166) (lf 12685058213) (lf 12685058213)) (node (lf 121510330785989) (lf 945846087204503564) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775440087) (lf 9002902918560800620594) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47832447000599) (lf 6641539521041959993372) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 134149076582412) (lf 4094124061) (lf 4094124061)) (node (lf 6241869907) (lf 134148203429902) (lf 6241869907) (lf 6241869907)) (lf 3219847)) (node (node (lf 1315079681447624741) (lf 6715371534432717832222) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 141304022990916) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 9002902903167637831702) (lf 1827037) (lf 1827037)) (lf 3522861)) (node (node (lf 26941055082509) (lf 9371729708147047514152) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241755205) (lf 1125991175434846216) (lf 6241755205) (lf 6241755205)) (node (lf 16174915757) (lf 2048026) (lf 16174915757) (lf 16174915757)) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 7379517363785671557136) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015642841255) (lf 9298122893429356281928) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470487) (lf 891810587452260364) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955258445145505848) (lf 9076689904751377694788) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330428900450345598984) (lf 7822176177757792567324) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091037) (lf 10805755926) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 945863679390810126) (lf 6241820749) (lf 6241820749)) (lf 3244301)) (node (node (lf 161631833538599) (lf 8043564129339985739806) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 17248878696) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1990885) (lf 891802890870751258) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 104465417232550) (lf 7822347321140702724136) (lf 104465417232550) (lf 104465417232550)) (node (lf 14899871951) (lf 9076689871766028861448) (lf 14899871951) (lf 14899871951)) (node (lf 1153054011328954544) (lf 8560181053094384680996) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3277173))) (node (node (node (lf 9887797121270329483268) (lf 9298122862643030704144) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825655833) (lf 738678858701897736) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 13288128524) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663316666) (lf 1126027463479853126) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1270064576834273307) (lf 8043600157037493141532) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819292335) (lf 11006148641) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 16509747214) (lf 1826911) (lf 1826911)) (lf 3424537)) (node (node (lf 31338833158153) (lf 8855274911780210950174) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 882780298318807048) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 882803388063301658) (lf 16577781959) (lf 16577781959)) (lf 3260743)) (node (node (lf 11879686289) (lf 9298275998224501112872) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 90162369511436) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 7748434242956652068902) (lf 68727329169461) (lf 68727329169461)) (lf 3375485))) (node (node (node (lf 82209907429036952849072136) (lf 8043492068447412797464) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 141298250317836) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 1108019656671526924) (lf 5973401625) (lf 5973401625)) (node (lf 140204578889919) (lf 135255500439656) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 104464343359638) (lf 8043708243428550230044) (lf 104464343359638) (lf 104464343359638)) (node (lf 1056817) (lf 137450094862374) (lf 1056817) (lf 1056817)) (node (lf 14967038111) (lf 8560036930209727168534) (lf 14967038111) (lf 14967038111)) (lf 3178789)) (node (node (lf 101716168319113) (lf 7896161313535881281566) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 801715503818293256) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 1044943972181000218) (lf 128108608430249) (lf 128108608430249)) (lf 3227987)) (node (node (lf 133053390700723) (lf 9298059828740921819182) (lf 133053390700723) (lf 133053390700723)) (node (lf 133055538430163) (lf 1107967979624251404) (lf 133055538430163) (lf 133055538430163)) (node (lf 9298276040562678857908) (lf 1126027461332369446) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 6715299469142098378768)))) (node (node (node (node (lf 13745036271621) (lf 9371657637358869921808) (lf 13745036271621) (lf 13745036271621)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 1107975676205760524) (lf 14295916741) (lf 14295916741)) (node (lf 140204310192311) (lf 9002956961756329164850) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1252047979033067543) (lf 7526983236581629083676) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107765) (lf 10804740110) (lf 8389107765) (lf 8389107765)) (node (lf 6107586587) (lf 11006148622) (lf 6107586587) (lf 6107586587)) (lf 3318163)) (node (node (lf 99517413531813) (lf 7822176178857304195102) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734143692805) (lf 13288874054) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826977) (lf 9002956946363166375958) (lf 1826977) (lf 1826977)) (lf 3195187)) (node (node (lf 12684992677) (lf 7822239234749645635624) (lf 12684992677) (lf 12684992677)) (node (lf 14832738501) (lf 8560090965708674318344) (lf 14832738501) (lf 14832738501)) (node (lf 138554573095116) (lf 7305658340891777351716) (lf 138554573095116) (lf 138554573095116)) (lf 3211625))) (node (node (node (lf 109962438246537) (lf 7600959357463881646096) (lf 109962438246537) (lf 109962438246537)) (node (lf 135801968418983) (lf 9298122900026426048596) (lf 135801968418983) (lf 135801968418983)) (node (lf 65427317907527) (lf 1098976173398310924) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905641238745) (lf 127556503011396) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10268893321) (lf 9371702679952213475356) (lf 10268893321) (lf 10268893321)) (node (lf 4228341791) (lf 90170758299674) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 13288128526) (lf 6241755165) (lf 6241755165)) (lf 3408145)) (node (node (lf 126455515512999) (lf 8043591150937750011934) (lf 126455515512999) (lf 126455515512999)) (node (lf 118211393167559) (lf 2048033) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 1098968476816801818) (lf 16443580645) (lf 16443580645)) (lf 3473729)) (node (node (lf 7583703087) (lf 9371873823335123632168) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 9002956938666584981512) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 1126008769500200996) (lf 16443662515) (lf 16443662515)) (lf 3211639))) (node (node (node (lf 43433863553039) (lf 5829873772398985314328) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825541145) (lf 891801246032773128) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 1044950569250865164) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711438235534524508) (lf 9076897071433748742214) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 51129237069837) (lf 7527109337371195686940) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 137449960382500) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 801723200399687702) (lf 6376054863) (lf 6376054863)) (lf 3195163)) (node (node (lf 89464347826477860678582280) (lf 7600959365160463040542) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729796874249) (lf 1098953083653816328) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 11945787418) (lf 1908841) (lf 1908841)) (lf 3457353)) (node (node (lf 16174686353) (lf 9297978762848117375020) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 114700) (lf 14027399313) (lf 14027399313)) (node (lf 1675407238955171892) (lf 107763280150566) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3473789))) (node (node (node (lf 114361021759633) (lf 8043537104443686584344) (lf 114361021759633) (lf 114361021759633)) (node (lf 1414164371881812018) (lf 97867339808780) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 8120901657) (lf 945838390622994446) (lf 8120901657) (lf 8120901657)) (node (lf 1153061708849987774) (lf 16779214964) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1318945) (lf 8043735265026314502172) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 945853789087875122) (lf 1564849) (lf 1564849)) (node (lf 9371950412022486253726) (lf 7231925400095752077334) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326245)) (node (node (lf 6789194545579406164104) (lf 9298122870339612098590) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 1098953083653931016) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 137452241600538) (lf 132506789159081) (lf 132506789159081)) (lf 3375445)) (node (node (lf 33538661834789) (lf 9298113871936450363438) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327403610195) (lf 97859890528268) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440148023) (lf 9076897053841562697766) (lf 66528440148023) (lf 66528440148023)) (lf 8043465042451602014224)))) (node (node (node (node (lf 22541666230281) (lf 8043537100045640073232) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633258007) (lf 8043708259921224646714) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443482325) (lf 891803990382395404) (lf 16443482325) (lf 16443482325)) (node (lf 9372063017957968232630) (lf 9076843017243103920178) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 118209782161559) (lf 8043492070646436053020) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 107762944606222) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967399051474) (lf 137450093854734) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3482023)) (node (node (lf 98967590600869) (lf 9297915704756752678942) (lf 98967590600869) (lf 98967590600869)) (node (lf 117111747322053) (lf 137452242083910) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 134150485868566) (lf 1810593) (lf 1810593)) (lf 3375413)) (node (node (lf 12684992677) (lf 9371765736944066543656) (lf 12684992677) (lf 12684992677)) (node (lf 5436465167) (lf 7748515291257270468616) (lf 5436465167) (lf 5436465167)) (node (lf 138553767592108) (lf 1125991177313894436) (lf 138553767592108) (lf 138553767592108)) (lf 3285391))) (node (node (node (lf 42332338626565) (lf 9298059812248247402512) (lf 42332338626565) (lf 42332338626565)) (node (lf 7010591510958326464662) (lf 9372081028500401651824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 945863679390810124) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854496202495295672) (lf 16778821700) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14563877001) (lf 6862972507520915324956) (lf 14563877001) (lf 14563877001)) (node (lf 8523341879) (lf 2105370) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 14093533198) (lf 16980353243) (lf 16980353243)) (lf 3522833)) (node (node (lf 31338833174565) (lf 7896026205547059920926) (lf 31338833174565) (lf 31338833174565)) (node (lf 126457663258823) (lf 1108019657409740916) (lf 126457663258823) (lf 126457663258823)) (node (lf 1876165) (lf 882796790993436698) (lf 1876165) (lf 1876165)) (lf 3178821)) (node (node (lf 3288670225) (lf 9298113868637915480104) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 9076842994153359736840) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 9003056033251550101540) (lf 16846315731) (lf 16846315731)) (lf 3342711))) (node (node (node (lf 1216014783430656015) (lf 7895909108658213191704) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639145) (lf 10805641224) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 137453047005196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599029) (lf 9003056058540317540434) (lf 16980599029) (lf 16980599029))) (node (node (lf 1302559) (lf 8855274910680699322396) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 891803996489564198) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 1044917583901573142) (lf 6375989279) (lf 6375989279)) (lf 3391773)) (node (node (lf 92919941079177) (lf 9298059819944828796958) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 891787497707782152) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361844068098088) (lf 891820483057057818) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3195211)) (node (node (lf 168228903354419) (lf 9298086849239174463532) (lf 168228903354419) (lf 168228903354419)) (node (lf 1522266157846528083) (lf 747680004065902604) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905641205973) (lf 108862791794726) (lf 136905641205973) (lf 136905641205973)) (lf 3383707))) (node (node (node (lf 12080873624) (lf 7600878297068635340824) (lf 12080873624) (lf 12080873624)) (node (lf 16845873339) (lf 115459526115340) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 1107967979624251406) (lf 14564384921) (lf 14564384921)) (lf 1056881)) (node (node (lf 270353) (lf 9371909845535072895004) (lf 270353) (lf 270353)) (node (lf 1548465) (lf 17248436274) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 7748515298953851863062) (lf 761945) (lf 761945)) (lf 3309863)) (node (node (lf 8560118009301034123400) (lf 9371927861033094037534) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 7231862342004387381256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 1108000964973576218) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490133)) (node (node (lf 11363716799950966136882) (lf 8855337974269622157364) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327403610181) (lf 127550328356876) (lf 64327403610181) (lf 64327403610181)) (node (lf 1684412239320891446) (lf 7748515314347014651954) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 8043483056850111528976))))) (node (node (node (node (node (lf 872488965) (lf 6862900443329807499280) (lf 872488965) (lf 872488965)) (node (lf 12148170917) (lf 9298086854736732602422) (lf 12148170917) (lf 12148170917)) (node (lf 12544308438262711230532) (lf 747687700647411724) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204444672231) (lf 7748524321546269409330) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1237015) (lf 9298239960631389061144) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261234) (lf 1318924) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564270233) (lf 115454224056334) (lf 14564270233) (lf 14564270233)) (lf 3162371)) (node (node (lf 1351717) (lf 9298239962830412316700) (lf 1351717) (lf 1351717)) (node (lf 2105529) (lf 13154656324) (lf 2105529) (lf 2105529)) (node (lf 1056849) (lf 1126007669049032726) (lf 1056849) (lf 1056849)) (lf 3522857)) (node (node (lf 1532079) (lf 7379481348182792060968) (lf 1532079) (lf 1532079)) (node (lf 181425459019852) (lf 7748380183268449107976) (lf 181425459019852) (lf 181425459019852)) (node (lf 16175112365) (lf 137454523580442) (lf 16175112365) (lf 16175112365)) (lf 3408225))) (node (node (node (lf 9740205143287027277828) (lf 8855220860888101011472) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 135802102669491) (lf 9371927876426256826426) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254343) (lf 1107976775717404684) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393833) (lf 1126035158719184946) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117659959230615) (lf 6715371533333206204444) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685058205) (lf 2105358) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 1107983372787269646) (lf 6241869901) (lf 6241869901)) (lf 3293449)) (node (node (lf 30239724216359) (lf 6862972508620426952734) (lf 30239724216359) (lf 30239724216359)) (node (lf 125358554316997) (lf 1157560358258262098) (lf 125358554316997) (lf 125358554316997)) (node (lf 1712289) (lf 747687700647411738) (lf 1712289) (lf 1712289)) (lf 3391803)) (node (node (lf 1360121175547961358) (lf 9150485872852442087464) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 122059751022790) (lf 7748524298456525225992) (lf 122059751022790) (lf 122059751022790)) (node (lf 13577380161131920359472) (lf 8560172045895129923620) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3506545))) (node (node (node (lf 42333143932933) (lf 9371873810140984098832) (lf 42333143932933) (lf 42333143932933)) (node (lf 9076653868811560468630) (lf 74775447830536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 137452107366412) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204578660539) (lf 9002956972751445442630) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50031738740763) (lf 8043591149838238384156) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 945846092506480676) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 1108013059601661966) (lf 16980353229) (lf 16980353229)) (lf 3326231)) (node (node (lf 57727112241161) (lf 7822257243650597011486) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 738665108095467528) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 1098969576328445978) (lf 16577798375) (lf 16577798375)) (lf 3162439)) (node (node (lf 11879702673) (lf 9150566937645734903848) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 9076897037348888281096) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 1126034058268016676) (lf 68727597867093) (lf 68727597867093)) (lf 3539321))) (node (node (node (lf 26939175837705) (lf 7379409281792660979736) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622837) (lf 10804641804) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 16375513100) (lf 1777753) (lf 1777753)) (node (lf 1720445434923302974) (lf 1126034061355024466) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 52228882915343) (lf 9298059818845317169180) (lf 52228882915343) (lf 52228882915343)) (node (lf 466993) (lf 1044926381672955942) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 90170020102166) (lf 14967070879) (lf 14967070879)) (lf 3359007)) (node (node (lf 128104447402121) (lf 8855364983772758523934) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 82472499068936) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404841) (lf 1107993268392067098) (lf 132506789404841) (lf 132506789404841)) (lf 3359055)) (node (node (lf 102266796671155) (lf 8043618181331607306286) (lf 102266796671155) (lf 102266796671155)) (node (lf 1089990970954121427) (lf 1044917583901540364) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9298276040563618382004) (lf 1126015366704283686) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 5756068777307456864272)))) (node (node (node (node (lf 4630618117) (lf 7895918111459421437968) (lf 4630618117) (lf 4630618117)) (node (lf 16443220149) (lf 9298113876334496874550) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206611) (lf 1044925280483049484) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775440055) (lf 1126008770439725106) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47832447049751) (lf 6715326497336932417564) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 135250735710220) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278171) (lf 747687700647411726) (lf 51133398278171) (lf 51133398278171)) (lf 3227907)) (node (node (lf 1315075283132653572) (lf 6862945487022662680606) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 9445588753034933305504) (lf 945864784204152902) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 1126008768560676886) (lf 1827033) (lf 1827033)) (lf 3359023)) (node (node (lf 1351112876781576204) (lf 7379508369780556333096) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 5167947789) (lf 7231925392399170682888) (lf 5167947789) (lf 5167947789)) (node (lf 16980418765) (lf 1108019656671526938) (lf 16980418765) (lf 16980418765)) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 7896026197850478526480) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015642841239) (lf 9298239987019668127816) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426781003847) (lf 945853783786012684) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 8560235113882099269700) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573028833030774806) (lf 8043537106642709839900) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564735) (lf 17248206870) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 13153894414) (lf 8389369941) (lf 8389369941)) (lf 3211535)) (node (node (lf 100617059377319) (lf 8855220868584682405918) (lf 100617059377319) (lf 100617059377319)) (node (lf 179225630408775) (lf 141304023285864) (lf 179225630408775) (lf 179225630408775)) (node (lf 1990887) (lf 945846087204503578) (lf 1990887) (lf 1990887)) (lf 3375425)) (node (node (lf 1450033) (lf 7896134297435675148328) (lf 1450033) (lf 1450033)) (node (lf 122059751022790) (lf 1126008767621152776) (lf 122059751022790) (lf 122059751022790)) (node (lf 16577896691) (lf 108862657576996) (lf 16577896691) (lf 16577896691)) (lf 3309941))) (node (node (node (lf 9887797121271134789636) (lf 9371909838938003128336) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3825639465) (lf 747686057956655112) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 1098987168514752524) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135045111048782010) (lf 134153707094086) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1270064576834289691) (lf 8855256896282189807644) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819292319) (lf 17248321572) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 2048014) (lf 6376087639) (lf 6376087639)) (lf 3473689)) (node (node (lf 57728185999397) (lf 9150422816960100646942) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 891787497707765768) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 891810587452260378) (lf 16577781927) (lf 16577781927)) (lf 3293511)) (node (node (lf 16174686381) (lf 9372080988917983051816) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 107756703039500) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768852) (lf 97867675353126) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3391869))) (node (node (node (lf 82209907429036952849055752) (lf 6715371531134182948888) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 91262015512588) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 137455328985100) (lf 5973385289) (lf 5973385289)) (node (lf 1153061709118619870) (lf 16779116648) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 122056529404054) (lf 8855364982673246896156) (lf 122056529404054) (lf 122056529404054)) (node (lf 96718788214909369626001440) (lf 891810593559330866) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 91269531746326) (lf 17114587343) (lf 17114587343)) (lf 3195173)) (node (node (lf 128105521160357) (lf 8043735266125826129950) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 945830694041632776) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 13288128538) (lf 128108474212521) (lf 128108474212521)) (lf 3277139)) (node (node (lf 1482805) (lf 8855364992568851546158) (lf 1482805) (lf 1482805)) (node (lf 133055538446547) (lf 137449019981836) (lf 133055538446547) (lf 133055538446547)) (node (lf 2023543) (lf 134151559610406) (lf 2023543) (lf 2023543)) (lf 6862873421732043227152)))) (node (node (node (node (lf 40133315338245) (lf 6862945479326081286160) (lf 40133315338245) (lf 40133315338245)) (node (lf 65425170161715) (lf 9298239977124063477814) (lf 65425170161715) (lf 65425170161715)) (node (lf 16443416787) (lf 137449959620620) (lf 16443416787) (lf 16443416787)) (node (lf 135805189939383) (lf 9076743938051301589042) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1252047979033116695) (lf 7600770212876601507868) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094009373) (lf 90170758299662) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 1044926379994693646) (lf 138003542139091) (lf 138003542139091)) (lf 3326211)) (node (node (lf 125905692598437) (lf 7895963155152276619294) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459208065542299652) (lf 13288611910) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1810649) (lf 1126015365630541846) (lf 1810649) (lf 1810649)) (lf 3277107)) (node (node (lf 1417381) (lf 7896026211044618059816) (lf 1417381) (lf 1417381)) (node (lf 120960239378628) (lf 97865662087176) (lf 120960239378628) (lf 120960239378628)) (node (lf 138554573095084) (lf 7748380198661611896868) (lf 138554573095084) (lf 138554573095084)) (lf 3260777))) (node (node (node (lf 109962438312073) (lf 7896107262643771342864) (lf 109962438312073) (lf 109962438312073)) (node (lf 135801968418967) (lf 9371909876321398472788) (lf 135801968418967) (lf 135801968418967)) (node (lf 52232641372183) (lf 1107983372787269644) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812360920) (lf 9003056050843736145988) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416393367) (lf 6862963500321660567580) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 91270269943834) (lf 8523341883) (lf 8523341883)) (node (lf 8389369885) (lf 1098987168514752526) (lf 8389369885) (lf 8389369885)) (lf 3440913)) (node (node (lf 126456052383911) (lf 6863008537417445982238) (lf 126456052383911) (lf 126456052383911)) (node (lf 127008023060679) (lf 2048161) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 1107975676205760538) (lf 15638241477) (lf 15638241477)) (lf 3506497)) (node (node (lf 3288703017) (lf 7896161319033439420456) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 1126015364691017736) (lf 7583965263) (lf 7583965263)) (node (lf 16846348531) (lf 115459727441956) (lf 16846348531) (lf 16846348531)) (lf 3252619))) (node (node (node (lf 43433863667727) (lf 6198808653873847435288) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 945844441561317384) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068439) (lf 14093533196) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711438235534524476) (lf 1126034060549718086) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 10478164998020239958028) (lf 7600896313666168111132) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325151) (lf 141304022728740) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 882787994900316182) (lf 8523604055) (lf 8523604055)) (lf 3244315)) (node (node (lf 89464347826477860678565896) (lf 7896107270340352737310) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 1107960283042775048) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 1098976173398310938) (lf 66528037642281) (lf 66528037642281)) (lf 3490121)) (node (node (lf 8855234388183685070992) (lf 8043618180232095678508) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948497) (lf 134148203331596) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576181) (lf 9076680881059448520742) (lf 139104664576181) (lf 139104664576181)) (lf 3506557))) (node (node (node (lf 12147990681) (lf 8855193843688383250456) (lf 12147990681) (lf 12147990681)) (node (lf 1414164371881811994) (lf 108856349040652) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564384981) (lf 1044917583901540366) (lf 14564384981) (lf 14564384981)) (node (lf 1056895) (lf 16779231350) (lf 1056895) (lf 1056895))) (node (node (lf 270367) (lf 8855392004271011168284) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 945853786940391474) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 7748434234160559046678) (lf 778333) (lf 778333)) (lf 3162407)) (node (node (lf 8560118009301034123428) (lf 8855419026968287068190) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035209) (lf 1107960283042889736) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 1044950569250865178) (lf 136904835670185) (lf 136904835670185)) (lf 3391829)) (node (node (lf 64324987412517) (lf 9298239972726016966702) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995625029) (lf 107756703137804) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975031351) (lf 1126034058402234406) (lf 69826975031351) (lf 69826975031351)) (lf 5829873768000938803216)))) (node (node (node (node (lf 40133852274697) (lf 8855193839290336739344) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633159703) (lf 8043735281518988918842) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416773) (lf 945847186716147724) (lf 16443416773) (lf 16443416773)) (node (lf 9150697582724241866934) (lf 1126027462137675826) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782210711) (lf 8855148809891132719132) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107373) (lf 108862456250382) (lf 12685107373) (lf 12685107373)) (node (lf 137453853442267) (lf 891810587452260366) (lf 137453853442267) (lf 137453853442267)) (lf 3514795)) (node (node (lf 125355869667493) (lf 6862963501421172195358) (lf 125355869667493) (lf 125355869667493)) (node (lf 1026937276964864197) (lf 14094180434) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1777873) (lf 135249997512726) (lf 1777873) (lf 1777873)) (lf 3391797)) (node (node (lf 1433647) (lf 8043618178033072422952) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 8560172030501967134728) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 7231925407792333471780) (lf 1974385) (lf 1974385)) (lf 3375473))) (node (node (node (lf 24740957921293) (lf 7822347307946563190800) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651925158) (lf 10805583884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 1044942872669356044) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140467) (lf 1126034060415500356) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 7969822190145161576584) (lf 7822203199355556839452) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228243487) (lf 16778534938) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 1098993765584617486) (lf 14832853149) (lf 14832853149)) (lf 3211543)) (node (node (lf 22542605918217) (lf 8043600158137004769310) (lf 22542605918217) (lf 22542605918217)) (node (lf 126458200129735) (lf 141304023384180) (lf 126458200129735) (lf 126458200129735)) (node (lf 1876133) (lf 891803990382395418) (lf 1876133) (lf 1876133)) (lf 3195205)) (node (node (lf 7583703081) (lf 9371900844932887904296) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 1126027459319103496) (lf 7583965257) (lf 7583965257)) (node (lf 16846315699) (lf 134151425392676) (lf 16846315699) (lf 16846315699)) (lf 3408249))) (node (node (node (lf 1216014783430770703) (lf 8043483061248158040088) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639129) (lf 1098966828892192776) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 15570108428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599005) (lf 1126027464285159506) (lf 16980599005) (lf 16980599005))) (node (node (lf 17044242358287) (lf 9150422815860589019164) (lf 17044242358287) (lf 17044242358287)) (node (lf 516145) (lf 945847192018108454) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 10066542614) (lf 8523603999) (lf 8523603999)) (lf 3440925)) (node (node (lf 128104447402149) (lf 7600977379558972555294) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 9126920200) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621357445551554600) (lf 945863679390810138) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3244363)) (node (node (lf 168229171789875) (lf 7896161321232462676012) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823237144659) (lf 801723200399654924) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641074869) (lf 9002902911963730853926) (lf 136905641074869) (lf 136905641074869)) (lf 3408255))) (node (node (node (lf 14228357272) (lf 8043618169236979400728) (lf 14228357272) (lf 14228357272)) (node (lf 12819325107) (lf 141301337702412) (lf 12819325107) (lf 12819325107)) (node (lf 14564368585) (lf 90162369609742) (lf 14564368585) (lf 14564368585)) (lf 2105599)) (node (node (lf 1319071) (lf 8855419025868775440412) (lf 1319071) (lf 1319071)) (node (lf 1548449) (lf 141304022843442) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 8560172038198548529174) (lf 761937) (lf 761937)) (lf 3326247)) (node (node (lf 8560118009301034107016) (lf 9298239963929923944478) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 7748371176069194350600) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150634525732254580904) (lf 137453047005210) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539285)) (node (node (lf 11363716799950966136868) (lf 9150485879449511854132) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327672045637) (lf 213004) (lf 64327672045637) (lf 64327672045637)) (node (lf 1684415537855774774) (lf 8560172053591711318066) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 8855139796094808195088))))) (node (node (node (node (node (lf 2483101701) (lf 7379409277394614468624) (lf 2483101701) (lf 2483101701)) (node (lf 16443154611) (lf 7896161326730020814902) (lf 16443154611) (lf 16443154611)) (node (lf 119311307530437) (lf 882795691481792524) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672215) (lf 8560181060790966075442) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238650343447) (lf 6198817663272125448220) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124085) (lf 2105356) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 127550328356878) (lf 16711884953) (lf 16711884953)) (lf 3187075)) (node (node (lf 29140078370853) (lf 9372080982320913285148) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450145) (lf 17248583748) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 7748524306153106620438) (lf 663585) (lf 663585)) (lf 3391789)) (node (node (lf 12483674284) (lf 7822203205952626606120) (lf 12483674284) (lf 12483674284)) (node (lf 1679437) (lf 91268592222216) (lf 1679437) (lf 1679437)) (node (lf 16980517069) (lf 16375513114) (lf 16980517069) (lf 16980517069)) (lf 3440993))) (node (node (node (lf 9740205152083120300036) (lf 9150368766067990708240) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 101717107859607) (lf 9298086864632337252424) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 137450093854732) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440295513) (lf 7748524331441874059332) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117659959279767) (lf 6862945485923151052828) (lf 117659959279767) (lf 117659959279767)) (node (lf 16980091061) (lf 135250735710222) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 137450899259406) (lf 8389369947) (lf 8389369947)) (lf 3326217)) (node (node (lf 161631296618535) (lf 7379481342685233922078) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630279) (lf 137453047652434) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 801730896981164058) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473723)) (node (node (lf 11879702695) (lf 9298059825442386935848) (lf 11879702695) (lf 11879702695)) (node (lf 122059751022790) (lf 108860778528776) (lf 122059751022790) (lf 122059751022790)) (node (lf 16175145169) (lf 107763145932836) (lf 16175145169) (lf 16175145169)) (lf 3539313))) (node (node (node (lf 42334217674757) (lf 8855391997673941401616) (lf 42334217674757) (lf 42334217674757)) (node (lf 3825655861) (lf 88519812956168) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 945864778902454284) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052860663513306) (lf 127556637229126) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1270046982769180699) (lf 6863008536317934354460) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325087) (lf 1157540563961659428) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 137454523580430) (lf 14832738461) (lf 14832738461)) (lf 3375385)) (node (node (lf 26940786647049) (lf 7896044219945569435678) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 747672307484426248) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 1107976775717404698) (lf 15638257863) (lf 15638257863)) (lf 3211591)) (node (node (lf 16174686383) (lf 9298239969427482083368) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 1126034056388968456) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 1126035157779660836) (lf 68727597867061) (lf 68727597867061)) (lf 3187075))) (node (node (node (lf 44533509398537) (lf 7600770210677578252312) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416524441) (lf 10804740108) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 16509747212) (lf 5973401685) (lf 5973401685)) (node (lf 14093889002893308837950) (lf 1126035160866668626) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 52231030431771) (lf 8043699236229295472668) (lf 52231030431771) (lf 52231030431771)) (node (lf 1056825) (lf 11141390374) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 1125990076862726166) (lf 14967038159) (lf 14967038159)) (lf 3490079)) (node (node (lf 97318121808009) (lf 9150512888952648220702) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502125705) (lf 738665108095582216) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835915977) (lf 137452107366426) (lf 136904835915977) (lf 136904835915977)) (lf 3162451)) (node (node (lf 133053122248883) (lf 7600959373956556062766) (lf 133053122248883) (lf 133053122248883)) (node (lf 119861130461395) (lf 10066509836) (lf 119861130461395) (lf 119861130461395)) (node (lf 9150688575524852891828) (lf 127554489745446) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 5829855753602429288464)))) (node (node (node (node (lf 4630814725) (lf 8043492064049366286352) (lf 4630814725) (lf 4630814725)) (node (lf 16443154597) (lf 9371900852629469298742) (lf 16443154597) (lf 16443154597)) (node (lf 14832804051) (lf 11006148620) (lf 14832804051) (lf 14832804051)) (node (lf 136905775308983) (lf 8560235103986494619698) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252030385236410391) (lf 6862900449926877265948) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094074925) (lf 16778534924) (lf 4094074925) (lf 4094074925)) (node (lf 6376087635) (lf 882795691481792526) (lf 6376087635) (lf 6376087635)) (lf 3260675)) (node (node (lf 1315079681179164676) (lf 7379454321087469649950) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1613893) (lf 945864782056669254) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 8560235088593331830806) (lf 1827025) (lf 1827025)) (lf 3457327)) (node (node (lf 11879686309) (lf 9150395800859894513704) (lf 11879686309) (lf 11879686309)) (node (lf 12249052440094493409292) (lf 7305712368694143107080) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980418733) (lf 137455328985114) (lf 16980418733) (lf 16980418733)) (lf 3539297))) (node (node (node (lf 92369178460297) (lf 9297978747454954586128) (lf 92369178460297) (lf 92369178460297)) (node (lf 135802505322675) (lf 8855392031758801862734) (lf 135802505322675) (lf 135802505322675)) (node (lf 47834326425623) (lf 1044932977064558604) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554793) (lf 115461874925636) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107210760) (lf 9150341751067296202780) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 1157560354231730198) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 945864778902454286) (lf 6241820701) (lf 6241820701)) (lf 3244303)) (node (node (lf 127005875364007) (lf 9150368773764572102686) (lf 127005875364007) (lf 127005875364007)) (node (lf 179226167279687) (lf 17248977012) (lf 179226167279687) (lf 179226167279687)) (node (lf 16242229476) (lf 1044925280483049498) (lf 16242229476) (lf 16242229476)) (lf 3408193)) (node (node (lf 3288719401) (lf 8855364989270316662824) (lf 3288719401) (lf 3288719401)) (node (lf 14899863750) (lf 8560235080896750436360) (lf 14899863750) (lf 14899863750)) (node (lf 16846332147) (lf 9002902910864219226148) (lf 16846332147) (lf 16846332147)) (lf 3342709))) (node (node (node (lf 25840603766799) (lf 9298239956233342550032) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639449) (lf 801729253485199368) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 1107994367903711244) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144052310303523002) (lf 135253218738246) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1286173) (lf 9297978754052024352796) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 1098968479837356068) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 738672804676976662) (lf 8523604059) (lf 8523604059)) (lf 3490073)) (node (node (lf 57727112224777) (lf 9297996769550045495326) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 1044909887320064008) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 945853783786012698) (lf 15503777959) (lf 15503777959)) (lf 3342663)) (node (node (lf 11879653521) (lf 7895990184446622285868) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 108856348885004) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768820) (lf 1125997774517977126) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3416479))) (node (node (node (lf 114910844559497) (lf 6862945483724127797272) (lf 114910844559497) (lf 114910844559497)) (node (lf 33539064487963) (lf 91270269943820) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385241) (lf 801723200399654926) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099733975230) (lf 9076897090125446414440) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581619609750) (lf 9298086840443081441308) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564861) (lf 891810591411847218) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 9002758787979561713686) (lf 14966972575) (lf 14966972575)) (lf 3260709)) (node (node (lf 128104447385737) (lf 8855392005370522796062) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 1044909887320178696) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 1098987168514752538) (lf 136905372803273) (lf 136905372803273)) (lf 3293523)) (node (node (lf 31339638579237) (lf 9298086850338686091310) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 90162369609740) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 135251071254566) (lf 69827109511255) (lf 69827109511255)) (lf 7600743184681767469072)))) (node (node (node (node (lf 40133852209157) (lf 7379454313390888255504) (lf 40133852209157) (lf 40133852209157)) (node (lf 30239992635415) (lf 8043681238323460374586) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368581) (lf 801731996492808204) (lf 14564368581) (lf 14564368581)) (node (lf 9372063017957968363734) (lf 1126015367509590066) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100615985504407) (lf 7822131141761518780444) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107757) (lf 91270269943822) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 11140382734) (lf 138003676356819) (lf 138003676356819)) (lf 3350935)) (node (node (lf 125906229469349) (lf 8043537107742221467678) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463588810756) (lf 17248600134) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1810641) (lf 127553416003606) (lf 1810641) (lf 1810641)) (lf 3309875)) (node (node (lf 1548461) (lf 8855256902879259574312) (lf 1548461) (lf 1548461)) (node (lf 1695823) (lf 9002812823478508863496) (lf 1695823) (lf 1695823)) (node (lf 131956697825452) (lf 91270471270436) (lf 131956697825452) (lf 131956697825452)) (lf 3309929))) (node (node (node (lf 900812294652559497) (lf 8043681215233716191248) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 105015642742935) (lf 9298239993616737894484) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907479) (lf 137450899259404) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812229816) (lf 134153572876356) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14563877015) (lf 8043555121041219354652) (lf 14563877015) (lf 14563877015)) (node (lf 4228309039) (lf 108862456250394) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 1107994367903711246) (lf 14832853205) (lf 14832853205)) (lf 3457297)) (node (node (lf 126456052433063) (lf 7379517371482252951582) (lf 126456052433063) (lf 126456052433063)) (node (lf 1035945575865450695) (lf 2105594) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15638241445) (lf 137449959620634) (lf 15638241445) (lf 15638241445)) (lf 3522881)) (node (node (lf 3288702993) (lf 8855392010868080934952) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 127552476479496) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 1126015366570065956) (lf 16577880275) (lf 16577880275)) (lf 3277175))) (node (node (node (lf 1215997190170869775) (lf 6715317487938654404632) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8120639513) (lf 1157540562082611208) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 1098993765584617484) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711438235534327868) (lf 1126035160061362246) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 14832607389) (lf 7822257242551085383708) (lf 14832607389) (lf 14832607389)) (node (lf 9371806279240076607646) (lf 1157522971909570598) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054815) (lf 891795194289274902) (lf 6376054815) (lf 6376054815)) (lf 3277083)) (node (node (lf 97318121824421) (lf 8043681222930297585694) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 137448080375816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 1107983372787269658) (lf 62129453998121) (lf 62129453998121)) (lf 3539273)) (node (node (lf 1466419) (lf 7822347323339725979692) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 135247849177100) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 1126007670122774566) (lf 139104933028053) (lf 139104933028053)) (lf 3539325))) (node (node (node (lf 14295474329) (lf 9297915701458217795608) (lf 14295474329) (lf 14295474329)) (node (lf 12685107379) (lf 108862456250380) (lf 12685107379) (lf 12685107379)) (node (lf 14564384969) (lf 10066509838) (lf 14564384969) (lf 14564384969)) (lf 1056893)) (node (node (lf 270365) (lf 8043744272225569259548) (lf 270365) (lf 270365)) (node (lf 2105535) (lf 1157540564901183538) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 97866601611286) (lf 778329) (lf 778329)) (lf 3211559)) (node (node (lf 8560081976655523119240) (lf 9150566932148176764958) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 6125057697579801018376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 14093533210) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424597)) (node (node (lf 64325255864357) (lf 7379517383576880857140) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045651) (lf 108856348983308) (lf 64327672045651) (lf 64327672045651)) (node (lf 1684415537923154006) (lf 1126035157913878566) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 6198808649475800924176)))) (node (node (node (node (lf 40134926016521) (lf 9150341744470226436112) (lf 40134926016521) (lf 40134926016521)) (node (lf 93694038668630720082395158) (lf 8855419042361449857082) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 1044926379994693644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372063017957162926262) (lf 134152364916786) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 100066162573463) (lf 9150296715071022415900) (lf 100066162573463) (lf 100066162573463)) (node (lf 12685107357) (lf 108860308766734) (lf 12685107357) (lf 12685107357)) (node (lf 137453719216338) (lf 945853783786012686) (lf 137453719216338) (lf 137453719216338)) (lf 3547567)) (node (node (lf 125356406538405) (lf 7600833264370896437278) (lf 125356406538405) (lf 125356406538405)) (node (lf 116561924391109) (lf 17248698450) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105561) (lf 16778444822) (lf 2105561) (lf 2105561)) (lf 3473717)) (node (node (lf 26941189316623) (lf 7600959370658021179432) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302181903) (lf 107761266884616) (lf 5302181903) (lf 5302181903)) (node (lf 1657395039200673872) (lf 7748434241857140441124) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3408241))) (node (node (node (lf 42333143965709) (lf 8855364976076177129488) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651925142) (lf 134151224172660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 13153894412) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140411) (lf 1126035159927144516) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 32437673631771) (lf 8043564128240474112028) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 747687708901818404) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 137453047005198) (lf 14832804045) (lf 14832804045)) (lf 3227927)) (node (node (lf 57727112241189) (lf 7379535385880762466334) (lf 57727112241189) (lf 57727112241189)) (node (lf 126458200178887) (lf 141304023400566) (lf 126458200178887) (lf 126458200178887)) (node (lf 16443547845) (lf 945847186716147738) (lf 16443547845) (lf 16443547845)) (lf 3260741)) (node (node (lf 7583703057) (lf 8855401018067335692328) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 134149546344456) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 135250937036836) (lf 16309182643) (lf 16309182643)) (lf 3424633))) (node (node (node (lf 1187857) (lf 6198817661073102192664) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 1107974028146950152) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 1099005860212703244) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980598973) (lf 134154512400466) (lf 16980598973) (lf 16980598973))) (node (node (lf 34636696870935) (lf 9297996768450533867548) (lf 34636696870935) (lf 34636696870935)) (node (lf 516129) (lf 1157540564095877158) (lf 516129) (lf 516129)) (node (lf 14967070935) (lf 1098960780235325462) (lf 14967070935) (lf 14967070935)) (lf 3473693)) (node (node (lf 97318121824393) (lf 8043699237328807100446) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 6124994647185017716744) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361843598065704) (lf 1044942872669356058) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3293515)) (node (node (lf 168229171806259) (lf 9298122878036193493036) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823505580115) (lf 882787994900283404) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664330421) (lf 9076689888258703278118) (lf 139104664330421) (lf 139104664330421)) (lf 3473791))) (node (node (node (lf 14228553880) (lf 9298059816646293913624) (lf 14228553880) (lf 14228553880)) (node (lf 138001528610995) (lf 127550328414220) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885013) (lf 91262015455246) (lf 16711885013) (lf 16711885013)) (lf 2105597)) (node (node (lf 1319069) (lf 9150566931048665137180) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 891820489163980868) (lf 2105533) (lf 2105533)) (node (lf 1056861) (lf 107762206408726) (lf 1056861) (lf 1056861)) (lf 3408169)) (node (node (lf 12550791341) (lf 9372026940224896368670) (lf 12550791341) (lf 12550791341)) (node (lf 647245) (lf 90169080578056) (lf 647245) (lf 647245)) (node (lf 9150666052579047833768) (lf 15570108442) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359063)) (node (node (lf 101716973740197) (lf 9150512901047276126260) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262711230546) (lf 134148203429900) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204444672243) (lf 107764085456946) (lf 140204444672243) (lf 140204444672243)) (lf 9297861653864642740240))))) (node (node (node (node (node (lf 4630585349) (lf 7526983229984559317008) (lf 4630585349) (lf 4630585349)) (node (lf 12416622757) (lf 8855392018564662329398) (lf 12416622757) (lf 12416622757)) (node (lf 14564368595) (lf 891802890870751244) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672183) (lf 108863597101106) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830836387863) (lf 6346391615862070296604) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 134148203487244) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 213006) (lf 1794139) (lf 1794139)) (lf 3195139)) (node (node (lf 29139809902597) (lf 6420223629252828135454) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105521) (lf 137452108128324) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 108861718052886) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506477)) (node (node (lf 1417261) (lf 9297942731852075089960) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 9002758780282980319240) (lf 5436448837) (lf 5436448837)) (node (lf 16980517037) (lf 16509747226) (lf 16980517037) (lf 16980517037)) (lf 3473761))) (node (node (node (lf 9740205152083657170948) (lf 9371729694952907980816) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 135802102669463) (lf 9298113886230101524552) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427317907539) (lf 882803388063301644) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440295481) (lf 108864805060676) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1253401) (lf 7600815248872875294748) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 16778534926) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 891820483057057806) (lf 6241869853) (lf 6241869853)) (lf 3178765)) (node (node (lf 161631833489447) (lf 7600842271570151194654) (lf 161631833489447) (lf 161631833489447)) (node (lf 47834058006599) (lf 141304023105618) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 882795691481792538) (lf 1892581) (lf 1892581)) (lf 3522875)) (node (node (lf 12819226791) (lf 9150503887250951602216) (lf 12819226791) (lf 12819226791)) (node (lf 13960339654) (lf 9002902895471056437256) (lf 13960339654) (lf 13960339654)) (node (lf 16175145137) (lf 1126007669988556836) (lf 16175145137) (lf 16175145137)) (lf 3178869))) (node (node (node (lf 9887797112474236461060) (lf 9298113855443775946768) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3825655849) (lf 725162012505718792) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631447) (lf 1044943972181000204) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144052860663513274) (lf 9003056051943247773766) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1270064574955225115) (lf 7896026204447548293148) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 17114325179) (lf 1044925284308811812) (lf 17114325179) (lf 17114325179)) (node (lf 16980353181) (lf 16375513102) (lf 16980353181) (lf 16980353181)) (lf 3408153)) (node (node (lf 57727649128485) (lf 8043618172535514284062) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 801715503818178568) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 137450093854746) (lf 15638257831) (lf 15638257831)) (lf 3227975)) (node (node (lf 11879686313) (lf 9372026945722454507560) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 1126035155900612616) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 7231925408891845099558) (lf 66528305913909) (lf 66528305913909)) (lf 3219847))) (node (node (node (lf 82209907429036952849072140) (lf 7895918115857467949080) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 90170758299660) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 2048012) (lf 5973401673) (lf 5973401673)) (node (lf 140204578889951) (lf 134155988795496) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 86441664369572614550765582) (lf 7822347314543632957468) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 401441) (lf 17248337958) (lf 401441) (lf 401441)) (node (lf 17114587351) (lf 7231871356900223533078) (lf 17114587351) (lf 17114587351)) (lf 3522847)) (node (node (lf 128104984289445) (lf 9371873817837565493278) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 747672307484540936) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 945864778902454298) (lf 136904835915945) (lf 136904835915945)) (lf 3195219)) (node (node (lf 133053390684339) (lf 8855337970971087274030) (lf 133053390684339) (lf 133053390684339)) (node (lf 133055269994707) (lf 1098960780235292684) (lf 133055269994707) (lf 133055269994707)) (node (lf 9298262528114529304756) (lf 9003056034351061729318) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 6198790635077291409424)))) (node (node (node (node (lf 1122313) (lf 8855148803294062952464) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 9298122883533751631926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 1098968476816801804) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310323383) (lf 115460666966066) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1252047977422454807) (lf 7379409283991684235292) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094074909) (lf 17249026060) (lf 4094074909) (lf 4094074909)) (node (lf 6376087579) (lf 891802890870751246) (lf 6376087579) (lf 6376087579)) (lf 3293443)) (node (node (lf 1315079681447600132) (lf 7600815249972386922526) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 46734412161093) (lf 1044943976006484038) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 115458787917846) (lf 2105567) (lf 2105567)) (lf 3162419)) (node (node (lf 1450157) (lf 7379517376979811090472) (lf 1450157) (lf 1450157)) (node (lf 14027432133) (lf 7748434226463977652232) (lf 14027432133) (lf 14027432133)) (node (lf 16980222125) (lf 7231871364596804927524) (lf 16980222125) (lf 16980222125)) (lf 3178857))) (node (node (node (lf 109961364504713) (lf 8043618164838932889616) (lf 109961364504713) (lf 109961364504713)) (node (lf 100617327796375) (lf 9298239990318203011150) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003799) (lf 11945787404) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554777) (lf 1126015368717549636) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10330573028833030774792) (lf 9297915703657241051164) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341807) (lf 137449759227926) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 1044943972181000206) (lf 8389369933) (lf 8389369933)) (lf 3375377)) (node (node (lf 100067236446375) (lf 6862999530218191224862) (lf 100067236446375) (lf 100067236446375)) (node (lf 179226167328839) (lf 17248993398) (lf 179226167328839) (lf 179226167328839)) (node (lf 1908965) (lf 11006148634) (lf 1908965) (lf 1908965)) (lf 3440961)) (node (node (lf 3288719377) (lf 9298086847040151207976) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 115457848393736) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 9076689887159191650340) (lf 16443662547) (lf 16443662547)) (lf 3162487))) (node (node (node (lf 43432789811215) (lf 9372080975723843518480) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639541) (lf 882794046778015752) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 137452241600524) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 16778838086) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 7379535384781250838556) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 137449960644644) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 747680004065935382) (lf 6376087583) (lf 6376087583)) (lf 3522841)) (node (node (lf 57727649128457) (lf 9371783745845017919518) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 9126903816) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108013067185733798) (lf 1044932977064558618) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3424585)) (node (node (lf 16174686377) (lf 9297942734051098345516) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 127550328258572) (lf 16174948553) (lf 16174948553)) (node (lf 1675405039931916340) (lf 8560172046994641551398) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3441021))) (node (node (node (lf 114359947894920) (lf 7895963151853741735960) (lf 114359947894920) (lf 114359947894920)) (node (lf 34638576115739) (lf 91268122460172) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973286937) (lf 891795194289242126) (lf 5973286937) (lf 5973286937)) (node (lf 1153061709118423230) (lf 135256305746036) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 122058542678175) (lf 7896161312436369653788) (lf 122058542678175) (lf 122058542678175)) (node (lf 1564857) (lf 945853783786012705) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 1125991176374370326) (lf 17114587295) (lf 17114587295)) (lf 3309861)) (node (node (lf 128104984289417) (lf 8043744273325080887326) (lf 128104984289417) (lf 128104984289417)) (node (lf 119310502109321) (lf 9127018504) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803241) (lf 1107994367903711258) (lf 136905372803241) (lf 136905372803241)) (lf 3342675)) (node (node (lf 64325255864371) (lf 9371873826633658515502) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369477) (lf 91262015455244) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827109511223) (lf 16778575910) (lf 69827109511223) (lf 69827109511223)) (lf 7895891089861657165840)))) (node (node (node (node (lf 40134925950981) (lf 7600815242275805528080) (lf 40134925950981) (lf 40134925950981)) (node (lf 65424633258023) (lf 8043699252721969889338) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832804037) (lf 882796790993436684) (lf 14832804037) (lf 14832804037)) (node (lf 9372063017957968363702) (lf 127555295051826) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118208171548823) (lf 7895918118056491204636) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107741) (lf 97867339808782) (lf 8389107741) (lf 8389107741)) (node (lf 122060556427474) (lf 1098969576328445966) (lf 122060556427474) (lf 122060556427474)) (lf 3449251)) (node (node (lf 125906229502117) (lf 8855193846986918133790) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459212463857246212) (lf 1107994370789785670) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105565) (lf 1126027460258627606) (lf 2105565) (lf 2105565)) (lf 3326259)) (node (node (lf 11879686309) (lf 9297978760649094119464) (lf 11879686309) (lf 11879686309)) (node (lf 5436465223) (lf 1125997772504711176) (lf 5436465223) (lf 5436465223)) (node (lf 138554572898476) (lf 9002758795676143108132) (lf 138554572898476) (lf 138554572898476)) (lf 3342697))) (node (node (node (lf 15944059559941) (lf 8855337954478412857360) (lf 15944059559941) (lf 15944059559941)) (node (lf 135801968320663) (lf 9372081014206750490710) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 891820483057057804) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302006923448) (lf 135253084520516) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12416393353) (lf 9297933718055750565916) (lf 12416393353) (lf 12416393353)) (node (lf 4228309023) (lf 1318938) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 1044950569250865166) (lf 14832853197) (lf 14832853197)) (lf 3490065)) (node (node (lf 1384489) (lf 7600878300367170224158) (lf 1384489) (lf 1384489)) (node (lf 117661570236615) (lf 1108019656671526945) (lf 117661570236615) (lf 117661570236615)) (node (lf 2007269) (lf 801731996492808218) (lf 2007269) (lf 2007269)) (lf 3547567)) (node (node (lf 7583703085) (lf 9150539916047970631720) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 9003056017858387312648) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 127554355527716) (lf 16577880243) (lf 16577880243)) (lf 3309943))) (node (node (node (lf 1216014782356914191) (lf 6862891440528599253016) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639157) (lf 1044923633363648520) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 1108000964973576204) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025498824769596) (lf 127557442535506) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 120958896832669) (lf 8043618171436002656284) (lf 120958896832669) (lf 120958896832669)) (node (lf 516157) (lf 882796797234806822) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 945838390623027222) (lf 8523604047) (lf 8523604047)) (lf 3293467)) (node (node (lf 101716168335525) (lf 8855337962174994251806) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 882780298318823432) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 137450899259418) (lf 66527500509225) (lf 66527500509225)) (lf 3162443)) (node (node (lf 32439284441139) (lf 7896134299634698403884) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 738672804676943884) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 8560181054193896308774) (lf 139104933028021) (lf 139104933028021)) (lf 3359103))) (node (node (node (lf 14295670937) (lf 7600842268271616311320) (lf 14295670937) (lf 14295670937)) (node (lf 138001394393267) (lf 108860308766732) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885015) (lf 1098960780235292686) (lf 16711885015) (lf 16711885015)) (lf 1056889)) (node (node (lf 270361) (lf 9298122869240100470812) (lf 270361) (lf 270361)) (node (lf 1548473) (lf 11946696754) (lf 1548473) (lf 1548473)) (node (lf 778273) (lf 7305793441184017317910) (lf 778273) (lf 778273)) (lf 3260711)) (node (node (lf 8560118005452542083208) (lf 9298140884738121613342) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 6567779555349635563528) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063144) (lf 1098993765584617498) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473749)) (node (node (lf 64325524299813) (lf 8043618184630142189620) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158341) (lf 115454224056332) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684415537923153974) (lf 7305793456577180106802) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 6862891436130552741904)))) (node (node (node (node (lf 40134926082057) (lf 7379481334988652527632) (lf 40134926082057) (lf 40134926082057)) (node (lf 101717107957927) (lf 9150566947541339553850) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 11140382732) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 135251876560946) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117658348617879) (lf 9297870667660967264284) (lf 117658348617879) (lf 117658348617879)) (node (lf 16980091067) (lf 115459526115342) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 1044932977064558606) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 125356406571173) (lf 8043555122140730982430) (lf 125356406571173) (lf 125356406571173)) (node (lf 125358017413317) (lf 1157559258746617938) (lf 125358017413317) (lf 125358017413317)) (node (lf 1777825) (lf 1126034057328492566) (lf 1777825) (lf 1777825)) (lf 3506485)) (node (node (lf 34637770711055) (lf 7896107275837910876200) (lf 34637770711055) (lf 34637770711055)) (node (lf 6375989263) (lf 9076680864566774104072) (lf 6375989263) (lf 6375989263)) (node (lf 1657395039200477232) (lf 97867541135396) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3457393))) (node (node (node (lf 42334217707533) (lf 9150512881256066826256) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076626847213796245654) (lf 16778535041) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 1098986069003108364) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067229371) (lf 8560235114981610897478) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 50029859676187) (lf 9297942725255005323292) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 882795697723179044) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 15570108430) (lf 16980353237) (lf 16980353237)) (lf 3277079)) (node (node (lf 57727649128487) (lf 7527109338470707314718) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 74767730311176) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1044926379994693658) (lf 16443547813) (lf 16443547813)) (lf 3293509)) (node (node (lf 11879702701) (lf 9298122875837170237480) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 135249057988616) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 16778559524) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3449251))) (node (node (node (lf 9346855575561) (lf 6420178589958019465240) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 137449759113224) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 1108013059601661964) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549853) (lf 135254024044626) (lf 16980549853) (lf 16980549853))) (node (node (lf 52228882915351) (lf 9371783744745506291740) (lf 52228882915351) (lf 52228882915351)) (node (lf 499769) (lf 1044926379994693665) (lf 499769) (lf 499769)) (node (lf 14967070927) (lf 1107967979624284182) (lf 14967070927) (lf 14967070927)) (lf 3490077)) (node (node (lf 101716168335497) (lf 7896134291938117009438) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035271) (lf 6567716504954852261896) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803303) (lf 13153894426) (lf 136905372803303) (lf 136905372803303)) (lf 3342667)) (node (node (lf 102816619602099) (lf 9372080991117006307372) (lf 102816619602099) (lf 102816619602099)) (node (lf 185823505596499) (lf 891795194289242124) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298276040563618513108) (lf 1126008769634418726) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3506559))) (node (node (node (lf 14228553884) (lf 7896134288639582126104) (lf 14228553884) (lf 14228553884)) (node (lf 16845889723) (lf 127554154201100) (lf 16845889723) (lf 16845889723)) (node (lf 14564368537) (lf 97859890528270) (lf 14564368537) (lf 14564368537)) (lf 2105593)) (node (node (lf 1319065) (lf 9298140883638609985564) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 945863684692525124) (lf 1515697) (lf 1515697)) (node (lf 729169) (lf 9002893895968383074326) (lf 729169) (lf 729169)) (lf 3424553)) (node (node (lf 1433773) (lf 9150359772062875484200) (lf 1433773) (lf 1433773)) (node (lf 745549) (lf 1125990075923202056) (lf 745549) (lf 745549)) (node (lf 9150666052578913616040) (lf 1099005860212703258) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3318163)) (node (node (lf 12416622771) (lf 8043618185729653817398) (lf 12416622771) (lf 12416622771)) (node (lf 12544308436063486623812) (lf 135247849275404) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905775538391) (lf 9002893911361545863218) (lf 136905775538391) (lf 136905775538391)) (lf 6198817656675055681552))))))
set_option maxRecDepth 524288 in
private def p28197 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3df629c83209ebf1a0433f854506b63d7a743c5491d0d3a1629d8e8484a7094c0a94e878b6a3a1a7bdc7a30d6f1e2c35b4f79837a0efc0334f7788360c827bac5ab0a623cce2a1852c8ad315a4296469b89661a6c7994a238896027a4bcc35d063d1b7e3c586de929f16ac29649018a8a0dea2bbc6810cfe15142bb48df8a7a14b2450c94f1202237c06188a0929f25e44a780bf14453dce2d78e768dcf19f433d86488d3b1a743734f718d0219f47b7c5370b2525e606080bd12f13dae1ae802e8d2f1f3c34b8f6a8d371b7c34d87d30cad3db60ef82829ed71dd41fe4f698a820c827b3c07700693d9614b84b31ec703d40694f4d81ee3d32364c7bf0d913d8639782ea9ebf14cc2ba4f3d81ee3cf27aec6c90f7e1aca3bcc69b0ef11c863ec87208d9b1e2c3664f5b8362168a7acc0991da93cce14b80d28b8b17147994f57860e0c0c7874f558dc61e027a9c5070d6b1b243df87848d331a6435a4f518f361b8e3ec86e29e573cac3ba4f4f8a720c8a7a6c0af0db2034a7a5c7110f631f1c3d84f4987b63d1e4fa81d89e8b1dac1ed468d8d1a00027a1c0b101453d0629f811c9e7f0dc418f4f2d862e3b0e796810c8d731a7435c47059d861c1275fc1fb0e361b1a59ec53f1d7d1e7e10b85c316791d46340867d0a6e164236cc6d90f9a1b1a2bfc6990f3d15f62bf85270af917a63d087508bc717a429485e28e071a743814f3d80d63cee35986970d9202ba79cc32d062a3cde74487429e6b06f41df85a29e670a4432b4f31852e12cc31586570f761f2e3e687ca9e5f003418b87410de2043a748c5af1d213cb6377873f8efe1cfa795c7bf0f9d3ca609a818303d11b3e34e86ce9e4f0f7c3b5c0010ed61e643464eb9804a1bcc34fc7c50d3d1bee37d8eb906593c96225833c9e4719ec27585249e4312ec06b4f1f858a03ba78ec56f0c7122de78e828b050e22da78ec8b3052a23724f2c3c913c926664cc80d29e3714cc1914f1981fa0a74160830a92a3254424b4f178a82047278ac5350239217e028804f10bd279618c83768c3b137c4f2861c9e27143c288830a9e230c6425e839293cb12d425b832290ef219402688768e5b1cb4175461d87861874292495187ca0f9c2dc849a924b2544028804f124925464a8804d13c93c0e78182ea9e1f04440bd461d86b20e9230cc6190a561872786c5b703cd3c2e34e878c9e1304ac11c47bd8d2e1ef24ccc5070db21f343c1498193320af44c04f078f9a1c12782c0fd098a035a3b9c7cd0ee51e2634d87890a0d3c0e39587d78fb21f5a780c6d10d771f1c35d471b8f9a1c6a77fc4810c6d3bf616082c31dbd1b4e3d986d29df714cc1904ef984fa08a477bc5bb03d13bd62b986389de7150408f4a6994d2299c1854ef18b6614b2777c5ad0a593bb608882a1041d3bae297852c9dd30a840e3830a9dcf0c641bd4ee589c6125a771c0fb01fe2172770c20702ae047276fc54d02691d6e3ad86ba9dbb080c0f34edb88fe3b5276cc20300f13b5e2dd852c817703fc24180ba9dab03fc05d40e981f60b140744ed39da21d1a766c2971d993b463d986ac9d9f15146db46658ce61992766c67509660bac069872d1d971f3436c4ec98b423b1e175879f0f421cc2762c41107d13b0e3e6879c9d8316dc296477d8fb21df23b1c79b0fb21d8a75fc20d023d1afe3cc86be86131484184830700e11d2e3bf874a8d171a2c0004ebd9d1e1b4a348c0010d1f1a4434746958d2a1bea75dc6fb065e3ae634a874c8d131a243a2832e8d571f1c3554eb78896029275ac5170a1e125a508c42b141f0cbc506c3df14131d143adc7c70ecd1bd63d9875a8b8719f433d86f50c92191413585290a5616b42d985b90b76170a39cc3170d0b1ce434286838d0600023b6c00d021d17b628783a88b87048417a8303047619fc57c8b1d165a2cbc10b81dd0e221c5434486910f621db42f685c3083e10ac58a833b06b639ec59486231421170e58e8b2f0d0219fc33e851d0a1e17e41ed86230b862ca4507857506b6115a2f6cb1d165a19fc33d851d0a2e107458283f707b628242f68a0c8de31a543784eb38b760a043234eb19d121d92742c6810cfa3a1273fc0011cfe043a37ac5170a1e1bd424b4eaf93ea0f72754c77f0ed93a4e3cc876a9d0b064c2c94aad87be07744fac76d0efe1c5237ac1210cfa19ec2dc864704d60a04749852d1d522be44fa8e850dea085c55646f58dea14ec2978acb16523ab609e812693eb048417a83030476148428e82fd165e2c5429b85390a7614bc10b8b2d041e2c141ba8acb165207cc1a289f49d570e5419e4ea98cfe19ec18182f50c2a185c22682389d2719f433d85b90c8e0a0474946f58dea1a2438881dc9d4f060408f4ea58302046a751ce750e213a860ec8e9f8e223a7634486f5024d2ab610a8aac9d37085c0ee4e998e1e1ba63e286e89d2f07cc0ed4e939d2e3a4a353c7c50d4d3a5e29386810cfa148428b830906060bf474885930326083c06b83931d2b104403f4e938a4e1a0433e85909d2319fc33e84130bbd1c4e3cc87129d1f1ecc3454e8d88220c8a3aec77f0eb93a2e19787599cfa1d62744c7c50e713a1e33f867b08921852742c5210a1e112c1d4833c9d070434740c0011cff1ba43e286829cfb1f1c3a24e7b9572124458e4e798c2a08cc22c4e7788960faa73ac7c70de9) (q (ReplayFast.packedGroup 6 0xc2a53dc64f0b9929e653d8a79061540d6311855ca0670fdc2e85031842e07622e6c6230b9940be0f5811ca05b1ed437b50258a8e4092815c211024d3fb62178feca05310ac1965027878a0ce2812c15b02613c0e7818662a047097c0bc5021872a107c19b501f879a2c5280ec53502da0d9c2bc501b87b6406619f841f06752dd60038b7486c7112c792833b07860cec7fe83632001405e389868ca02b16e41f483e708764002809ce81021540463258647059a39e2807c4a1062d403612e8634a01716e41f342439fc61bba11fc24305de08fa804c26b1d35401e0cd8128a00b050c0935003881a0fa2800c493092a14927ffc40f07cd3ff62dc83ea9ff3151c7fc4ffb8d0a0c4a7fcc161044a04ca7fbc74b06593fd62d68ff38a6214b27f8c2191f9d3fbe1b88efa9fdb086c0494feb86ba0c827f4c35706713f9e2a2835b06713f961e0831e9fb715147ed4fe3800a1a427f0c21b02513f7e37282ea9dd33ba43db4fdd8b763f527edc35b067515d62bc857504ce3f6623b86349faf121c1ef4fd58a6614b27e9c0b100653f46006800517013f3e0f981d89f9b0cfc1f683209f7717e42ab81269f6f08440f44fb5868a0cb22fac5f90bea19cc15c8ef59dea198a7d0c2111f3f04dc0994f9d82b204627c9c6230b9d3e4618f8323067e0fb47c6c32d141328241ed4f8b800e1a427c2c6910e2a07627c0c209023d3dfe31d852c8093017c0244f79868e0cb27adc14d000a042a79ac21102693aae20f8eaa9e633aa43774f21867e0c4a78fc05f00061a2c35480489d33076474c810e9e3b16ec11781e89e23002408548df8b5a237a785c7b10bf13c261fb83da9dff02c403d4ef58f121f7a776c2191f7d3ba675483da9d9b1a1c73e832c9cf712441ef4999873a0cba43bc59f10bf15fc3c147cd81ea26623e3c3bd1f411f1607b8f808d3703d434d47bf8cea3cc23d9c67b1f151ea642f88768f4f03d476647a18cf23e42254c4a91f091e6633a8f8c8b8b19dc2e247918cf23d6a3c5c67f1e391dfe12f8ee88ea7096478447378cfe3bd2315c6770c5518a633b86288cc719cc33146538cea194a035c0f900d5019e07c80668b3b19e42ce40af81ee02ba055c0f7015502a607b80a8815b03dc05646578cea195a328c6750ca1195633a86548b3f19e42cf47278e6e1c9a384c7370e111b8639b86e08e531e2c3a946e58f161b92000c72900011c5e39487168d871ca436146a58e521a9236bc77f0dad1b063bf86c08d471dfc35147618f421d82386c7a10e191dd63df87748e9f1efc3a747238f9a1c8a3c7c7990f511b563cc86d48d531ecc354478d8f8e1e42350c7c70d411e1e3e287a68f0b1f143c745078f1a141a3c1c7870a0d1e063c285068e671e0c28347318f02141a175c73305d51a4e39882ea80031a4c00046878d0e0002034c0f900d1039e07980e68b470eec2d14e798cf63e722eec67d0bb92c7633f8efe962b04047cf4add82023e4a56ac0f91ef12ae633c8f3493cb11ec4f24aad81fa3c82555c0fb1e3d27f61e48f108e6b097c776406f820201ba038c10100e1035e07e80d681db03ec07645a98d0216a231cc67f0c7119c633d86708c6f19fc31b46358cfe18d2319c67f0c6503ae07d80ea81df03ec077466f8cf619ba336c67b0cd919ae33d866a8cc319f4330472f854e3c1237fc2eb0e5e1efc37f472b85d6141c78587348da31cac17543ad85d61cdc39a43a7875a14341d343a3966a0e8c74786d10fb316e477547458b5e14b2385c7d90e151b4633e867b0a2e143c59a86d10b663eea368cb1d1629170e10881dc87472c542e183a30cfe19ec74785b50c2a113420f867d166a3dfc322826b090e2aac55c8aa31f6e036c19780cb0e8a1f1c36845c38746170c747867f0cfa19ec28e850f13fa2cd42d98f7f0c8a185c30a826b090e084420f8459046e2b545568adc93fb3a3c33f867b0a3a143c73c43a38a42143c1d18e8f0cfe0c0c17e8b29166a2cbc7598af9163a16e42968aa31f6e3a1429b8acb165a083c31189fc963b2cbc7da8b1d15463edc73d8a0e93fb07cc4fe4fcb801a0c527e4c21103c93dfe33e867b1efd1e7e3cf8af89f8f16f429645c38b862cd27e2ce7d0e213f0e21b832e9cf316dc73c86169d6719f433d8eb2925b24b402788249f83259c02688429f7f188c2fc4fbd865e17e43a487b58f321ed27ddc4970c893ee6028805310153ede1ce8b149f6b2c542158b1c9f6707ac2f04fb182fa164a75dcebb02513ebe2488a109f5b39d439d4fab95ce2be410a8aaa9f5304a4347c0010d1e1be27d3c22f01493e961978fa380021d143e386869d1f19ec295867d166a191c0c086810a4e19f42c94831924a20c2356c0db00b6000474786ac9f43006c0da803b1e79168e33c81bb0aaa168a7cfc1c900e13e7627086709f37139c22b4f99816e01f27cbc22b03d20b1404e4f95879212dc29245a18cf216827c9c3d100e13e460d8859e8bbb177425f86609f1f19f413185d70c693e3614b86549f1714bc27782d30ce219bc799c5b31e653cfe2998f3e9f1314e418f4f8788ea13941e185249f0b0c3c1db838c9eab141c7aa80e681a703e401e84b101a53af607a82930076034a062c0011d7a03127c1c5af08260fa27c0c25508e21ad628386b501553dfe2d986468df71bec0934f3b81f209542388f3b00d1) (ReplayFast.packedGroup 6 0x99404e4f318c462cac2ae4f1f868a0c5278cc16302613c461e981d100e1262e23a898a9e03097483386390c022002076c54d0679026e165809b09d203b276cc4e301dd0a6e0e3829b06153ad60ad85470af53ace08080ff1d651d4607d80ff0ea13ace0ac802c9d5f03f407f8ed89d1f3a3c18b4eab85021262542c54915093a4659e841c9d1f3ac41ee4e87885a283a742c0fd01fe01ea43fc10101f603fc43f87ef009e219a59dc10101fe00b259ac5bd07cd2cbe2c98595054a130c3304b2d878a07142d44b2b8e961e52594c54d06712c9e2938b238b32164c58fc3cb0b512c260018686960b14e4208832306420f9c1f4836f09ba262a57dc4e901d52be6049832f0d861d3257ac5bb03cd17c673a8e7d065a17c40934ae78b760792569c21520e12b2e12e900d0c7218043058eea958b11dc31b4aab88e60f8422d4aa3889a16d41f3473784ce1cda547cf07031506de0db859e9013050c2ae8809024d15ae23a8483014515a62b58568950b115419e46d98db202aa530c4e915552956242863893f712dc25e83e893f301fc03d82611da927be35586bb00b63aac04941a1834240da1b1c1a106c527ae0d0901493270684800498b83423e524b1c1a11f0d18760d0861c8eff06843bf494583423c62292c1a10a490c2e0d0830a865310ac1944811902225da46ec0bf11b924b639f87aa923f17441ee891b9d521eaa484cf3107b923fe0068ec30629216644b808510b12156445808710a9221e472895d017a285a435c887123e030448d484387c2125a41fc6990db920f63c687b10aba3e842fc48279212264c043886a904b08540ec48218e7e0c52408ca21017a23fa3d4c6ab00b11d46117809c8d031ba4086467f89220f7233ec00d062519ee1fb83148bdb1c4c0ec452181b6032c78080928a2f2514499808910c1143e20983e68747006c79e43998b7214b2184c5eb0cc90c1e0ac80328607003418b41a18a420e8c2f681a085fb04f409241a183420cfc74783388363056408d41a1836214e40d086810cfa05fc2c941b18d0219f42908517036214bc1c98590836306c43d48b2a83633a3c340867f0cfa19ec290851706120e8c7428e87102206c43a882fd072616442948615083e2b4c5938b09151e00341fb838b06263ac41ed42fd8ea21704184881103620e8c74285511d1e1a0433e85390b2614b40c385b706062bec5698a8f03e60bf4004835d021e090c53043039d0a0e8c74785210a1e0c1c181839902f51d46184881103623a3c29085170ea20e4c29c852d0b562cea3a8c751167520461d18e871d690bf60ea86810cfe0c0c17e820f15a607cc4fd898b0aa627e2407ceaf03b50c2659a830907aa145c28784970361202634a879686132cd42a8867f060e0c0c17e83091646202458f862307463a1475987a9158a083c57a81f313f60d7452a817b029a2632404c1a10cfa19ec2d68f7102fa191a184c809165a16e433d867d0c8e09ac74785e306123acc29683850a722b2c5828af9001a0c4c3a087171d2d202629b8e90900314dc29647ed842207ac0f247a98a42145c1c983088f3f04dc81746e794120cba362c3db03e63d1a184c1a10d0219f433d85970b2205f4294864683630684340867d0cf6191437385291f6106860d083a31d1e1a0433e85210a2e143c742852d0a720e4c2cb8187150a2c14565800b071606c408586ef0e7e0c4c19f83088bc714ec29641b1874604dc83581b08b3b1f2c3994577a03215721ccc35d06130ea419c42f5801a042a0d8c577165106861d18e8f0342084409a81b10b762cd20d8cae7042219fc33d879f1f56115430c41a1834216cc59a41a18d0219f429485930b220e8c747867f0cf6148428b850f165e0ea455183091e22048409a813106720cf417a80830132026c3d481a1104220044128823104e0e641cf82bf125616742a88623165a0e4c4fe85e306ba3d5a0d0c6810a42143c1d48aa306123c4409083a31d1e04d419e82f50106026404d87a90cf606841cc839f00a6203c40882bd12590686294867d0d0216442c985210a1e0ea455183091e2204841d18e8f026a0cf417a80830132026c3d48187070a19fc33d883d101220fc3f688430362095423881a10d8a02b478f8a8483430afc0d0492d8f4224ae3cd89278fae198a3d4c6810cf61ea449380511f820af40d7804d12c60efc2cf879b03431c2c0d049278d0219fc4938399125a013c12a8471125606f42cf87a30d9a02b402f8a84924f1a0433d89ef13d60efc0de859f0f361f5c493851d89b60afc33142f58a3a143c18182f5047a16f422d4f118a5219f434085910b2614840c383a30a2e2a141c98e851ebe2ca45738acb20d63c4474ece9d0dd541c63478126a05739d4815506f82b204c2836c6c9015d41ae747906a9fef107c7fb506b827a04dc0988ae6a0d30d141898f37065515de2978576a0cf097431b506580e201bc0e68032a0c7035c151807ca0c3144c285847f08f2254282fc4c1053a035a82ec4b50935416e2dd8edca0b30b3c07750579f460caa82ac6230ab13cd60cd8f349f8b3f140ec5053814e00ca828c2c90479413e3e5872ca09b10bc1ed504b842204ca824c05100d1411e10b8126a08b086c0935043883e41061f683e6a07f107c1f683e2a07b13b4077503b8432077281cc68d0daa031a81bc2a1037e))) (q (q (ReplayFast.packedGroup 6 0x1b740694735896619d40678101105e03fc43d80fb128e2adc28f830101e203f47b083bf11fa18e4882855115721e8c3d2857f0d6e0eb489182491336231439b8607142a228423784db0f050a3e0678101105e161c2c78a1d142e00f4258828f0dba3d8a147c101105e0efc0de81098afe167a067cab7020220bc07f887b06020bec28c830505be0b8414980cf051e0a5c4e989f71442161c50e8acd001e006400d8109133628542e081110e6a19840bd85bb0ad12b36080882f077e03fc43d851f00d63cf435b846d08e21e8c50d88fd0b42154486f410993a627dc080882f01fe21ec1808305001e006400d80111336285434881110dde05ec08485690ba62b32895c65707721672764c1bd077e3b22894c0fd02021fe446b8ab7036a06f445a858711f5449628882f30cdd217e1df885f157119b655b912721ae170407d80fd01fe19b445090f501f603f444682bf099e237425291250ca1449e86b85c1156e03ec07e80c1018619b445084cd056625cc44f828b0ca6449649387c892e703fc07e90f491f703ec07e88fb017a25ca41acab70a3e0c0431b8869020203fc2b7856d006a449452f8019003e20d2892c0fb01fa22ac05e8914a243287c89051238032094403580cf0759448628f83010c6e040441780ff10f615bc2b6899b006a006452f4a1f8a460c1431685a88cdb1444179866d0c06436a47ecab711fa287a408cab701f603f4408511f8566199288ec19b030927fe0c98184926702f446148fd81f603f447e48c5956e03ec07e89ff126602fc462483d8c4620f27c8c42b1f213dfe2c58f7ea237152c2964f578c9619242d98f56a233107c04f47278e4e1f5288bc5b508920faa88ac1bd0b3d21de0de83bf10ed42fe0f4852d07d608bc85f51138b6208140f3483f907e01aa888c16d023541b68368780a21f1f2c32a510d81fa03ec07f885108d211c444b86051139442600c80ae95ab1b3c05740e581ca0efc0de872b05d6034435b86cd15aa036c05540e5837a03927b0c1bd08e2095414b910901cb039406f8f60a2171b340555109852e12cc1df81bd08e2095439580dd0f89441e2598798a20b03ec4a380fd057e0adc450860713fd43de366846f21ed440e2598656a203147c07d8251049a245449885db0e6d43e628f830101f61f843ea86650bd618d42e085d521f1181628882f30c0a19c287fc0fb01fa0ab4159893b21fb181c450500d81f602f4080880d0512147c1808f8f0c6e403487689770aa2170432b87d10afe2ae2303c51105e6181c33850fb8a220bcc338866f0b66192a87cc65712ed43de00d80aea1eb175c2ea8080a1e7176c47850f1820203fc01750ef820203ec40181bd129125d607d80fd129602fc46d48dd81f603f446e485781f603f407f8857017e218247ec8fd017a25d2876c0bd096625da434c0fb01fa03fc43480bd10b53f7e34c8692929b02141248fdf01cd237646e894ca1d716dc0f450e984ae0902873c27503cd42261e19088a1cb03d407c80f30fe600a444750e381ea03cc81c50e188ce134428350df84c6176c31c43c386760f0c19e50dd81b6023286dc5ab100143662d9864ca1af16b432c864aa1ab1e3437550d3878a16a2746c5411d1943461ae833aa19f0fb403f50cd87ee3e4a480c50b0a1a0cf44808336a1970d6419050c986260df419550c7880e10f41f250c58a863f52344c6890ecd430e13581da90cb03ec07f88650112257a860c36702e5288e07d80ff14453d8605586c91ec11b6616b82d90db23d8a85fc51f0a22152c2a6845ea17b16c40f250bb809a2a4a85cd01703b942de1a7834514a142d60af80352167096c09950b1878e41e2857c25f04ae04ca856c34f0c460c54850855c908712d426e8842a1570d9c19c4b15805a00cc1e88b148fdf202c04287eea1530e747d24f5d806600b423a83d10a49118612a8471015a3d74034445d88c2142c22e50a7809a0aec0734387870e0e243c050a584b207040958178813716f404d81e901d303a416280ef088e429204dc5bd0596026c07790a589c60faa23dc47b08e60cea24ec54d093a126c26f84450679066628485150751065e0cc819706153ac61ed8eb10629428e16684e70c2219c22eec2a50bb9428639f879492c70cc44b1831f097a3da2813c3cf204e16a284fc1c5165a0f3c594509d879e16a41e98030a137151c2bc50998a963bc284bc2090615425623b8632a12708d409a5091885a0f6a847c1590a6a151c812811d0362423609982c904ae0682183c30704c2096c7b8cf7102390c1e0168add060d422e770830aa1130dec19d44ef99420e7470342d385a613bc077508787da01f2842c2070231420e0988527023542060ad8535023605fc812507f832614ec2ca507d8a6a3cca83dc53f129d41e60e18070a0ef0d14189507587ee3a3a839c4e10c8619b2835c2d11ead258e4b184e51ed211cc292498b89ba262a81bc38b062540be0c9853b0b3140662749058a02b167432b5001823e097c08d4fc1840e3f0248dc3dd12363e4a7e0c16902393ec61a783129f57017c01243cf879e16a27cac1591f29381670283471bf53e8625e85249f2b046c150811c9f0f11540514b238a76064417c82ed030a047c08d81a9054a056c5914f718a4e04ca7afc6170c3e11dc31c44eb89d619ba352c6a50e813d5e27586709e8f) (ReplayFast.packedGroup 6 0x42fa072c0fd0202019c3fc80cf00d21abc3eb86b711ae03ec44c82b101fe216c55b85eb01ca23f42308085010e037c46488f50cca184445040e581a603f403388d701f6226415880f1051e0c241758287050a22d4461858d01ca17f4157430981fa019c46b8ab701f619e43398a3f11f6228431d8581055f180c296428f81fe03f4033885b0492093446488c30c0e0392069c0cf01fa019c46b8ab701f6226415881010ff2204406984f3095e12ac44388f121f62284324828f08d201a435782af0fae0c22234c0ff01fa216c08087f9003600444708ffb05cb0c6458342af81fa019c46b8811051619d407d8899056203fc42d851f060203c435886b70f960bac32982550b8218d447e428f81f603f403380e1913204043fc85110a46013c1d488e881a7204407e806711ae0a2c33a80cf01f6226415880ff10b62adc28f830101e219543e487d30faa1f5c1d6824904aa093446488fd1186181c45084db0cca1e242f5846d21e618d2067c0fd00ce235c07d8899056203fc42d81010ff22adc07883050a0613ec1dc83bf076a221c47d88e90b12161440888b70caa1f541d6825104aa22ac47e856f21a5019e55b80fb019e21a405e80d3051e038416c90ff11fa11c4033881121da1e643e786c9015e2adc06780bd01f60404406886901a60a3c07082d900ce43b440887990fa643dc4aa87d10afe0abc49482ad1276003c00c8915214a15442b88ab911f5019e55b80cf10d202f4069828f01c243fc47e847101f603f415988a1055e24a4156893b02022034144851101e2148c17288fb077e11a4435858f12ba00f425885d50f461adc3c48067073e0ea44b045d5820203ec4068501877e4452234c3bf0076062c3838f070d6e1e7403585a1001e00642a890a512290b962888523060a0bcc2c085a90cde3ccc338428f820203ec55b80cf017a203433c867511f625dc2c2895d007a28ea069c10101f62adc06780bd101a06f447d80fd036a21ac2c4895d0b0e43b440882890f321f4c36f80d281c303ec55b80cf017a0a2443480f101fa038427a84f908d211b4238846f12de25ac47e89550c0a440445083ad21f1038607d8ab7019e02f443480fd01c2092412a824d127623f449886071142039440890ed0c921e643e987c90fae0a3c269896f0c1a20d480688fa851f040407d8ab7019e02f440680f10f120efc33288fb0bd620d2072c51f05f614647c785d721b21982070c10101f62adc06780bd101a0a24434851f01e203f42918693075a1cb4175857f0faa3b2c36690f712aa0384072872b21da12c42568887015e25ac2c2800f063223ec1bd85511d91039655b80cf051213cc2cf88fb01ca040407d8ab7019e02f440680fd0b0e3af443540e58caa2042070c10101f62adc06780bd101a0a2407e83b9077e221c47d858910d600ec54740cf956e040407d80f101fa0c1407f894710f620bc067828f05ca140447e867708e2038486b912511420afc0728a1d0baa154434d90d314311a6e0788ab701f6251c080882f01fe21ec28088fd0cee11c417280cf01fa038486b912511420afc0728a1d09b60a3c1da804f0d3606d44e98587102212cc80a469b8d261cac34c80d100cd038607f887b0a0223f4238867705ca033c080882f01f6251c55b80f101fa0bec28c869b143a3d840de83bf01ca288415f80e101ba0aec15b8661114211844f188c50c76003c00c801b133628542b490a48d3703ec4a38ab70a2203f4291830505e61a6c15f88a10b5219bc33886db8a861b662d98eea8d3703fc43d850111fa11c4172828f019e040441780f10a460c142ea85510b51175633b87bf0c5628843e18587075a06d44e9450185ca0a3c0678101105e03fc43d8ab70a3e0c0407891050a0228f431c85511d9228743c5856d133600d400c8a5a8a032adc88282e5051e033c080882f01fe21ec07d894701e203f486b9125114219cc2808a1d037a03941d684f908da1f5450d86570baa2882280d0d722410b9614780cf020220bc07f887b01f6251c55b80f101fa0b941248255049a231447e89f70c0e228426d85010bae176c4088a1b096611b432b869b0fa600ec01e878913a6221c1df85891439140607f887b04aa23f412488c50a3e2b2a147c0ff10f6147c2e0828f049209544628acb11f90a3e080882f051e274c0da80cf01fe21ec55b80f10db2140427c84711d7a23f436f910505d51b6617d85190b821b645108661020220bc14789d3007606d407f887b156e147c07d80fd0a461f1c50a86db09f612c42568f3d110e286c00780190632266c1bd841d0b7215a236dc101105e03fc43d828f13a61f1c50a803b036a170406780fb128e2adc28f80f11d7a3d3436d86df00321b244cd80ab0e6e037447e867705d51b66080882f051e274c01d81b501fe21ec07d8947156e12cc39a88fd08e209543d380dd0db11cd62e08101105e0a3c4e981b50e6a287433a80cf01fe21ec55b851f060203c431c91050f1615b44cd8a1504a243dc175428f8b82033c080882f01fe21ec07d8947156e147c180828f102219d42598acd05c606e40de899b143a1e2c2c488fd142e11c41dc803d1ec61f3436d80df0d9202aa566c28f1022040441780fb128e14442918735143a162450b83b9007a2b3434c8067009e0ea450c4acd820220bc14788110e6a28742c48a17019e)) (q (ReplayFast.packedGroup 6 0x147c29181b5007e01ac1c6800f00360c34467857106f50b8e16c80fd0b12161445b865511b902a60308ab7019e02fc07e82b1114a04043fb83bd119e15c405442b1956e0184033885704aa11c433b80bf01fa04043fb80f110ae133c16c82b1077223442c288dd0b1222dc00c81b901c6195406e87cf0d9202b216cc0fd094a128c46e858511a10ac600c81b900c7018c28386b900d1038e08080fd0fee03c427d83b911a216242c288b711ba0eb43ea8654819f019c55b806110ae0954238810101f603f4401888d094e033c485801901c60ac41dc83bf127e252415ec58910d60a4c01d8f4c81c703ec067890b00ce018455b885701f60404401801901fa2234253825508e2144417d851905e62b543ea87a50f322374330863b01c625240548eeb0a8619c2071c5531571033e07d810110062adc07e8523060a033c87781b510d6162449f83b90562038c2d440cf80c203ec07e888d094e04044018067156e215c12a84710cee03c406788a1099a038449e828f05620ee41df83b5127e25244a085890b0a2cb443588dd12460a4c32a82bd209d0ac655b806101f603f445084cd111a129c033885708e219dc28f8511060203c417d851905e603fc3c487d30f32237433090d90c9a16ec2dc87c5010608f422d8516851f03ec080880301e215442b8828e81c3006c1de906c819f018407d80fd111a129c080880300ce2adc42b84710cee03c406780e10aa2038c147c85f1291038e28882f30ac619c436c866e81c303ec08088030a460c1406985a91291034e0788876819f2adc24780608153148c18285a880cf018455b851f0602040407d80f101fa03fc03380bf094e030440188611296033c06987370c721e2c49e855101522524237867915721e8c87b87890492133487e88c481a7018455b8067017e03ec060894b094e03f42e090d7224a25cc45088dd099a0a5c32b87c90fae034c16d866281a717040338ab700c2030405f80fb129625cc46e8297094e195c3e8857f0f921f5c07e90d7224a228426680cf0202200c28f830101a60b6433285eb0c6e15442b780a90b422522069c5c100ce2adc03080c1017e03ec4a5897311ba0a5c25386570faa1f4c07e90d7224a228433980cf01e20eb406982b91189034e07d80ff10c20404401851f060243dc49e85730c6e182c78040cf80c22adc03380bf01f6030407f88610202200c4858019019e435c59d8a5e819f2adc0308067018203fc07d80bf1296147c18086350c72150c77586010bfe16cc28b80a1155d02a61df83bd129215b449e406780c22adc28f8301020203f4069866d019e18e403380e110ae1fdc05480e3077e0ef446c856d119d038e08080fd0fee229400c81b901c601a2054c10101fa1fdc452801904a203ec44683010a3e18e42a880db009e234c14788d915721e8c36680a8851f150c28881010a4603fc2b680350756291c095c4550675038e08080fd0fee229400c81b904a20c0428f86390aa21acc35b86c90f46168446c856d119e11bc05740e18602147c030866d0c72154406785eb156e040407d80fd01fe030c3f9885101c2221400c80e3113615b401a8a5881c703ec07f80fd156e0184061885102021fcc00c8ab90f361e8c3eb80e3221a447c45040e38d9a09440574067956e018406983010a3e19b431c855100ce1cdc071810101f603c407e88570fee223446c88cf099e19e40de83bf157211bc00d87a30d6e1ca43c4806b06aa128c25080e580161ce2071c3010a3e018433686390aa22adc08080fb01e203f407f80c30fe6214444d888f0cf206f41df8ab908de006c3d1857f0d6e1ca40358355001600043a080e10f06128c80740e180c22adc07d80fd099a132c4508605112d034e07d80fd12ea030c44e40cf80c2147c180866d0c69019e030851f060203f403388db0cda1e2a033c061156e147c18080fb01fa030c44e91270f15018655b851f0602040407e806711ae1fe406781b9037a22ac47d806111fa1e2c2b78a1f0c6d018603380cf156e03f446b81010ff206f447d8061225220440da88b50b12239425783b90b0606e445581af117a0b8c17480fb113203fc42d830101e20bcc23880d3015a020c042808701be232447a878902561d4c3e982410b8a230c0f086130a59034e03380cf2252204407e81010ff206d445a8ab711ae06f447d858911ca12bc170910f0d8d018e06d80e31ea602b2030c0fd02021fe4031806114c5033e07d80fd00ce038407e806711ae03fc42d81010ff2033c00c801111561a4437780d3050e0a1445a810b1186044454940d381fe03f4033885b01a604043fc80cf003222ac00d88e101ca23f412a867711ae03ec44c800f0562147c18080f10a460c1417586d10dca1f5c14783090c7615a41bc817902f615342f1430981fa019c46b80fb11320ac407f885b156e0c0407882f31142436432684db0b76039c4a68083047a2322147c0fd00ce235c07d889905622adc89288a109b6198a072c0ff01fa147c87a8736819f034c06780fd00ce235c07d8899056204043fc851f060203c403486b701ca0c2447e8635051e3e3c86b88c3147e0a14175430981fa040403387f9019e01a435b80d311ae03ec44c82b101fe216c28f8511060203c4179867704aa11841758083010a021c1438285119223d445a88c3047a090422d858d03c2) (ReplayFast.packedGroup 6 0x1bc438b866e8d5f07cc33745578dd23a243c3810d062a155c2e7469b8dde1c54337c66f02191a4e29485270c36185c23c84e708b119be09b904b03b119b611881e48ca708bc0f24649827a18aa31dc0010ede39ea315c21b024e40b47df461383e640c2308c43d080e0f9a307c07d014e009a303c281043918160cd81248c030a040f345ff896a14922fec73f0605175e374870f1d2d175619f833a8a0f141c0ec45c586ce0cea2c7c44907cd161e35d80908b0b07cc4124583821a171c2ae4581827a07cc086456f9f5a0c522a9c66904fe191a1bfc37f094d145e0f9813d068a23fa283c2110c35140e20f82110c42186a267c385060513361a3813b11fd132e24c803c866b3b5405d8479066912c603c8edb00fd129e3b583dc894b001c85644a381520612247c67910bd122e07c887686c715141b144698a76042201fc1b5007d11861d890e0860f056418343b58a82258a1d5c5af1ffd01260018048861314f47bb41778b7a0faa0bac17705fe05d2175c4dd15550ba629a8eb485cb16f476e42e38a8a4072170c2c90ea50b6e2a290aa85b3153419d42d79d66423a15ec26914a90ac61639072851f16f40f442558a820c7a10ec5bd03cd06be814842b141104260c9811e81e3001c1a7831481c70f1c03840e18a9a14b2069c3450cf902a60588f4314c20272033c437065901962a582370269018e2db823303c9018614f863f0cc100f655b8061091e03ec07e8ab700ca22840338061007a030407f80c310a211c408087f30cee144407882f301520b5c156888b01a6018c44f86550fa61e241da88931eae19ba031c0670cee2adc030803d0182030c07d80ff01fa214423880a905ae019445082ad1116034c071870905b604043f980f100c61e0c2bf8109112200fc070886a807f00fc0c5410980c603ec07e810881a703ec07e84a50946227c448851105e619bc338860f1efd02a607d80fd156e019c030803d018203fc061885108e204043f9867701521e94069886b050e06d407184fb094a128c44f8891021316142cf889a81c71f5407d80f101fa141c32a8063113d034e07e810101f61fcc07880d30a0e0ee41df88910b12226a069c0fb01fa038a054c067156e018401e80c101f603fc07e80c310a2095408087f30cee03c4069886b0152038e25284a3113e163c44840a9956e03f407d8061007a030c07880670cee030408087f301fe214412a80d310d611c4054889f01c3161c43b889a81a70a1c0da83ac8153019c55b8061007a030407d80ff01fa030c428825508e204043f9867701e20a2c32a83ad0fa606f40da8789113621ac1dc8589112101960338ab700c200f406080fb01fe03f4061885104aa11c408087f30cee03c426682b300ca227c252828b0caa1f4c3ea8789075a0ee41df81b51122226c2c4886a80cb00f41598061099a019c55b80c101f603fc07e80c310a2095408087f30cee03c403284a3112216142c7889b10d606f41438f0280cb2adc030803d0182030c03182b3099a019c07d80ff01fa2144238867701e23bd2031c0fd020203ec3f983b9077e22442c2889a807b019c33b8061156e040407d80f101fa215c23882550152435c03180bf094e200c89288a1099a038403080fb156e02a486b8063017e04044018065007a2a32032c061156e018c05f80fb01fa02a486b9125114213340808803094e1704033885704aa11c433b893f00ca0af407d8101100603c44a483bf20d9033e3b986c680cb03ec49f893d0202200c23886770a3e148c00780190022242c3488ffb051e033c1bd87bb06321dcc201894280c702a486b8ab700c2215c08080fd0fee018c00d8011119e019425184a111a23fec17288d480cb018455b80fb01fa223408087f710ae018c00886910036006405490d7224a228415f84cf0b82019c12a84710cee03c403280cf0f821f0c3c483ad07720efc46888d90b12161445b40cf8f2a0954238867701e218ac43b855a80cb03f408087f7156e018442b80630036233c00c88a501f6223405490d7224a228415f84cf00ce11c433b80f1037a06d40d7806511b222cc45c87310f1215c42c387210fa623742e2821c80c703ec07e8ab70152435c89288a100c2223426781010fee1704033885704aa11c433b80f1019e034c46c806305c206d445985890b0e234489588dc80c703f4078885702021fdc07d888d099e034c46c82bf01c6018a069c1bd077e018a067cab70152435c030848b1f062c92054c10101fa018455b80cf017e1fdc42b82fb0a32034c25284a30942122c46e88d50cc202a400c82b1114902a655b8061019e02fc07e81010fee02a446c83bf037a019c42b825508e20b6406d80ad02121b2a158c0fd11a204043fb801b00220ac44678ffb0ad20c642dc8afe85b3040407e87f7077e06f479d42b1820203f43fb851f0a46003c00d8ee7119d034e08080fd00c22adc06780bf0fee02a446c84cf00ce215c238867701a5087607e8061156e02fc08087f700ce215c12a8301060a003c0088179214a1a4409088c50e2a02140ed821c815303f40308ab7019e02fc267806710ae11c433b80f105b20ac445280a90a0e1e0c3c486b90d9e1d843e982eb11660ba417188d085d70b6408080fd0fee215c12a847106020c142c388dd0b8a230408880af001e006c0bd8571119d0ba608080fd0fee)))) (q (q (q (ReplayFast.packedGroup 6 0x215c6ed8215127a24fc41a868b04d607ac1f686a91f52066c0c2818700fe312c0668a2082b723940f78681000e002c28385430aa214bc0ad8c128d03141c42b86812102370a283c5430a0e1a062988a608a0f003474c8c6b071618ec3e18ffa83df23942838681000e07bc75f853112c22b446cc8ea3171125862d585310922150c73d83dd083e0fb42e28961041a2dfa568c2150ece1dbc35d8e750e2e2b140ee81d904de09b40f5812704962b420f7c8e50d02002c28388cf0ece1dbc35d8e750e2e30942978215158a07740ec826f04da07ac0f78ad1800e15440938129026e06b408e815315a21bfa75fc00b18d51a06283854310ae1a0429885ab106a0fb44b081eb127e08346cc4681810620d41f68df31b8624fc29a863b03d625bc03e807f083e047413285c50c5b3b5428980d68a0f150c0068eb11d7e14c42d5862d106a0fb44b081eb127e1a045c48f8b0a0e18ea340c5c506ce107c2bd86811cf53afe0068df30c76107c2e28bc51d6b04ec56948e59d7e3ad44728007175523962a8885711ca394c2d5883507da25841068db09d6b3ad40058c4e9d93002c6254eb59d6a215c7294ebf9d623dd47294507883e1c542834eb58a6216ac41a83ed12c207ac49f8dde9d63003442b4e99801a0fdc0f986b111e9140e1fb81f30b9e0f6c28181d8899f00340ec8e990e2a061c39f84cf0b313a8e1068ea182da3c525d5cdb105ae2eaa6dcc6590b3136b62158b3a835f0d140d74c5d87ee3e3259dc00d1d612c9e2d68a0c8b0f02bc2c34381885a3e941c08f268f1707ac3c540c38d7e030c0494b079e9617e257fcebf015d2b561a28acd827a1bea0adc1bf14be056a3c4c42b0f123a6a565c4730c352b1607980f70119056e0ad81bf17752abe21583da86231d2c754880306224242555c00b00012a362d5862d0bbd29862d5911a94b30cfc7fd4a55906a35ba523c42f0c5528fe273866a8d031a043b2475b8eb60f6a51ec52b0cb2435c3238b2714770bc473c4a218716012a50fc1eb026e3a8250ec2590475286e1ca8382943310bc1fb87891fe1285e019802f039a05ca50ac42f04321a3479386bf0e26024c061903a92eb08642178f4888532b4c49e87391ff63c9c09f814104de09b41a5842912e9255632c895521ad283632c85e6941325bc84549f787ee39ba4f7c0db13dd27d6217897707bd278e21783db12ef08544bb49d383262cf24cdc0db0195242638b88f491d31b4c38989088efb0fdc47444398efa10e2265c2f30a320bec14184ca92e73a740854947842e397a47ec219128d1f7606d89730d19037e06d88fd0d1903762178fed1fc2086c2fd80dd01b6037c0938663035a1f7438681a28fc31b3c3f049778ece1dbc73a8717024e1e7c818497587e60fbc39549738d7e024a4b7c1911f0125ae2178789207506fe75981be92c716ac4b0469d8cca039c34e87e092c318b42f241bf9f2a41bc0ac81b1026604740df82c9215e0c2a0add02502b60474846811a92bb42bc0d049558c8a253616386709297179c2ef894984c62b124a3ccdf042a35124a1c1eb0bcd250610a8fa891cb239429f85351c8d1c26294852708aa186a112c2250e1124ee2f1893a927f08547c2493d842a42e2499c007126524ee29b8dba92670d3c7fd49318a5e311a340c1370d0124be29b852f198124a629b852f1c8d02060538080924707ac06683d70102029c047491583e6155a485c6f9024d2426065808b03b923f636a80ca91f710bc10c8ee91f7d10fe75487b686cb10fc1b2833a91eb1dbc3a088e891e31cfc75488e9a0360c52472cda90a6236b246dc53911b5238612e863891bb04f480948db8a6e358246cc38107bd222e29c888a91af10b473d48d5873a1ab2393c53b0a6e14bc6dc42738e4e09ca469c5370a5e3962468cfa31005233e1fb867e919314ec29c8c04914b036c45248c58a6e14bc62e48c38a5e14dc6bf48c187ee424245ec42d07ee282440140e3839a038a45cc02d15ba00ca45bc53917b91e9629b8cdc8e0714bc60e415182a21c0c3d248b587ee3c7a459c5851d46221a455c43704322be2452c437012505a60b490971f39228610a889d8276226674e810c911f18842ae488d87da2422445c5370a5e38ca443c13d110d05a60b49084911304dc8234887842a049a442c211014e024243dc1eb021921de2168a0d1005160e0a6858290d714e46d248698a5e2ed2430c2370265217e216863a90230e14408485b868e0caa42bc3f71069214637a8382906b1244253482f8922283a412c1c30615204619f831c8d1310b43449090901b1a1407843d9892200043b783d8900710b419647f98a12144c22c47f786163c4c28f84588f8f137c82e47c581623d0c80c809c8f870cfc20f82d88f83112c19d47bf925a173a3ddc20f054601ea3d3c2630c711e6e13084791da91e661a7814d11fd032606680c88aaf00342ab478b826e04323c4c9f507b51dce10c8ff11e963efa227c44f07511d4e1b0802e8e6f14a4293875281831cdc3b98889018224c23b9c0c312651cde46089f7017e24ba320c6410e6d1d4e21d847b07cd1cde14f86608e6b02c40598099026604d40e0817a8e5305342524721844a3d1c099470982be04ca383c4e301d51bb607f80fd00f11b1e1e083388d6f1d0418b45ed821a17b437646b3874a137c27281768d63) (ReplayFast.packedGroup 6 0x20c685b8a57068e2c3a40fc9251062207c02988049063040407d88309deb105420b8524925b24b47c94ee98b6e0792133c2671dcf071c0bc4edd8f0e40ca76dc15703fa3dc2765c4e508b52cae1a4855d16560cb2764c3451e713b0e85880349d7f13840bb4eb58a9608c475147938f1e1e4a751c133038204d272ac6711cf2139c0bb447f88f211fc1f34ddf86c200c26eec4770f4d19b62db866c9bb714d4888492b88e612fc29240eb8596028c0754505854a198227bc3c10726130c2c942e7864e0d4a16ec50505ce0b7427b892b0b41375e29d811a9b87149c2c84dc187960e4a412c2c9104936be1e683929b530b041204d918a82046a661c51500e1323e24880c699170634601c165023528761658a1c83930a9c18581c7039200b20dfc54d037d2c6612d8b18978f00341a290569787196486b864709c212d424b4bab8f6239d473e842b042e3eec8144223844607fc0f24b7f81622c525acc07900fa130406b4b278a8a14b258cc4791eb105be036816f06e600d257fcd65092238ba568c28120b52b1610081e2951b16c40f34a1b8b7a0fa24c5c53b0b2502866a080db19d5018e551844d0466018c03b80a08e43087c390898b14352966289849a94ab0a3c874821c944316ec873498b8442098404e428582aa262a125c2850495287e2de81e4943714ac0f24a19854e0612368c4c701ad092e12586d093ef08bc09749f58162027a4c5c18d034a420a319c5af07d11206240863292ef16b42f385df0902098c31b49618692415a0a3c147021925064a083209287095c12e85e092830c8c4c583e8927b0c8418f84731f4123a61a290c891cb3b0c18948d7859208e243bc20d1e811c7620f833f16751c6e1a3813b0df5123e07c848e891719e4245430785fe0c1a38cc00d1e5917162988a8c86cb15241b245078b6a19b2188c3b30f2107be2a285c48257152409541538122141c0ec408181020c440a981ee86230d14248887683df217c040c1ef0102001c005871906222d3c0b4c54d1d6641bc0d381a502fe05a238cc08100160c4460f870d842a1c2e0c987018a761bf608f8a1f0235054e005815318b51b360cd89fe86230204137c00d04db002c60641ef8102002c62441a38016301a040c1ef010209b40d18141142a27dc41a426d8346285473941a3834602020fdc38b0705068e2a690db106a18ec1fb841f18c60b641c58a58828316b409fc53701c102063668081142a37b2040c31104da09bc2488153042a285449f88350d161a1c0f583ed07ee1b4c35d813f01b6031c04680cd010104fe3438e75127e330c4438ad31282050409f81fb03461c3438e46cd8a921b3441a83f721b637aa366c31104da09bc0a98215127e20d434383f707de1aec73a86fd110e2b4c4a09005028204fc0fd87190e3e1c2c36681a3015e437237ec5490d53436c73341ef83de285472646458b5a20020f7c0010ede07bc467854b21b6392a2c3c6590c8907be65886871cea1aec000876f01b6054c1888835119e09b41f781ef0b0e1aa410a893f011a4014569825115fd1aa66c889d31bb5161e6d4842993a6391a0f7c4290b66054c41a83ed00021dbc46786871cea07bc2c38dd7125219644a1893e8b0f221c6ec442982a612448718e491bbe2c64214838b189d15ee58a81848623124431d868b11d21a3216bd00504a73eb407841dd869e05347d540c58d1a1c4c35f83ed01b603120adc3670af5054e1298007001a002c0a988e504a60034005815302b60b5c37f8211085a2f2406d80930d761d9c46b415382b6094c2a88153000e00340058c03168a14d40b681930235054e003800d085a085418886f90e2a04a409381dd03b206b4136824b02a61c0437e86cd0e3607ec46088bd0ece0d0c2c340c3842a10b43468f27018624f2283c1eb014e01f2129c85f02b7020c1ea815b04a6141c005800d000e1aa442b88e5a1022d0a354c507000e0034129815b11ca1aa45d589238a62151c77746a9885e086435480db01261aec3b38e7a91cb36bc16b8ba88a0f285428348578a5e151c16d85c506ce058c272857b08ee116a062c0df018a248c0ed450782b6094c2a385070a623bbc739450782b6094c283854700021d7c47a83f7092218ec634841f07161f0e50d80ec8dff151c0b181328a0f285428346a9996628645ac82d7191d141e129854702b6141c72885311dde3952283c15b07ee2952129c15b04a6141c005800d0dfe1514003800d001614c477787c3184a003400585310a8a3bbc21786a918251f0e608820d0f851bfe2988c4d085e37646d586a992ee39ea283c25302b6141c50a85310a8a3bbc6fa85310a8a3bbc35489d31b891aa675a8545178e171420f863a8a0f2854129853102b6377452a83ed127e07ac5938e5484a7056c28386a90016003400383f70aa2215c217821912d60f6c137826d0ece1dbc35d8e750f621c5c0498091158a076406d824d03d6094c6458535023a05b45a242538bf617e47f081270ce606b437f825290af3044467876f0e2e1f0c0f581d9042a308a3e1c535023a05b45a946a990ae141a340c50b092d141e0ad86810d521f0c0058c0f18d23084248850713e91f0e3548a151be2370429a893f03d60422354c00d142a00342a28df10c763ad420f85c517851a060ad8e511d922852283c5510e4d056e36d815a83df)) (q (ReplayFast.packedGroup 6 0x2014021842d15b6204c57840438e0215044028ad910262baa01cc10101f603f402187f300722242021c10101f6010c01b88068fef11c43fb8eaf112e1c042a080170a3e144440183331eb23d2c22d48038e02005c28f85111eb211623fbc4710fce1c042a08103002e147c288830105f60c1417988531eb21fdc22d83331e951f9e0818805002e0c0408080fb05e603fc4058867002229044298eb314e208e45368215127111c63808805002e147c2888301020203ec17d830505e603fc5348009000a29fc5208f591ed643c453c845912a60cfc21688030e861d243c286bf1526202c049886704921f9c2ad855d077e06f42388f3c952729a40048a63900a297e52f8a6294d31c0440280170a3e1444180810105f60c1417980ff14d2000c5248f591ed62b0c22c8953085a225c4028a9301b62ac244bc10101f603f44058037112d2a0e1a28ffa94cb0e1439c4a238b7a104c10285e69027085437e47019606204c006800b000e288c5338a4114e2064c3804a5f81b62992380c8051d6629b410a8700949f10b47d2481395060e2c4098738948b14dc6dc487b8de221ea511c00d10a521c65538b25100a124406f486d885e3c9a42ec34720ad214e7578a66903f036c81c4819840a181a409c3ed1d09201600b8aa88feb002473f47f180161fae1c587388fcf04dc01647e58b66186a00ac10101f603fc40280150fc9126600b851f0a223bc424c47e38326375a3a8c10101fe0dc401746fb83e617b22e1c545002e147c28885331fb63ccc24cc39908b502f62a490da809b16ec14081e8803f0a0414740178b8602f4140803d003e121c00b804d067e144407d851901fe027c24b88431482291420f8a231efa2944527838b0eb102f600b8a5f003f013419f90f0802f170c3a88017003e2acc05e8adb1d0a02fe1f68834817b01342e1875114463d6456c834715ad005e007804d0b861d441808101060a03fc00a8013002e20643f3401f956e1264511801f01f603fc54c401f809a170c288810101f603f428c80ff003a007c3f187e5017e02f43f88eab0fd5126602685c30a22040407d80fd0a3203fc40987f5003a007c3f187e5017e02f43f887eb0502126437d8eaf15811bee02685c3068e1bea3fac00f0b861d4418083050fea206675781708feb204c2e18511020203ec07e85190fea01342e180fb01fe006c42e8eaf21762b82409c04d02760c142e187510602003c08181710a22040407d80fd0a32214c00d87f58fea1ffc05e80bf1026207c40c48538b86144407d80fd0a3203fc429885d017a02fc4368871103f0a0424d404d8b861d4440f8eaf009a2afc5638a7515b2254c560805f02762b92563c5c3103e3abc3a880fb01fe02741088ac714da299c09d800520e12b960128acf8d3e1a0a563cabf103e017c00180fb01fe170c04e8211013e107c5118eaf0ea22b3c5638adb1e4e121c4198ae8958f04ec5634acf81fe03ec2e1809f083e288c5618f27090e00f41408ace958f3ae40934abf8b863abc40f875101f603fc5318a951526000c09d8a99813a242e3488211121520ce140803c903f013440f85c30ea2040407d80ff10662b64528809d042200b409b9070906703fc07d85c3013a288c2888519092e2b1c01e481f903e254c4198a41001229224a9ca7500122b02419c5c30ea20c04080830501fe43c4860802c903f3abc2e146fb9d5e3d6455f404d81f603fc78f804c8d67107c766404d809a170c3a88ae4809b03ec07f911900990dde1f68b34809b2c840078f41064a170c28f8523065a1bec3a6813b0d2a04a4359881f009a0ddc7ac8f00809b040407d8833009a254a40fc5c315322a7a359cb2115fa0c942e1851f0a22115c54c851f064a144457e8457065a1d3434a812903362c8400785c30a463d641bb86b3103d2c8657e83251e8e03ec07f91191d9a2c84520800b1eb2293a590c5c30ea22c84536800b1eb22b5a7a0cafd064a147c28880fb01fe0f547a04afd95fa170a574c5c30ea22ba257bc41f1e4d2b8634781248b87170c57b4ac783be1bb255ecac7157a2b827bac7490f6a3efa7b8c987135e014c48c4ac78276050c5634a999d5e3d64549871b15313c067578ac296370fb41814b11801a04322e1c5c31636288c58845c38b862c6c07d80fd01fe3c027b0c1832021170e58d81d5060203ec17d82f301fe00f41418ffd089a170c7b88b1b0b72075418082fb0a8e14b47fa85351063083c37645c396363d84511851f0202148c07f8375005e2c6c5118f6110620bcc17d81d5007a0a0c7fe841f04d60cb43a487130b853dc611d809c8b8703ec07f85c301393d8658d8f5981fa03fc208807a8eb30e744cc875907053cee2a38fd496373cec58d4f53800a04ec7414f4d9d2e001480b4f4b9de2132a7a3c51f0a2203ec07f8f4188ae027a79dc0fd01fe01ec37683ed03d603ec07f809d013e084420f8f489df70d6c77d4f2d80061a4278fc2110139132e28884ca9643040407f802d005e2c0609b833f0df52bf607d80ff1e3d28062d985e290ff10b421b8b20874b144429183a501f624dc43f8a01010a257a418cb0110622bf278fc23301393c4e3118808960320c45808349149d24de1ce8b1090cb03ec432893686570e741954f01813e0f8403d4b0f868e3fea55ec14d02862af240fc10101f6207a492c5491d81) (ReplayFast.packedGroup 6 0x3a745884827869e209a415c34f029a2c4486a855c904f085c78947bf8f7e0c5a412c41f20820c52410c39d20d1204e17c82ff041d201e1a3813b11c9201605182bd0c35200e1a7814d11c91fde09e8b108fe7401440486f90b8e2082365c57f0d951fbe22580868fd30694061479ba0c601ea3b1c79b00f51ad60288024810f14a404383ea8d3b0cf41e180fc8bff000c34640638136018a2d1c22f1dbd0a7e14f86d08aab0a641608f6c89b73af401d883e81ef03dc25686b482a3168c00e855502a111be26d80530d390c461888053057617fa1d0c3b306221d8c1d040e784fa193416681e8815b0adc26c80e68037006c124846f01591f9e26f83a88f8f0b0414d43bd853e030a1d1c3bd07450efe55c8f7b077d022604486ea8eff09fc061450f8b5e143a3a8c2972205167607a84b30b3a441a1e7c1cf0ae20f3a39bc56d16391c064eb8fb913991bb626c8f548d2f14dc2cc451f84d2121476a43bf877e147a32bc2b90cc90e8e237824d074518fe34b86568c730a6416180c2876b153409881331e2e364416483b48123086c21b80908c6b001c0058b428c3b37ac0f98dca8bff3d4407345d99bca05346ca45c396fa2e4c0f98bbc871b1d841c6458997162e341a28b908a4b38141a4834f1bed148e274845681d703ac077451f837a01a2008c4110021146626f890086d3153407683c309be0312153c0b100f20a9c5ac40ff89be12d420280c501fe3f920b8c5451e4a112c0b884ca82bb05740af80c2863f0f041b4831e8a23139418f83c106c5132e1f387c707d512661b3803088e30bdc12f8b5888b70e74373401180220f9a1f1c1e903ca3bf414c80c287b3050c2524011802225021dac01112b90e96008882486c7004449e430b80223bd2182c0111255072600881c88603004450441978022065a17dc0111eb90bce00883b485d30044582429b80220a6a0d0c011034105c60088362822300444f541018022264a07fc0110c3903f60088f2281f700443bf40c580221492061c0110615021e0088527067a137c1e183e70e6e17fa042c5d908fa0af431c82270145010e108841f1f7d00f611990ea8073364478b853504aa0c842c485790afa150c23e85db04c618d201bc39d0705005e19f8320802b14f453040138a963b02008c011157600e428885190022126c009851f002e117c17982fb007a0a0c0bb803680231c047ac801507da00e40098011100a010c58b8b0b156a10bc1ec40438026201443f80110d0e1a3473e8e9307b6266454f4015900a004c28f80170a2200e422f8015008600f413580110502021443f8687010e022673e8998810b201401c801300222c5c5758b0b156a2a6c062896a808716e41f1403980721c0417d82f3002a00f414185c305f600e41798015007a0a0c07f870102023dac00b8013060208f418280430a8202140bc854d1dbe038424c833d02fa2cb431f898a810f004c0088805152e2a945488a15153d021638085411d49010e1798039002e004c180823d01fe1c040808f6b0a3e1444182817b010a1534021408581fe1c040808f6b06020c140bd803905e6005c009823d0a3e14440998043810e010c7ac845a8087010c0424015802a1c0201cceaf01fe1c040808f6b0026005c28f851106020c1401c845b01f605c406180890087010c40240fb8a22005c28f80130072116c29183a901d9030e28880170a3e116c07f870102023dac180830505e609040b8808501133f6c043cabd14ae292409e8a4a810b201407d80ff104d010e021808b01123b8a021c80501f603fc43780851225004e3808f591666004c2888519092e20ca01bc26b002221c2009c3010e02004c2a082fb0a7a20c2009c01706020bcc01b82390022201428f85110072132c778854908b2004c54a8a9115362a7c0618a9680733d6438040378e02152c7ac8f4a802724dc28885230752201407f8865074a022c00940158a2214647ac84968027021c43c401180221c0400980150012000c3a88a48802b004c3808a67000a1d4452040138e0214cc18082fb060a0bcc7ac8eaf002629c453c8037061200543808f6907da14cc402851f06022a2c31a89e305d229b201bc7011eb2004c402835b14be1f9a009c0131d5e1c047ac80370006294c5268805002e147c288830105e608f422d8a5d085e086401c40378e023abc7ac8533002b150c7a540138e02040407f837102da00d2008c4710022004c3808805002e147c2888301020203ec07e82f301fe3d647578037047a116c00a40379d5e1c047ac8541100a005c28f85110602040407d80fd05e603fc7a5854b0a9208e422c8015802a00e40438855006e1fa201cc10101fa231c01b882a802b201408080fb01fa03fc0458859006e1fba009ca63002311c401c80110e023da41f68541100a004c00a8a571eb23abc20d8a53149a296c47d8a5d008604445284043900a005c28f8511064a10b422c8896802b1c047ac80ff0e0204047b580170a3e144422c889701fe1c040808f6b006a3acc75780430dd9004e380810101fe29047ac8f6b0fcd004607d80ff002a004400988628fcf0bcc18082fb060a29e440280170a3e144422c8a75085a1f9a01cc70108e21504081880506020bec18282f30fee00e44298f5914f210b42178a75151604462a48f4a80731c0401c83191d09010e08887010a82))) (q (q (ReplayFast.packedGroup 6 0x22c188415185a20682091c2470246054206fc3ad08c101a60b884b71dc900ee25b84dd018900a629b86590b2616b42ef80290abe3baa014ca0d040a29141058171096e09a44a985370cb2164c1e580c509c619142d685df141a098c31b85a9038a07440d584c90c12182c2a485eb090e191c14c826b01be07ac2e0825d014a2ab41c980a70a3e0c34184800f067e00ec01482af057e0ae425684030ee21dec3eb86e108023af44e889df1242276403489ce857f12ac2018f2b0ca10ae64768905113e22fc4668069857211ba014c0c5099213e427f8465005219443e487d10fa61f5c34c86df057e01a447c8657118d0afe40582bf109501a675e870100d100ee40784ef185e239c41d803b13a90abe1578a3d095a12ac44f808b11990abe20187710ef61de43eb86e10fa6194415783ff08023af4482865711991006427865710590ffe4e8808b12410abe4ee88491d7a23da134ca45041605c406f83d5055d082e52285370cb2164c1e585ad0bbe283413484b704150ac6003880284d3291429b86590b260f2c13185ad21ae0a6416380c30b4e09a455840df8a6e16b406f852c84d3142c54c420b89c20314318862f147616a206fc5370cb2164c2d685df0abe037c32586470c060ac206fc5ad0a6e19642ef85930abe082c20f8a4507962834135820d07ce097424282690c06182c0b88487096e031427180a51a1e36cc6ba8cb918a6002406f42af896e1a0212eca0d0b5a14dc32c85df0b26157c5228263055e09740b842af896e1e6a12ec6030c6e142c4aa420b8a6e19642c985ad0bbe2834131820b04ba118c1ff817121ae0b1c06185a7055e18da1ffc25d09f213d42318a0d148a14dc32c8593079616b42ef82630b8212dc06284e109c613741ff8a3112d228cc328852d0f92157c3eb86370bd60afa1ffc3cb08c612dc06284dd09fe13e42e0846b08da00a432887cf0eea100418683928053098c51489dd11021cdc53380730052003c47b84db10910976506820d0416291429b86590b260f2c2d685df04c6170423b84c90a162aa41868309067e1cdc2b685eb0cce29840b88a9509c6137455688df14ce16a412e81ab03a200b487284fb09fa0ffc3b887790fae1f4c3288971057e28da27eca05146228cc4d989db05720a54123898889f713f427d8a3d146216744774477948a14dc32c8593079616b42ef8ab3096e031423b8ab587ce125a51ec4ad095623da158c2b114792ace29b86590b5a177c0b88ab1a1ae0b1c15786709553142452285370cb237042c94a8395262e6c09e8b8094b3002c541463386e23fbc750816d1ecd141e28382310a9618ca2b9c4dd14b2117a275c12b08aa151411b806510c202942b982cf09d51d8e3b183e6954f1cfc754877c82cb059408c4aa580162f6254fc7e3079e41fa3f2c54d026113ae54284550a921f9427586188c0316ec3004a9b8cb23dba126c0b1005d012e3538e8900960c5c06690ce819f09341fe80cf01552a66333863705fe16a254bc2bb08dd2a560e781728da30aa43684019835a00648244a9396f2368c0a18d8e931319cc78144d389a2134c4d84269890a09a431b498193020ae415a8988924f365c5c3814d1bcd0ace15985d917090ace09d813d1769092e33982b3124e092a15fc2bf0cc92a462de822f0c66079222cc50d0a361162546d0771e6e3ed2545ce8b070528362d685371419161e09e889882e316b42c340ff950a11542a485b515461fbc73b80ff02e129fe50f86338c720a3a2f2c40f0c65099e1068b3d10ee099c2f24a79868a3b3231ccea3026a42bc31c4a758a660042538c201144110261f583e9088a10240624a6d8a82080c14d81e489b706d426d4a698b5e14f40084a678b663ccc296854906f1298e2948825868a20947da4a5f86763b2c19c417188f605c4844492b8a6624aa52ec5bd0021296e2dc801094af0d1c00390c894a702c404e4a518642293629483e6949703d40798c8e911f223c30d475b885e1d6c7f64a49a1a2144419c4a41879a4192504c4c1083927ae10290bc93c710ac7de832f0dce171c7e249d7800e002c5a7494593ae080c4f181e703ca12c414289448c6b003431a4693857a1a4a4f1c2030ca5059e26e849a8237059c08d49d7843e3b6a49ec163127927361088f84844716dc111866d0a9608c475a81e90c7204d24c9c54908920fac4aec3e7067a0f0c26f84b508f603124a9c4df0782031218fc53303de3fbc4bc82db08e612f4272831f0189054e35f871302a50a6e160811f023a096414d494188fa2b2a49ec54702620dc479f8031079a41e249cc345065524ae7ed8fe706b6144212ec25d0c1624aa49bc5b10a7a179c546829f00fd24ae2b28b1c841f095c11d82ed041d077e0ef81e120212406115827b03c523964b7811d023e071c06146b58d6a049244bc54d02651e4e31185cd0f261572448c26502f121fe18c879a90f313b404f42f396520b641e082f290e31cbc2628871023d02d628980b50f3521c615180d690df0cec4fa809f016a0dea433c23700ca416405248658ad64222431d093046a0b3c04e43d387a60f342cb485981620fac4fa84e301d5214e058885290ab1bbc58848338e6a01f403d90af1065214e019802d07a20dd241fc0b107d20f9c03e807b088e0a8c25d820f04be0bea3ddc7bb00f920ce151820e9063) (ReplayFast.packedGroup 6 0xc02271c54d09c30ce4288833a89b7106c03e44d994422b9c10f80c289af29c406181ff04422b9a26ac0db0eb5134e1ac843b067513265678026896700140048b46895b099485944ab8c4610bc10c8b071fe111de10b8476891f1c4c861406b9fbe01aa242c53b1b490efe29b8e348487090c1df447d842e04f423bce9f1f9d11be10b83d0837708540dd446d8a8201dc10380bb81760c82232c76300fd118e8238217026e17dc310857c88b707cc1df4457829a043221cc5e10bce11f483344018c4615dc7df43ff88aa2a144fa80b109da03aa1fec66d046218e40f443d1800a2272139c2730ca90da625a847b06d10f2e0f3829b1dd10efe0a6800502190ece2a0887087430fdc22d431197860062034c31100d10ace08182b2819f11b40674327800e2c3a188c08311f907160e28ef286030d7452440e78b76039a173c41b126d0b7612f83fe858b09d450c42bf8a62258a15dc2590f8d0ae625c8640855f151c78c4249800a160a105c0071019074614283008397427c3f241c58a823d3c2ee8598837b2a7c12a41bb8432374a0dcc3d100dd06ae16782c9013903e607c802e834334646c28e35010239720a8c217043233aa091ccbf192232546638c750c92332207ecec70b3d03e6062847900e201bc0e682fa81ef0fdc76440ad97d208546194097828636da014c4d10051022e23382e680d3333c10b8cde809f04047fe402988ce0c9c1d884390e61006e1e38030803316b432c8a0d0a6e177c1318029054200640e580c304fe14dc32c85ad0c8e19a400d855f0a59006e2d4851b0c6d006650680290b5a14dc32c85df04c617042c881bd0aa2171431881d100d2022c00d852d164e151c2b284030032192c32380f90f66054473c80c5203e0aac1d781ab1f36117c1ea80830e5e025c07b84ad024603f40d083fd0ee21ddc371857f049225ec50980ad009e21320d0c4f508d62564515831113d1048e25680f502460a5c88382470c7e1f2427a846b0dc620a449a90a713c1048e33a8297220e1f443ea857f075a09240d681b9104503de07b91070f921f44371857f0492071204bc20b055e238c3fe8903117e048c466405189ce253200cc5ad037a19642e281ab003205c42738954803306ac2d685370cb2177c506826300520a842c881bd0c6217140e880690342407c296854708061594593808b003615442e0803b09ba190c39783af08ae117c1ea808305720afc07e80f7095a014404b81bb07fa1dec3bb86b90afe092442689f30032220a0ddc46d08d621f207bca27146a282c423812313e1014607a85c1095a0aec0dd80f70f461de41fe846b13d2014441c42bb92f628ac42689f314720aec027846b0ce61bb215fc0830966441c3e487cf0fa21b8c3ba857f057e09240e283fd09ea11ac41b89e7214e255a0e2ca2d12da281c0e28844857f0b140c780c28573020c07485c104160abc07e87fd1206014445f42af8ca20abc27988f311ce22ec188889484171f243e886e30afe082c124c1bb0b41082e47588cb11361fec0e2c04f015906ae0d5850d0cb214dc2c885ad037a17140e88ab512a906ae32c85370b2206f42e281d10b5a177c29685650795014602883bf192a083409d8c9081fb289450189ed1082048c51740f98c96138432340f787661682045c5370ace3bba034c3c112a603f40b8401b8b5a14dc32c85df037a18c42e285510b22283401482a104c61704034852d164e151c2b2840303a203e4323817103421cbc01d84dd075e0f3422f80830116025c16280c30356006c0e289b9139626944cb88af10ea19cc2358249135e135c07b41c5855e1d44454401b8f9e1f44364857f0b422684439881b0036265207cc5510f66054427380c508be0ebc1e680830e5e022e04584f301f21e743e58651135e136448c40f981f2136440b8ab9135903e648b8791120d022e04588a7133a205c4d689a9135e12cc235848e811703e404589c5130e0c4448c40f99222261418889b4811703e4157820b0f9211ac371890d1306429c40a4069837a16b429b86590bbe01a42b2852c80d316b432c8a0d0a6e177c13181bd0b8a426c20185510b2200a42e0806908ca0ebc1e6808b02a203e40e289ab1226267c4d989bf09b211ba0e2c1c509a2135448741c5838a0afc4d789c5134a261c7b88327074107164c88911130a26a40e289b481f303cc07c87fe811711941d781bd0a6e01a42d68659141a177c13185c52136100c2a885910052170432381a10e5e260416e84d30116118c33a84010be6228c4c782b91321100620089ba85bb26ac4e0899f136626fc4de82dd09ae11be235820a88cb06f429b83090cb216442e281d10725118e4e585f3132d07462d681d080d306f432c85370b2216b43d983e700d1100e0ef9011058208ea0d0c2c303410ffe0e38f0e837b14dc32c81bd12ee28342d685df04c618dc2c8830904d10f2e1848392837b196429b8a0d00520a842d685df04c60f2c2a980c2824706f4091408b880626cc4c8891101160ffa201c4010cca1f6c3ef87cb0dca0abc4df899712323dc44d7808b015910064e089cb1362271c45884650cea0ecc2ce43ff937624444c28a9713510f2e0c78028857f119410542b988d61672157c4ab0ca1082e33a84ab041509a6289851b072509760e585a884171ccc3e5865083a3142425b8954838b)) (q (ReplayFast.packedGroup 6 0x110e61d8c4718ba0cfc0f583f7099a2d3422181ff10a602c406181cd005d131e623856518bd0b0e10885670a5201ac1a181e503d60fdc2668b4d0a4e0b0c30d8c5f04363d0c5f142c383d618842e787ab1e863aa48488be2856f14a4293841f085a10ac5f1880518bd034e10880d30a5201ac60a81e905023092069c21100d604f415b84c705861cec069837d178d131e2948c2903d210fe1408c4e85871e3473e85290a4e0d147da855d083e18842f8861b18c90ade108853900d6309c29481e90502310a154c539169107b60358539027a14a46138bdd03ca07ac741852903d200140548b48836b149c30441b39e1210fc7df406b8a4e01ac05685290bc6003460640ad8a7230f2035c64300d60b9c0f9852f036614e40568c17021f04f474140ad8c8601ac32082e680d7149c29b80ad0a5e06cc321810f0c1e30841088133026e1a0c374810d03e207b408586870d5604d40cd80011d462a1c544864b18962f4c154833f069e0d2c19c839500b2016c0da82b700d50aa634186e90216061c08681eb00021e5c3a085370a52149c7fd8fcb0ab60e141f6859b00fe01f42cb84ad0552131c06182c3155a1984168864c8c971d043a688e88c1f08442948527027a085c10a8c6917ce175c625834500023b343cb841f111d043e29781b3015a14dc0878c210c860ab609e9070821f02b429b810f055a312c3f7808717ce107c2e2c53717a616863ee8bfc855b02b429b852f055a06ca281c41f20823f2a087c0ad0a5e06cc29b810f18960ab61a28bd302970e7482b410f815a14dc62a86430a5e06cc0878b5102960fb4321852f036605342f681eb069e17120a5c53716a205342f681eb069e149c29c852f1676107c16c908908f6120c03e410f8a4e31540a581eb021e0fb42d0414b829617b2087c10f00f9052e09b87e5005a043e0588be701022ff2056c64307f214bc0d98643055a04f409b814b03e614dc2948527042204cc087855707da0fdc05683e71835043e0a5852f0366190c156813d0a4e04dc1088133183214a43878765021e086461182df18362a9c3d58502821f052c29781b30c860ab409e8527026e04cc60c8bd90fde306c087877c855b190c0c5c1f31d0502b605682150432306460d8449184502b610880ad188a306c5f082170bae315a056c0ad0fde2a8c60c8217189902b60ea8bd917be085c22480ac8297190c0f9852f03660d14087867b1f960fb4156818b0422052c1a28529027a183c60d418b83e614a47e785ed0e2204f473e818b18350ab632183f90c8614bc0d98345021e3f2c1f6867b03e608440a3814b821a1bac73e878d0aba1884311814b0a52149c30d83e718ad062e1f3814b883e3ed20a3c5271f3d043e32181f30a5e06cc3a0873f0de21c5c086810f028e3a5c7e7813d02960a1c156818b1e0e18dc5378a6b0e59190e29781b30a4e14a42f185371192303c32183450c9519461f6883e8c9714a40008ecd0e8219ec18a90431811190e29385290bc614bc0d988c9180e14dc60786910f6e190c60483f70b41190e3f7808705be2f5c20f8eed182119060f9863f8d2218de293869a8c6302c41268033039a05cc17780ee8c5f08442514629826204cc442802c8c1f1acc1f3460b87ee149c2d0460980fa01e423d8a088c0707cc2b345f3801a0cfc2f3c6851f95178606d8af88bbf144c3cd42ff84760bfc45c45d79f0e0af438445d1883e2cea2e2c6830d3e183a2d0c00111e9167e0998135034e05722cec1eb0bd9160e3a68a628afb04f410d889885cf14dc29c8c3e838714dc5a8402d806600b40e18adc840b0814173456588560fdc3738423873a2f3a1c4c0db085a024a1a0c61110a5091e0d98c2d17f214a40f381eb03d208441c48539187600342b385270d1a1a1c73f8e93030e233c0c28c51179e066c3f789ef17c506ce0d983890a7230ec2b2871483670e2429c8c3b001a3a042b383891f9e07cc0ed82ad0a7230ec5408a7d0eda2c440d98287048e2a3c39642df8892021a14ac567071214e461d800d150229f42948fa50d22000482b841f0862108c3d582df06820f9c3998c6107da1f2c30381eb1cfe174414a86548867063c0c240f597c6154c1a14085871214e461d800d0ace14a429380f515461134042861b042208cc1a183f983e63e1207ac3890a7230ec0068be301ea2fe21c4c5290a4e14bc2f18c0a870f14bc62843438a5e30b216fc38907f61ada127c3f906860c5207ac0010e9a3f0c34686d50e821d7c34887ab0ace14a48648fa506860d0420f843307d60f9c24383ed070615f41c480f3070e1ccc3de87cb0522093c31440f381e603d4063424f85be093c32a85d08523173c2e582910ca915f633a86770b95159e2b388c48aef0e7442e456791160e2c393800d0a52149c2b389291ff61ce4000833f07da1d7c19c83950706121c1f488d30922230a2b3c88b071624bc393888b001a0e7485487390002159c3af88d30adb0f5c1c145678a5242a482187388acb00343484553845e0ef228fc5290a4e24ea1e6c1eb14f6077a1dec5290a4e3ca2021c52707c6010c043403b88f200ea161c2c30779097e12c825f143d01be1e6806e8a2314a40f58fc90fe514262eb845a89ff057409844fd8a52096c13081e489f714fc3a244f9869e3eaa27ac52704620f8e751852907c642bc0f244f38a9a) (ReplayFast.packedGroup 6 0x3c400d85390a6e03d42a880670206149c1fb81c30aa605d41238623094a290c12f9095088226dc20e849f0a2a12d426084bf06f6270c45689c913460a5c1a5834d091a1f3212fc33b2112120423d89b6848f091c61141c381e20fdc07a81c304162d4a0e1c3f70a7203d40338527094a2d0421783db06861d9c15b878d0f620f8c108840081e3006c62940438a4e0ce4071824c806b272414f81e6803703d403382c301e2319429483e90876107c2938035026e053409e8043038608441f18b450036040461241c3801a10ec29b81c30202097c61241c3883e14dc00d8b5105323efa00dc5270035010e03387ef0a7203d41738bdd182e0aa402187b70d82149c314403580ce03d40788c650a520fa429c8537006a124c0e18c4304bf003463582990085070e03380f5058603c4632852907d200d424981c3083e1fbc29c853705d631aa0e1c0670fde149c10883e3184a086c5f5403598ca097c01a8c1f00ce1fbc10d8be4806b097c03382c3088a10ec06280f501e2319429483e9083e1fbc29c853705d60b9c5f38c21001a41142be89730df21bcc0f581870e7e1ba43c28a1f03ce0b0415c824107a613f412c80350cfa0e14148403585ce0cfc1a7803503850bae29486231f7e1ebc3dc86e90f0a1a542ae8127182e0d3c5888b4503d6287c0f38f991b51097e03382c3088a03d40788c650a520fa420f852707c6084412f80430f5e1e1c24d83cd0c0d097e03387ef0a6e0b9c5f38bd3001a168200dc36100360ce2129c12703d6084450f40f181ea154403382c30a72040c07882531882003420687ef17d2111421d841f0a4e03141b0833904be0f8c5ea82110fba2ffa129c06701e20b0c3f782eb07da111421d841f0a7203d42948527070e188c1298bdd0c92305c1f180430f5e1e143c38f930b9607ac211864f03ce157482a9003067e166c0628339078e0f041de4253888a10ec29383c504a60ce21e2c43b088a1fbc17583c50aa2040c206825f8662111421d87ef018a0f1c018802f04be05cc03b82f10482287a1e2c62307da14a429383e300861edc3d7873f0f0e155c1818fcb0b9607ac1c2833f0c9e079c19c9003018a0f1c1e283bd80620aec2cb425386c2094a1c3c53718c5094e20680c481e30fb4161841f00ce1fbc29c853701ea03c409e824706860b9c5f38b5104a641121a1c0f50c9222dc1ec8b4081e30fb429c80f501e231041a18b5281e30b0c03387ef05d60fb4222843b0a6e03d407882e716a20d0e006880c81e303d429c80670a52149c31182b700861edc3d7873f0dd21e143c385cb0c9e03c4154814d1eb6400c82a855d030e03142cd833f0d8e165a078c0f1169d0ade15b8c168587021c03342b78e522d12123cc4118d22d4c006834f0a221e620a3c3f7085e3d1207ac52f00ce318403583430502091a033c085028e019c1c382b7001a24c42b382b70a5e133407a42b78a5e14e461d4067810a019c15b82c3077a08c429c8c40877b0ef416142b780ce02140358537087e30c415b8c68887f10fc0338147010a01ac2578c2b056e315a257c345001a14a429383f7116a22f439d878d095e30cc5ed8861046e04dc2ae86210ba2186a257c553056e2fa221fc067010a01ac6148c4d056f08c41de4067828e021403580671852311429b85390aa6312c61b8bdf0c460fdc217904d0ece1ec421f4067828e021403382e7056e0b0c311842b077a08447df8fbd0f6e10d675488d880cf051c042806b0a6e00341a28435088630ac2a9806717c1110e1fb8dac80cf188c1a2843700ce1d243da843f888617e221ac345186231542a988d117cd051e042806b0a52149c06980ad0a6e00340a385671862312c63483450aa62f9c21b832d151a3ce43778795070a0fb41f383e909ba117c28d847f08ea0a4409b814d038610fc0984291801a14a408682f50ab607ac0c3859b03ce0ae42cb4147815a034c0a38c4d0a5e0a5462f41478a5e02b4186808500d614a40a380f50c460a446148bdb068a0cb43ca855d026e05341a08b46865b14a43a5873f0a060cb2212c41f06ed0a462a98be481eb01ac07a41478a5e02b4006808500d6051c1a18c47077a084434686bf17f222945e74147815a02143118291086e0d147da87430e921e143da855d1f7e08440a342918c4602b4006808500d629dc5398c2900021ee434183bd04223efc20f8435084a2cd41f687391d121e1c2e58fcb095e0d2c39987cb0521110e10883bc887f41e401a44238a4e04dc098852903d6060c0f3432f829a2caa069c08501a6141c161c06b0a72309a069c08500d60034283834303da30a2042c0d3010a306429c8c17052b00340f6c0010c95034e04280d300d607b46148ead0a7230dc09e85290de61ba458881eb087e079a0f6c08501a63ab437c874b0e7e07b4056800d14c501b6017803300da05ca0f6c0d3010a0a5415b8ead0df23aa43a5853903da236419741ed81a6021414a806b184e0adc216842b116e07b41198c40856f14e461c42959d5a1a54006864a810b159c297853918760034042838707ee20d45fc40858a5e311c211806b0686021414a8c5e853300043dc40d381a61c0c0358343053214bc108801f18c10a6629785391876003462382110a5201ac1a181e503d20a642b385c10a4e0e1c15b82c31bba131c30b82c708862f8c266c76b1181))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb40a9463987da0062314c0a716b113d605882a700f201f482f818482a7054c3a4409d813a40640514331950a115419884ed10cd0bce1798254802713d400943fd8b6e0ff2313c3f7001a07cc47888548c4b0834184802b09b518861c687e3032615c4597461f826e1f8a151c53d0162106c1918eff00fa0a8c78245c583e6171230bcf3120511266101890111c906de76381b6865f10ac19742e382da0b8c78884988c1f183c05890868c1f10ac5578f8d0ece0cfc73a88891fa516760588a531e86148c274851308e60bec03e81370b39073612681cd1fa5182e2fc871d1e851826217821b036509661268fd30bf207360e6825902e517e67a18a5308a218c22f9c67b214240d22f8c68f208d0bfe4fa80b11e860b2c17f45e5868e3f2a249c0b10f75110681a90d5162105be21e837b09ae02c40b7440f8892111421d853d081e124c22080c48537080c14d45d18b5e25747b945cf8b7a0a422e5c95d222d17260c986fc8b8b0014450429b943e0a6c10e4033943e0874160824104b2096c01942eb8b6a0baa298c531164d16863f7844b037e3d0c4fa82cb1f8208ea2cdc2370dfd16661a28f8d18ba0fb469880191a69108e0058bec86df0dbc211459785be24922c7c63903c915be09383450add0946128910887cb112c1f2458b868a052a2bacff70df10dd61ba80308acb03ac04f451183d6012a263c2cb1db107160c981c488131854470861e86af2e0c5d6813d16f50cc622a80a4852f1044288831d06ba131c208844508960c74191835706620ccc2948409052e0312288c411149a0c8a281c2f90b32013c33044df8b7a0cd2266c0a70041131e2028359063912e62088a50896f12e420884b709be254225fc53914b912f624f8c52897310441f244af87920dd2254c5af1fe512962958010893f32e402f8bae88f7104423d429789760a5a249c53d0b5e252c25c85e488f70d747be444186ae0c82131c2631fb10f061ab8feb063a149c1e08fe8887f032403f442386d603121f1c5451fe90f4e2a287d8878b16e42499002877b14bc2a285a50ae90ee61c7836b1f110ede00d8a5a871b064c77943878a72296a1bdc5b9018a040422383ea86d316d4008434d86ba3fac03b8a16868702c47e98eff005e418c0e68cc2866b15341f3836907d50bae2a5911708920da41f342e786ba0c22161c00b000e2d0214fca8315260a7c0a68dce857300ac3cd429780fe0a5c03d42b78016001c59f42b187da054a154c2a90012000c5bc42a9980a00145a442a1801a001c5bd429f82762a4a14cc1430ab50a5e1308334852704ec588415582aa055c06142918fde112c7928399099507ee21589988343068470e41c383f6006a0bec275054206120b2c18d02c903d60d280ab84ea030a035c5290a4e41bc1018f9d02fa079a033c64f206500d610d8437004f3dd47da401b8a4e14a42f18c0d00d6019c07a85370036009c1738c310a6e13d4610813d001a242c29b84f5184204f40068290804f02b403380f5003601ac01380ab001a070c149868f00690a4e0e1813d001a1bac73a8ead04220a4629481e504bf07ac74141f98de21a5401a41c389ea0b7c60d41b58e761d0473a86f1006902ae006860a806b14a409e8ead0fda2c42013c539184e009c16f8c2b0a72309c293803507b6107c2f9833a806b14e4613800d0ed5009e29483ed07ee163c615401b80d630bc29b80f500ce149c0788027027a006c17380ab18d1006e07a8027027a053409b80f10036019c293803516a60aa45a28623001a154c1f18b41042210bc55387b70bf100d629c803507ee00342938aa7036a308c2a987e5005a02e452f8001067e1d0433d41b58f6e1eac29c85370a523e4c0f581e5036a08440588fbf085e2f9201ac5271882305c311855307c62f74108842f0bf21edc3608628804f03c400d85390a6e03d40338027006a070c62083f7001a14a429381f9154e1bbc58881eb03ca079c0da82c109fa02e41208a5f0056060c3f241f9816206d40f588ff067e010a0e1c527038602b2021c0431fa5070e0068aa70a52149c37787950f6e04343f68400806b019c01380f1003614dc29382e718d200d4055cc210aa60f8c5f38211085e00342e2403585ce003429b825f05ce003403385390a6e00d4108889903d602c40da40738e7e3aa480d8fca806b14a405481e8804f03c429b80f500ce01ac294803505ce31a45a8800d069e070c61080730c4e1894148808303f208440f281eb021a0ac437586a11cea1e34012802705fa156c1dc80ab0d961e820fcc34f001a40144b988990df20a3435181f9004e442c38f42918a6e3084173800d04bf2f9c123c68f2089070e29b8c69001a149c2a983e317ce084421785c4806b03c429c80f500ce149c0e18c41055200d45ee842f0c92305c1f182111f7e3f8c3db403581ea14e40e18c410c460aa4078801b0a6e154403381030a4e154c0ba8c17048e01cc19f833b212a00d2039c0050a5220242ae82110f2e21ec0f240358a720fd403385290a4e0ce44d1825f115a01cc0f585c9006901ce2a98c170a520f444c6821100e602747cb903c84bf097c36e86df0ec21f4c25489a70b16441c4e4425f9eca3d8c4e482930b1a25fa123c6230aa2097c84a8441136e107424f8515097a130425f837b134e22b44e489a31eca0edc1c686dc8387) (ReplayFast.packedGroup 6 0x12066a98d6d17fa2eac0048686865f353c6bf8bf9042e07cc0048f84837316ec307813d0bfa188c23b8d4b065e2da20bac027088216ec29c8d2f00d2237c18081750c1e04f42fe862308ee2da45f88c7f00be138424081b91039138629c84e08c1f2db46a785991afd15be0348d2f004e15bc22085b90b7635cc6bb847d1a9915be46f802680d334bc013856f00d118260f98f5280d33fd47ee8d8b1aaa07cc7a98b7306e22ffc0048f851d06199c034456f804e34bc2b78ff51fba24ac30483711fde0fb46a882170c1e11dc0f981371e9225d47e9842b19a9183e6b68bfd085600247a2460996de04ec6a884770bfb354c5b885f9827600142f8456f8ade17e45b583711fea3f746bb8bf71a9a002410b81f3127e22643338cd68bf33fd47ee8d771a9a16660f9846e8adf14cc52d440f8b7211021d5c40f0755110629c852c855b00245f942778b62200211fc0b120ca093207bc50b0936431a013c0271b1102161358035830e0612013c027042209dc01a8d631aba349c69c813d0c8a358423b8d490b760a045f981e7001206ca039c3990b720a44332823e806b09dc0138211006a01cc6998d451b02003409e86451b160fdc2b78d6f07b217e46aa4073806a09dc01380850c8a03dc6a18d3f07ee0ab469b8073035e34ea156c3f70b760a040f381eb17de43341c585fd0f5503de042864501ee003410882ac87b30034165c2110b760a040f381b383d6161a07bc00d1afe0fdc31380f1842216ec1408ed703ce07ac00d838b06063cbc39d81871cea401c0c240859a4634b42cc86451a62182466683f707b22d9410881b3083e27d419e82cb207900d613b8027042200d46998d451af2360400685b9027a0e642c3812703d61be4303874b0e7e08fc53182911add00d613b8027042234bc0068645006a34f46a18d3f0b720e643118085047e34dc3f781f30bda20ac09b80f6810b0e6400686651a76021463e838b104100d601382771a5e191430780f1047e00d42208d76806b1fbc01a40f1804e09dc69786450c1e14a400682110502079c0f580f1071619a42c38d728cd314a414081e703d6009c0068277042219942c385290502079c0f5800d042235a46428807073a22645b681370682295466c80e7086e121c5454665850214a41488a5520220b2432bc58d0309183e1cc8d771dae110633a84408afb34a41eacbed07430e2c52c4277804e17cc6af83a11a66003413b85791b150e861ea8ff50afa08442978ed7047e083c6a0852f001a199421583a10e3610d41fb860f16e115f62be8d408cab0fdc2cec00d086915f61ea8ff5001a14bc76b8d8507ee354448486128af30fdc21a43d584ee195a15dc5bb1dd509de29787d90b5a006432c83110582250c11d82770186169c54d8591057627f42bc40278afa009c6b78d331a8a358c00683d51b0216746bc843507da0fdc00c8d8a8b3b007c6aa85b9068a19142968d8b065b0cb40f986ef0fed0f56699800d07aa10d41fb8ff51b1510d61bf873887ab1f646bc40278afa009c6a040f786822d9a013c027086a166402680f71aba35646a4813d0caa11dc6b040f787aa0034334842b0c8a03dc10b838115aa1c6c66c859d16d903de6a780f71aa519a66b48d4b027a11dc3228d6c8ccf04dc7e945999a4e34b4694842b0b3110d60138d2f0cce3564215804d1a92085c32a8d610c26278c21a87148ccf14bc1ea800d009a3fd4332842b0742085c38d83810cce0fdc362466796e2167466e43a18856354c1d08c7e8ccb35b46a583f70ccd19561ea85ad00320c441f6826b0f11009e2f980271aba349c6ad813d0c8a358400f84771a91009e2f980270c8a013401a84419ace35cc6bb8d4d027a0d140f98440806b00341cc80350c4e04f41a2832d0df21e5482390351aa5189e6bf83f91a9d00d66b48d6d0cda352a013cd2b1a5a34a43228d31006a333400f8d25042e209c013866516c90fe610b83f88be71f646ba457d8caa15f42f98d331a8a358c6c0804d1aaa17e43228d8a8bf304f431345f38be634fc6918d39009a34dc03986451a8501ce1fb81f3219a01cc3d545f38be63574693813d009a352423b86451ac117ce33b804d0cd204f400686450be204f40068d5307ee18242f983d919a20cfc2fc8b688cd319146bf868107ee19a2340cd4f0c2635fa33bcd2d009a349433b86451a6119de10b88270c1206cc5b28ccd0ccb107c7a1457d8caa15f46998d451ac635e46c0800d0b7204f40268d5505222b4c66f457d8caa15f46ae8d271a72356c2dc804d1a920e641488cd31166236a2bec6550cca19142be8d3f1a7a350c2dc852d0fde333c00f8d3700d23fc438887b10ce63efa2bec6450cca00342be804d0ceb003433a821703e617b409e8d7307321fbc49f8cd88ceb353c6a6813d07321fbc668862b0ce7107c043466d842e07cc09e85ec8afb35fc6bb813d0b7214b43f78cdd0afa07ac50f8ad31aa519966918d2b1a5a16e429687ef0a6e3334698821b0c462fb400580870d0e107c78546559fea19543328d331ac6362c1fb800d0fd62ffa332cd5f1fea199432a466980e61c52332c657001a19946a183f70fd62fba332ceeb0a5e36141fb86650ccf085c0f98613099e1c3c3278edc8ccb0fdc00685bb0fd62fc232bcd3107ee1fc45f6465587a635d2325c1eb07a1190e20d801882a7)) (q (ReplayFast.packedGroup 6 0xf040138d410a9611bc6c345178b16145c013458b836a34bc6be82cb00122fea2c1c28122250f061e08d888ac306d46c183c1804e34bc24482ad0782145c14a8d6a8a2f15346a042ad8912009c69782ad0a92145c29383691abd145e00682cb07a2354428b8d8507da22cc5518cda855b009c2448d2f055a15841e0c52b0a4e0f022b0c00d027a35446c3821707a21bec6c242ad8c0e07ac00f82111a5e04f429585270ac2004415688988ac307ac108813d106112260da8d7c878300446af4111878204420dac027036a122469745238276411a244c5431b0e1514237cd6b1aea103e2158c870c4e2fea145c3111b0906d60da8d8882cf288c7c1850f0cbe059a0dac0270a8e350401381b50a86361a0dac0270a56149c00880271a5e15146b58d5f001a0a2c6a8821707a236140f9846f11322dbc09b80271a5e35446c281f30a56149c0da8fd316fe20fc4fe85610b290f46209801885170a0400f8607042207ac04d8c8707a22dbc145841f086e27d466d428b873a3aec044819b006a1db2139c4ad02f5009e0138d8883f33fe411785830269009e013852303f1009e1fe8d2f03f2009c207858f0b16237c2fe8d7d1aea361c0f98c870c9600245fa839d03f628444f187430e92122410987870e2617340ed828b04e5192e6b5862b885642a22fecd8b1aee35b4644842b215200245fe458b8b1e237c49e858b0c2e2dba2c5cd8b1aee35b46448b710856162a207c40f03f1163e1ed8d508b17001485443fd83f2148c0fc892b1a5e0ff42c583db1aa214e41cc8d8719b635d42558d7c87fb34bc0fc892b07fa35f42c581f3048613845b7458b91be36121fec0270b1e35421edc5bb08810f5619f841f097102d629e830908360a8c19183c9016a0de216fc42b1e4d0b762dc829083f307e46af42ad855a349a0fccd8905ba0b7c0fc86d9001a321c2c58d7c85bf34d40fc82dd0db20f5469641f9804e07e416e82df1a5e35c405e83fd1aae3a646c642df85ba34bc01382311ad6009c0fc81410bf90b760fc82dd05be0f6c6b1842b19022fcc313c00921510f6e6c3800d085642a464340fb8b760a040268ef915ea087c07d42df85ba07e46938d331a6a0b7c21583db0ece39f40fd8c7a85bb34bc6b582dd1abd185e0f980051fc61a6a0cac1e3032a2cba16ec2dd1b1117ce7fc822f0b46160e75181a701ea2b1406142dd83f2009c30b82dd0be6009c0a08d8485bb0a040268ef90b762bd410f85830fca06140be815d05b9185e15d8ff50bfb36142f9ce991aa10cc611b833083f307e46ba45cb83e61a4434d41f98be635942f9802703f217f430b8d350c4e16d42e5852c8c4f0f646b846178a0e009a2fec42303f117ce01381f90be608c46a48d27213217f40f988da8bfb349c156863e8be7108c013909904620bac2f98d6b0b970a5400685ca846308c402645f3884613a42fe909883f307e46ba458f8b7608bc2c78f1c8b9714dc2e541f99b12009c0fc8d331ac616746aa85b90c8a362c29681f3001a18fa0fcc1f9004e357c322859d0b7214b42f985fd001a172c6b583450c1f052c64345fd9a5a34a463d83450296002c00d45f38c8a16742dc82911a5e336c6a88d850baf00342b745cb9afe19046a7459d8b720a04303801f1df242bc07dc583026203ec0c24583834a3d8432e80c28adf07cc078415b82c6056a298c5af0a6107e62f98d88836b354466d80f184323e12013cd41036a07e42b780271b0634bc09e8d5701e21bbc600857d80121a42078cd8d03e604340048c00804f03c429180268adf03c4013853d129d148e2d9844088a7013430382110c9506d60788027036a3622196c1870fe907e601380f10b6e11020dac5331de103c607881b5065a07e46b2432da1b6009a0fcc1f91a6903be01e823304f6294c7a1845301dd07e600685791b1906d60788d6501e2009c2918d7b01e2009c2da90db0a5a0f6469a81b51b1a355c6b8832d1b0506d60068d711b0607e40da45239af6108e2da8eea87b311242da85ca8367104c55140f1804e06cc07884230db2357409e83d91a92436c6b082ad03150f6609e828117e6002474181eb1e1903c62b780270366108c1ec852301e200342be851707ee361228bcd851aa2145c6b5457d8af235fa291c01907da16721ecc5b30a5a436c0788655001a35fc09e857d0d0e40ac2eb40f1809a0f6407883f71afd108e6938423086a0b7e1f683f7003234c20d9c0270ade0b7c6ad8d2b1ae600340d98d67068a052c64141b39ae604f400685b321b614b46bb81b31a9a22cc0f98cd70bda08442eb41b39ae60134140821103663c3216fcd5f004e15bc16f85230732436c0068d7d059636146b58d51065b0d1419642cb859601320dac1b50b0515f66a98ad30f490b7e6938d2d0b6614b416f857c8adf1b640134523804e13a616f839889c314e41804027804e350225bc33f061111d65298f43037211d429141b9839a06e2013c0271b1112061c28f1a865f0a5c22584b71e4906e65298f4309d218c20bac0690b7a10447628b350ae610f4223849b0a2a27ec25d831d1dfe0de2034c5bd052e104476289fb166a111424d4027804e34bc03481751b02237c6c5813d088216ec6aa81f317fe00247414175804e34bc034856f11be11042dd817503720ee4197813d090211dc6a5842b0c2e18ac19f823f19a1) (ReplayFast.packedGroup 6 0x3f4140804d03ce095c6248b4f187a14e41a640fd80121a046244017821e32e412280fd002e043c36d814b067e0e747078e570d0e39d40908961175e06e44438d0e848b03f400b810f0d1a1a1c165814b0d7e39d419f82450502013401e82111a1a049c06d808d026e414c0eb42458a860aea0cfc33f065503f607e810f0d1a1c4c72f8e0f042e3f3c72e85ad1c1e085c74d8fcf04d60c4472e410f802e043c0cf8245106a0fb400c818b997e32840c58cc6848b005c087819f03ef0b2c65f419f8db6124416f8cc8821f005c34880010dde1d7c07e810f073a052c248833f07060e141bf83ed061e00640cf8dfd03eb38c42c08e34833f14e418d410f802e00043af874d073a07ec0a58491067e0e0c1c2837f07da0c3c36d852f063638da07ec6910df216ec140804d03ce014e10881eb0252066c0794017802e014c72080fd03ba043c34886f9033e383a0ebc12102760d5a0cfce5703ae397a087c1dd063e383c72f85f1175d03f634085bb048a395a00bc053002e14e4348871518920774146810f033e1a3474986910f2a1c5441a8e7b07da3fac07e81f50c2607cc62f824316a507d66168c33027a037207ec6910df203f4618419f8b5a0c441358c2f1d363192087c2cb18b5005e0298017021e07740cf8643051a331c65f8ca108fa33220cfc5390d0216ec0908281009a079c12b81eb069a3d4c5ad410f802e32c201ac2cb195d005e02985390d221be438a803503ba124412e828d0116005c793883507da3fac07e861303e63a0c7a9813d177103f634686d5021e39b42918bb6802f1a3414686d514961a0c34f86910f2a1be429c8e1d106a0fb47f58017027a0bf4741819f033a07d40fb85c70aba15641dd867901f9005e5c8813b00be005c012428d906a0fb477d425d8d221be429c81210d0220d41f68feb0566049c2c58e8283bb16cc2a4844083af04f4823406f8a920c0201ac06f006a022c7258e0703e63a0c09e8e4481bb183c19040358d221be42dd8281009a079c10881eb02521fd40cd803480df1a3435f86910e2a1be429c8f3300de20d41f68fef00320374703861303e63d4c5d440dd9c1239442918ba680df14e479986910f6e1be42dd8fdd0c160374140804d106a341c8088211045608841f6865d20e204a40618fef026e066c0c7806e831316b4188410f827a3a0c09381eb03ae0f5a029c0531c5a014c65580530d221be438a8e270922062404581dd04ba0a34042858503e6043c67d40858d1a1b546fd8cf105fa266c46e819b01090a367198dff110e33fa12ec68d1d26048471a83df083e37f40f98fcf1d0608447a1829e83bb022c3468e930a5e3ccc73d841f03de38d46fe81f30c263d4c5cf418b827a062a0c4c5bb0d020a0402681e7042207ac2c38e3081cb0cfc1f68342817f07743528fb080a7014c0c48c5301ca0e1405f868d1d26233c63141898312014a0dbc5110d0506261c580e5031206dc64e86910e723fec377871507da0cfc00c8cbb03e616143fb8c71196e04ac12e41b7871603940c486910e721a0c7fd86ef0df21c543ca83ed0d3e0cfc00c828d056a0d4c09e82fd06961fdc17a819f033a07cc0fa81f70b8e2bcc57781b70ab10d4e0908e0d03e616147a98d0d04b22eb215ac6910df2048472c8e11110e10fc68881b917610a3600c852f1e6609762a28ffb067e0cec19c84e5077a0ea20c4c6810311091609e828104be079a0c4c6910dde395c09e87f70b1641c2079c0351cfd0396248868d00023fec749875f067e0f7c810838281bf066c27a40bf8abe006429b80df0cb210645228591017e125a06fc55f0c8a05c486b8659148a15246e182c70ce202fe286825c80a71a4434680010dde1b543af86b501e6014c6228cad161a0e2c39c8ffb07060fb423583b1073e006472183fb0f021d3c05f81eb03e6180470140bf9ea61fdc1a940538d1a3a4c02988cf1896022e05f801880a71a3436a80f300021d7c74986910df21bbc1c580e51ff60e0c1f783f307622364268808b0bfa3a0c17a8125051a06240298127153a0ad412280de80a703cc83882b5048a014c39580cb03ae2bb2045c4d1076204f409d808b0bd22c4c3c146b589223902351c2150fb91a6600189608d2b000c02f834902862b92314c62900411a062a282ba85330d2414c4677991a002c5e4443f828613e21ebc3ed07ae10fa33ac2171f0919a65578fcd205117c609d85f08ccf0cfc7c4466595ce07ac7a945a7801a04ec42d83470d69074e0528b6280df14bc2d3859500de074a32fc739207e3e92325c43708dd14462888e7e8abf3fd42958527001a006432c83ed0e720e145228dc3030e157c7d98e7e8b1707ac2c545fd801a17f2307c33f2069182e2a18e4c8bfb1a44741858f8df207ac093858b84222b9a28bc6391c9512260c3859488df086c3ee440f9b120a2e1e080271a5e0a2c6ba832d1a82152c2078d86865b35042a68d6a851712242378d2f0516354428b8b6f052a357c1968ead0df215f45fd432d8422085466d80b1054602a404e8d85030a2fec0f9832c8a2f00141a4860e851711bc6a88d6b0912009c697813d0a92361c23b8d850516190c6af428b804e12240da83c11a5e15246c38217027a35d423b8d85024214ac293800d0bda07ac14580190cb209ac1f6843912d60b5c66d860b16dd11be69785170b16))) (q (q (ReplayFast.packedGroup 6 0x2b8417a81270336061c317403580a6005c01a80ff08a60f44002818a81d716e422583e71cee12542b280770c0d00d6029803500122cfc004800d00a6005c0758111179503ae0048bcc806b014c5ad8053002e16e401a810102160aec0918993033a03ac3488ad30e2a04f42c28cc0833b31b46398c790cda31da091c3d1002d042e1e285b9193632bc09e8ad318de02c4308837b0a1a15942268cb5042e17b40f581f300fa104c6594101806a005c02983d31936040463786910e2a16141e88cb2820316e453a8ca7078a02c4308879b06f62f341f6841306e60e2c6598fd303e604dc38c4035802e014c07f80350576165c40c85b90242181c14081ff14aa0bc41a5807707ce107c091403581fe014c01a40ff802e014c1e98cb081d7328c64f8c6d027a091a042c2f10695014e00b85b901a60214029800d0551034e29c801080a7021400b80010d0e1d343508e7500a6034c07580ff0b4e0e744cc832b12c2107c19f850f09723d4c0f98e3281ff00043a689990656107c19f84b9176a0d5c5ce40eb8d0e39d435080010e9a16e453a80eb0b4e266420f850f1ea607cc71a40eb8b720754000875f0e9a0e744cc841f07ce0fac2878407090e013c1c183850aa221a42e185a5091239fa069c053010a005c06980eb02021a1c73a813b208e1a44377868d0e26042c443845b033a03fc224850f1a3106761e88e6e821739a407f84491a2a143c2c28e6682031a1c73a813b208e1a443778e451c9a221c22d8d070366392a075c6871cea2e940908bb50566221c8238b6301fe2efa069c053010a005c2a8810101d6151406940eb8d0e39d409d90470aa2182c069c3990c063d4a029c0010e9a021400b80eb064a034c4cc832b083e0cfc25c805308a61492029c32500a61622069c6871cea1a84000874d0b7229d4069813b0b4e049c10886651bf903ae00b8085021603ac229813b0d221bbc3438e750d42385c12182fd1eb607ac0cd8187030a30bc13c805f0c5103ae00b808501d6042e080845307a6381a080c3d3174903ae5c982cb1769034e0298b92810b005c1d88085002e048434886ef01a603ac854814b083e0cfc28784b9037207d42dc90a9083e0fac243839d06ae0dbc0ce8d1481d7005c04280d30d0e39d4346871300021d040908101021603ac128847b1c62221c67e42518d0e39d42dc8251110e3912128c2e919ed03ae34687130d0e39d408085b901d609443518585110e107c2878e6684a3264c68d40eb8d0e39d4346871304a22f7c2c2888701d509462dc838b0e720fb41f3841f0d46341a085c3c50b720aec058861106f606e4286833f06d615942268e2906260e2c6264101842e411c7e7813d07a2399a075c3d11c8d034e34386ab0d1a1afc000875f001e16e42a88a7501d6042c1ce90a90296107c23383e707d6101c243885902020e0c1d780d307160d543aa86cf19fa036c10a808d15a6094402b40d3864a067468d80d31e6506760a5839d0d0e1aac34686bf01b6085446a808d127e015c0ce83a2821703ac1e9860b0fb103ae2dc8a750aa21a1c73a868d0e26085c8238fcf026e159c59380eb2152052c325841f067e143c7e98d1881d7389c2af8e4a815b3c442314085802e16e41bf8085001a002461380ad0021021600b810b06fe0fbc07483ef0b72000434390a9029639d420f833f07ce0fac25c83ed090e02141fd86b681d30f142dc80b10c220d043cd837b05a603a4286864d108603aa1fdc345071630b21f7c39d0b720004854875f083e0fac2438383070a3cfc1ddcdfd071630ba1bfc01706fe0ec60068009187a16e4174437f80a6005a1b7c38b15160e0c20f875707ce3a2458d4357873a2f1a1a9c43704362be21a0c12113ea0d040dc844706dd0d06192812113ea294c1a0841f03720844580431187721014080416f867e1aca085c01702160034004816f062211ec61343118b72048404d8281009a165c15a8a5505920b340c286470b1a004461e416f8b720ba461b411188220442085c01702de0c441a986870d2239d437783c508f6385c09e82fd02163a0c0cd818703d6061413c80d700fe0fb461787eb1bf90d4e00b85b90242026c3038281009a07ac12b8211056a165c52a82c9059a061432381870b1a0d342c386910dde1db4718434b82e622e218dc2f910262d62188c0171c0e014e303804d05021a1c73a8052857716e473b844b01620ad424a80ea856b112c4fa416f802e0f4c00b8e07013605bc026860703d60a0409087d90a86295416480f282df0f142dc80b11f2e05bc4fa40c9801200345e540178192005c14fc00917a10a3606d88aa81fb00240068c388193005c0048c53002e001400480fd04ba0e742488a11048a0a34507841f073a1244508800500122f945a7800918ca0a8c7a189f50b66318c16984c7019209ac326428d848a2f945a78c2f01de319212ec009001a30f2122c39d1d0d043e32c8976820f1dbc38b87671cea411c0839030819307cc74b880f0e2a0fb436b80c91dfd03f607e8017000a0024006810f187a091412c854911be2d3c004835d02562f946178c5b1166318a12cc009189109160068009000a30f40878245169e14e4090835d1fd60fb463284d504b22f92122c1210a9e39347228e0711be04f423b8e4a821f00240068c3d1256312207ec0170b760014004800d0242) (ReplayFast.packedGroup 6 0x4846de821b1fc24114046819b026e0a0403980a7030a151458a8074818301441de806100a206dc060826719c606e61d58da48183099c6de8da50182149c52d41b780c201440db82670b72338c2258c0d07ce0e2c1f68738836f018402882671b7a0f4c03080510436099c69780db00ea1a4434386f90e2a1aec6cf8fe1208a40ec046819b026e09ac053857a81830e64156867308dd014619e805080eb086c34886f916fa40146db40519ce601d402881751b7e018403a80510136030468e85bd089639dc59a905d056a0d02060c21b0d221be47568e6a80eb07dc028ce2100a2018403a8dbf027a2b4c68e844b0a1d01d603a80510b5e170404fc5670a590146710805100c2152403a8dbf1ce619b473840758a8a39aa028c3d900ea018409080511c4206dc68e405188961fbc1e187c11e4a1f9c1d4819907ca13b475b809f04b608ec17682f10cc2409c028407585fa06e422581ef036a01840908f2508960f0c1d484ed1d6e083c3f383e5013e01d4059823b0582030405387c1067e170c264813b1b7d06e668e8e2100c206de49f82271b7d03ae10f822906a6030c15281de80c303ac03081b70a9a0bac2ce41b780c203ac2de854d0bc60184075854d0b9e137c20f85bd1e5208440db83c0836709d410e406b80d62512075c33d1bde01840758def00c2181c026828103d62954164818513fe061c73f8d9480e701cc026410b8a9a150423d84d31dc2104414b8ed5076601ea030c10b05d6042c03081b30a9a0f2a0d9c10b00c206e40a081b3194206cc2a682dd19ea0b4c20f854d0d221a1c3db8e1d1c3e20f47df833f04222ca476f839503361ab414541b38366153416e82d3083e31d46638c910ee633220d9c54d05ba16e41cc828b0882021c20f81b319fa346467181f30c6e006c39f875d07160c4c181833f07da2ca41f48395090e070a0d9c54d0d221f7410c81b2837306e470b810b00c216e40dc80e10ace15342e58db685a716e419a41f58a160ea209fc54d1e4a112c1e183a909da0d7c2a6832e80c33884085854d037204fc27d813f050a153429d81930a5a409c2c98595098601845918660827f07d42d7813e83eb1a4438a86ef0a9a39c43578dbe836736f40fa8e6e8217042c0d982d306b7152450041b3821615242da83a3021600043a085b50892152482085d50629042e1698def02160f2c29385b906b5042e1d88def0b720b4c08581b30bc5042e1f0853f061a19640858019205e102c6e043e18b7200043a086910f6e37ac6f68c1f07161ce416583ed170a0f9c15d841f02a23efa1e5c5b90bc50b4e6f782d3077b152427443ab8b721fbc00842d39b2a0ef416981b907563742169c1b91bde0ef46f285b905a6371c0d9844085a737b42dc86910e2a1eac6f581f31d2e3f3c2e6826b0c9e191c0a8821105a63ada1decc951b2a0ef46f7850f00320f8401a43bd9b960ec46f783bd083e112c1e586910e2a3f3c67582191bd90f2e6f88ced04321f7414543bd8b721a0c1f383ed0e720e2c48a8c20876306e46f243a3888237521adc0111ba106e60dc9081037214d42a2839906b606e429a85451f8e37321adc1b9210206e429a854507320e8c1d88545077a1f041ad8dd4877b24ac67343b1874600043a0854519de30943e0838b1e410e8e17e868d0e261a1c0dc85451a8e32646fa8219207627bc1bfc26b0d9906e62a883d303710dce2a684e086df002c27c435f878621ba0ebc10303ad02fe00580be81f708c407d41678a6e059a1abc35f07790d562db83ca84cb099423840f5834e03d21a9cef909b10d0626e8518867b16d44c942fd8a86108a17ac5450c150ba63128876855318d415442cb800e3ec2159c54b10c1099e08180168097002c025425184ae100a127c53f04cd07d60f9869a837306e40fa8545049e112c148833d078617442da87e7075215841f284ed1d6e027c059820f00ea08ec16080c11b9a36640f98df2849f06e40fa85451b9a33bc6cc868d0a621c4c6f98ff107b237d20facdbf0a8a07d42d78e210d221bbc38a824d8cde089e0f98e7082b715140ad41b983ee37a42a68a7f0422137c548841f037215820fbc5bd03eb151477541b99a2e1f7466241b79a3a1f7466541b38a9a372a0cec0191b75062e00b8db282e3036c1a94107885e285408383de82df18e45de4139870a199a091c38b036d03a63a5873f01d23de2085c0190cb20fb4532859081c710ac2168d00815f0e2c83a4093844e0d2a048c2db06ce09340718fd280a70e7421a8001029642a43af830f0ad9005e00b828a80a327f42c84035a1ae01440b84017802e014c01a80910126042c05780050b7232ac008853d0315024e048803500a6005c049810b8b7204061a3800500023b343a080e9883e41042f240af800a04ec348858f1ea5024602980170122003400485b901a62f2a049c5b914ea32aa048c0e9006a014c00b809101260f440c54093802e014c01a80e903ee02462dc8a7519561a1c35d80010e821a443db86f918ea0f44663824f0fb2150c6649045043610dc04881390bf6024c05787e10a3903fe21b864881d300d4029801701fe0034004810101d22cfa080c5b914ea2f2a07fc017006a014c07f83c50b7218441bd850d02422d6c05881b902de159207fc5b914ea32ac34886f90dde0f142dc861106f62d6c1b98fd3026e)) (q (ReplayFast.packedGroup 6 0xcc6d9808504ce032c0198e0f011e00cc00685490c8a42643208e5c810b021416d808703de11441d485450c8a0d5a042c0b3010e021424880c7022204c42d685c10066147c32c8189052e02a2098c491028204466dd8c0d015f002c05740c784ce031c6e5854d001a042e24886451c3a02bc61740c784ce1244063810b1bd60fdc46781f30eca155c6f2410b84ce003400c83ed183e0e2c74740c78a9a3a64112800d09221914631838b018e3a3a042c0851bf9039e1a58265117102166d282671ba2099c248854d044a021471a8e371c6207cc48d80c787da124a059c0331c1e00cc6d98087011e02cc13380330196031c72f40cb80663782063c0331cae031c2a68225001a00cc0f98c53071602c43dd83ed125a0c5a063c0331cb902ce01980b3031605046c940b384ce00cc0a08de0810f00cc04381ef05b615141b38a5f0a3613941d44087810e00cc05980c71c1e38747588d9e818f02cc01980c7092202040d08d1b19c634541fb81f31235031e0198db30342343c2eb8e5e816736946fe808f1c6a33f471b84ab1c61023e0198e2c810f00cc04382671b4a367c67180811b65021e04381411b95021e0198189028200641358de119d637b41f6896a810b05046e8407397821664738406d9b3237a422b8b8880d714bc0ad40698a6a2c9a030c54d016603b202eca3f1d7e19aa02bd0171d3501563ee8f350d5900ce030803300d20444019c06100660cf42de829b00d607da028c2030c0d00ce02a806100a20aa419e85bd0136059c15a8057006605dc59a81ef0996021c19b84b5080e08741b089fd00ba09d40c08b5903fe140c1a5405d8b7a079c52a81ff010900ce02880c907820184154833d00aa026c15a80570436036c2de841f0876111401983a9018a0b6c801840d0976121c03d80a7016e017404786bd0da6032c1358a5505e205cc0388031066614b202ec01b0012002c4354033867a14541b0849b0066286c0ff807700da1d4c1e382da80af01842de854d09be3ca421d84450452087c02b83a9018a2ca4801840d097601ec03f802b04021fa409840578b7a153479482290a2a0d8424e8b2914360f1c017803100ee06cc0ae405580c20144154833d0192075453883c503ea026c1e082bb0c0e013403981ff042209042a282ab05e2039c166834b02e642742438495014e418410e80c5166a0ebc1b0841f0062017402a810b002e0ab202ac52101b6437435e8ed10da6015402b80c7073e0a2413887250e4615fc3ed87a10cc625f210ec5bd016e01dc0f28da90439086e67e800d19c507d62de854d09be3ca477c843b088a087c27f815d018a0e946ef415986260c1a030c33d00c102ce1e181f521110186059806102230eac08885b9078a1044762900b08ca1e6c21d8aad05ee3b52030c05100c237f40058c2e80c3014410d80610b42056467e81bb80162f920acc21b00c201442d081590376002c6328219183e08f600d85c8837706ec0818dd1090a17220c1cafb0e0e3ff2030c21b01660f142dc80610a9a0cd416e843b088a03141b08b29078e00c485a823d034e060c835815d0cba191a11ec54d0a5a3b7c11e90a304fe195c323406181660144137806104ce369210dc21b00a230f40018b9c8437275c02840b3867a02ca09fcda7000a2e82059c0b3027e086c2d082e4841f275c5c08003182d04fe059820f05d602cc22581ef027d0bae22582b51e86287417f420f81661fbc10782a900a10b0e161800d000e2dda161cd9b000a2e2a060cfd101810ade15b8b5700062f2a064c0c90ced02ce02882eb01660b0c5ed800b08f633c2161cb5f00062f6a059c0b305d6014423d8d0300162faa085caa519cd02ce17580b300a20b0c2a0810b065e0c0c37e82171a410d0610b86fc8217014408582c385862f740018b60865f2d740018bd885d70cbc175805108f630d40058e00865f0bac0288b97000630d2189c00700162d1a183cb8b0006309a175c0b30e1a0baa181c4111d1a1cbc74a846d00f50b4e1698b9f00162d4a175c0b305d6150418184111fd50c0e17580b300a2042c5c4800318490bae05982e505d605646ea42eb80a2002c0ac8c2485cb014416bc9d71742000c621415982b20c1c2a6906f20a204ca169c003000e3102156cce100162f5a0fec00918cd02ce6df8051011a014400280090165023604681b79b4e002c60940c196ea363a046c00d011902ce23d8b54811b002462140619b1e002460b4051836e0ef40db805100c2048404680b30fde0a6a059c607009a0a040fe8241059227fa046c1b700a2018409080b3011a346c0608e1e811b0a440468cf48523085c38540b38b7239dc24a844b0aca0f9c29d83d3057602cc03b8290852f094421c4291823a3b9c08f41b7867a06dc0288061024207da11dc193037a1f8c4c581cf163d089e1ae897914823daa0fbc5bd0536080c17287ef03ca0b0412082f709fa080c5ac41b7836e07dc2a485b5052234720fbce2103ee1fbc0308051037239ca10dc7ef041f129419741f7836e34720e1c19309ee41fa0dcc2170b9106de710806100a2030649f81eb08d10236347861f208901d61038f1480a3018402882671922018402882670182026c03a8ce30372099c671844b05ba3adc59a8ecf04220fb416b82b516f901d619e806100a2030415680db0d0e1aec34886f904ce) (ReplayFast.packedGroup 6 0xc9432189271bce009c64b82430d0620d40f58c210d3e0fb403e805f0999032e01f892b0a9a015430b80cb0a9a027a065c54d00aa001400b81d50166053406581f30a121ac42f6826b0ede1e5c3d68211206a173444b8ea3067e193c0bd82d916520bbc20f8fd71ead032e02a814d007e153446f8005198e318c29c809980be138c19f8ae480ab07540598bc1013200fc0ea80b3170a005c0ea80b30a9a24ac46f853900aa2ed42e184ab0d622d8c3af854d064a009c248891b07da0c8c41983850f85026600481d501662d3a01fc03f04ce0264739800d0be2099c0ea80c181662f0204cc03f04ce38f40ea80b3007e02642f8803f03aa02cc1338ba08133099c09f403f809237bc04c81d501660124060803f002e0f8c21a83f71bd502666e88049807e005c024800d013206d4000863b0e82107c16c833f010e319a04cc017006a00340da83e3000218ec3a0841f05b20cfc0438c62807f026406580cf007e3792067c0991ba1032e04c81d501662e1204cc017009200d404c854d007e027e04f8e6b0b5a399a04cc017009200d40ea80b300ab2ef40a08bc0809301242a686171c72050471a404983aa02cc5ce403f800a3f8c12180010d061bbc3ca81f10e821a7c012c005029a0d3c7ad82cb004a156c01f87050a01005e01980171b6500860c58db4802f0154010801704ce15142a881d5016600cc04c86f9009204ec3049047013e39942d58e6281331a447f1800d1731015649580168043005c4958020802f00cc00b805504ce396a00bc0550066099c65e80550066075405981d70092026400282670242005c304805f1cc612dc572409984ce00cc65e8267006638bc0478c58809300cc0ea80b30091015602a80ca811f0e2c05f405580aa153401986171cc2050472e405583aa02cc04c402183aa0082024c267176500860478325004e032c0148021006636ca010c0331972153401982a10132185c7f180010dde1c5434386830e8219bc35086a701ca0e2c02f808700921ce4023833f020a034416c8b290042033c20f839500a903960198c52813300cc5d7406b80d60262014c0b300523542063c219085e1a341588f448167031c07c854106ba02cc7b440a986ba00cc86880a90671009e1968026818f039407c80c70052041c0918691086a1c541f683f70e1a336c05883ff0215048e0058bfa821701f40f5820d2062362a083c0331ae903e6014840e81cb00a46af40a989ca297c28d80a8818f03e406380e50a9200a47788d4681cb03e408380c7005235145f7800b0216039469f410b85c606d2072c3251a8e0cb414580331a7a3bbc2348d4303d62a9c072410781f200a469c406b83de1bfc306806a81f3031c2a68029037e009a072c7ab2199031e01480c681bf002c21a40c78a4e14ec01340a988f2144c07c4085a0e21e7c7c240358a9a3a62014c03500520d7429c8321010a388413380b31b3d021629c84f31b9500d6042802909220d7401a853900de0c0419089790a560fb41c283dd0ed21dbc37a871707060e5419b884307720d8c22884e7015202ce1c68077044d02a624880a91ce636fc0838d1c8153099c32690091b7900d61b98491063e0d7429c806f064225e41f68def070a0f746f28ded07721da437a8383072a0cdc1b1884308a200d467588fb1bd502160198e0f00660214014835d05e6150403780c6810b00a401983730109021e0059036802f306c00b8c58810b39840c58de0805302140148087015211a42488c2f015e083470e40a9805237f2043c029010a00cc6fc80870a92280470a4087806614ec0df8dc91c261f8c615813700160e2c1238cf3006630ac0058ffb01ca1ce2014c0850166124405480290a92280483d8e71015e319a014c085015211a40f580b3010e037c4e987e3026e1244385821700520fdc467880f0ece09ac73a860513fd00a60408491166e2ce4634800b07162aac3f88f271ff61d7c1f980290705037e0f5808109220b8c10680df07ee02bc611891b1839037e29d8ced1842002c1c58e8f07da3bfc4b786d11e0a40ba054c085010e037c085854914021c2c10a80a8821715245008dd481bf37441488e368167021406f8549140202ca06fc087010a00cc063cde10e16251c6f0408782d202160428e21010e0214063813101be020408583ff19c9042e0068081106a0fdc1ff810a81bf021c04280c7026202040918d9919ca371410b81b70d2219d437c81eb01be04a2091c131001a12440918af703dd048e0068def0d221be4739800d0cea411c09e810502463182098c0331b6a04c42a4800d0066378c34880010e2a1d0462c90db0716398c39c867d0b0a0fb419f83431a2504c600680331bc6399434886750df2411c082812318b1031e04280870166031c6df410b817a347a063c54d1d32003404084911a3a08947388c6707163a3c1f680b11dfe218c3cd86d1098a072434b40b38066398204cc03303de0d9c16d88570dfe058c15780991d8502a61ff8d02810f38e4042c0b30152021c04283650b66152477585b30a92031c22a8a8503321a743228408818f367c0408ce281673694054c0a904ce372c059808701520214040826707fe33aa059c0a904ce3742054c087010a02a40068549021615241988e990a9200cc86d81a0815302146fe80a9213218fc0f983be8153002400d9098810f)))) (q (q (q (ReplayFast.packedGroup 6 0x20cc256847f1da9005600886870d5600043a686910e2a1bbc00a802503e63f3c741866f042204dc2a58547025e066c1ce832b00b200745ce8169175d00960088025002b1a1c35586910e2a005404581f31f9e3a0c1088137025e066c1ce8055097a016200ac5ad0612106c29e80151e76043a045ce5d00ab0e74000875f106a12441f683831022052a024ce3514ae2ef2012c02500021d043a6808b175e38b41a390c8804b38d42bb8bbc802300940088dbe804b00440128e4e806b120c1bc4025804a004471040258a9a004409080250092003401a801700aa19547f180010dde1c5447a866f07da07ac15f8e70806b00cc059854d0242059c01a805521b62f12024c09900220122012c0170132004471c8035018200342a6812100aa1a4400086830dde1c543ca87410d3e19bc0f880250d51026600880b31782153409080550c2e0054738407b87da0fdc0b740678f5a019c267406d80be2b92008c0111c0e004403680331c1e354401482c30c76000420f875f01da0e5424883bb070501b60088d9f194200a4259892b005214e45c98c2f1c2e053404c4011802236ac036803302a602cc1548d2f106a03e46d2406d83ba00cc0a980b3125601b4697807b0422027c0ec80a700063032053c54d11be170a04fc4910e2a1d747548e7b07ba107c1f680ed072a0e0c1c28f4e80db24ac0368d2f014e027c6de40a7925636da04fc92b00f608442a688df03d636ec5be8ac9181a2c24311878d0f621a2c41a863b080217dc369842707ae053c125406d939a01ea023c54709510046023806d1892011c036801080f7153444b8ea304ca05ea036c12103ba0152008c0470022390403680bf014e0a2c720806d001201ec04f85471fea392a04fc0b51c9501ee04f8491103e20d406683ed00f601fc0f582610c7e02ea05fcba503e6185c121815c80db01b465840a78c8632ca036c28b092224f4004806d014e027c063881f106a03341f6807f03d618fc84c8321021e3942053c2a31c95027e3218d0880db0a2c24880090b8207cc03680b11a0e031c31f90991c9901b6004831b117204dc0af810d111a1eea023c011013e011c0148017187a02fc01a80a700da00fa053c14117cd011e6228c37001a1954625808b0515008e1f6807f00fa03340538047061e008a04fc12102fa153405980552132027c0c080090b960efa0c0c017017f153404083fc813f048402a806d19fa048402a806d013e31d2036c4eb00d9027e00b854d1d320e2c090805506622d8c68c80bf07c6027a0bece2700220a2c1c580091c82124405785171d1d00460be83c50b7200cc0c58181002210447628a6914ea149c1f3879b092a20cc23f845e830305f40c58009006606042a3819d03320f44725856f1c9906760198e26833316e41e8838b001200cc7258e4d1962391468381f30c46023c3df86511749062e2a581818b72200400480330d221bbc38a86af1c9505f60198c4882ef124405741738ca61e2c4fb416f803238220b4cbb5177e0d140d7844302dd012609080491c01059e00b8e1482bb151c722415b846a02920a9c0171b3905267038cf510be35420a2c54d01f502b6227833880cb15340e581cf204d015e0328057015a36946488c0d00160e2c39c8425215104a617682f902fa0a940d4823103bd015e02b80ad01cb09b46d240ad80ca36fc186886b14b5015e6cf80651b7e2b24648839d00021a443a687b90df203946d2810b16fa051417e81051b7a365410b867500ae411c82b8999025204dc0d6833f086200c412580ac828b24e46db40e580ca36fc2dc8a75192201946df80010e9a0e742dc8db71332258420f8b7d1ffa0c441f3409387aa3e92032c06504da36fc6d9806501f210d2032cdb300ca024c671842d19220e746df804d0422178469740939922024c6de8233009a36fa049c42b03f61d247498e7b1a5d01966d98d9f00ca338c2168c91073a36fc43580e51b7a42646ca821501262662072c39d085a08640fd809382a61a22032cdb31b4a32441ce8d2f181a12445088dbd00ca36546df8a0f0b66107c8628db70d2a2df415180b11e860c6c0494065981a324403282370336027407280b116f904fe10c88a4826316cc862854b046e01941598ea304e60272091c42b0c75042e3a6874114ad041e2a38a90820b151c3ec40f987da0fdc0ce40f19da60162072c00300be1ea434340cf8006033a06ec4111e9d013e202804e81a31dbc33440cb868a032a067c3491d99032e3418ecd1d12107c1bb831480db15240958455046e219201fc03f125601541338e730bf2099c0ea80b3177604f482386f90afa2d5202ac0551bda01b402a854d007e39cc30b88df1cdd01b602a81d501662efa02ac03f1256015400286910dde0374065803f03aa02cc0368de901a207ac6f984b7019d037602a80050d221c54377854d019600fc0ea80330cde14e40f580e10b7e39ac29c84e3067e033e002814d0992029c26d40cb819e032c01f892b01a3015401f8017064a0344013849103e6324c0a6845b123614e437583ed0f1a0372068c1f300aa001400b8325048603c4000868b0d063d347418f851cfe2b7c5718ce90ede3b4434f826b029205141088213030e0a1c0c283ad004e027460f819b1cf620d4053805f07ea008c2308058819f032c02a803f1256001400b81d50166) (ReplayFast.packedGroup 6 0x4c00680110b76013414081e701d607ac0d280f28037006c01380590a96393202cc01b004e01840084027802205141118e728037006c2a68013001a0044090802700b2011e248886c8037006c009800d0022016c03586ff045e011c683405b8036004c008805b00ce341c11787c50269019e0088065028a09dc68e822f0aa608942d1859f01ea065202dc05b00c303ec727405b801a05140a382771ce1006e00d805b0a9a004402cc0591c9d016e00d805b002201840fc8d0680c3004434085f31a39016e00d801101f6393c009801101f60c340308d1d0b4608bc39a809c8037016c00d854d1c9d006e0338013002210bc006812100360034099808b0269011e2178046811704dc0b080f504be078a033c05b00260044006827700cd016e21780130022003402680478242006e10887dd004d004e00d8e2d003632ac045801b008e016c009800915fe0e745088c40808f004c00d801105023c7420780e3008d016e009801b00b62bfc16f8e3c80b700441408f1d01c642a200dc01300360024629800917a2004411181fd002216ec29c800918ca0a0402d8f1d081e1b0c5f28fb70711006e00d8013197200441118e6100630a0478e8d0f215210dc72f401b80260044111840f0036332c1408f1d10be31d200dc01b0a720264739401b87b60a042938f1d013242a42168d1a8027006c12c80130022051471c4013803624ac0088013000a00240188b4f0a9a02a2045c2230021006e045801b1c9d022e00d808b125638e2045c0110026006c71c801b1cc2006c7398031003614e427980110a9a09dc68e8067885e21b434386911e8a1e343d886ef094239ac5988bc11ce21234124862307e20d442fa40318a9a00442d1822f0aa6069404e889709e609ca00dc01b1c4e0514008401b80360044720812107b6152c018805985023c746834031804e00043b78e7b085e393200dc0110b76153422040158e821d3441240118022015c00a829f0061005600a8031001230ba00ac03104ba00540188009076e07f200ac01503fa00c200ac01100620054004800d01fa006c02c839d142212442074059a1323102023c39d105d005600880310012005429c9099081e3194629853907723e4402d83910d8604fc5f280b110fe08fa018c031199600440458031008e32ac0828cbf068a01641f685e680b316e41f3841f14f1011e0188ca10062332c0238031002a00442078cb900b2248c02c801907da32fc1a28fcb0e7a3a4c33f405980b2151c37f852f0422331c0f983f70d62019a02cccc7197e0fdc0f985570eca233a023c031011632aa018c09300b200c4008832509de38840828046812700c40458dfc80b300c4008808b002a103c19284ef1bfa011c157819b00021d3402c859b11aa33d2023d057068a385a018c09f0022022c00a8093052a00c402383d11cd500c634887150dde00c42a38105049900c634882950e2a1bbc1928e6703e63f3c357863f1cfe3a0c108852b030e04dc09781a5005a427423f859513f636bc257803081271a4438a86ef014e152c86d8092814f1a4438a86ef014e151c08280470d5e38ea053d0a9083e1a443d5850f1c7238dc7188e350b7207cc8208f92813f027c00a8011014e151c14a80531cad029e34886ef0e2a1abc05390db00021d341ce829500a6397c72b814b1f86058c19f8fd31a1d029e0298e5c813f022c00880b30022022c04f90db014d027e04f80b38a96029e000874d1c5a07ec71b409f8d221bbc38a80938d5e38d2045c08b0126328204cc00100b5024e04c808b00220c94277809320ad0266008808b073a103c29c8e212132383c7d78e1e81170264045853914b6332a04cc011011642a41ea814a8117026465c8011002a026449e8539081e12445508cbf19964264664842b07be1d9c3b48e7d0f621bd404f839b072e022c0f9862312360fd41f885f4813f0ca409c83828133004400a8099073a103c0a5833f1cc20ee429c90991cbe0a3411f8d0e81330154207408b8c86331a02dc74d01a1005600a84b300b5016602c8e0e80b7103c02d80151941016e00a801100b6022c000874d073a2e4c42d8dfc811729a4000874d073a2e4c4b0808b1c2a386c0fd854721b6388a045c5ad1e76385a02dc011002a016c0458001172602640858e0081330e744b080010e821d3452b81051bf5022e02d801500222e4c1ce89611c42385c2dc8f3a80b70054008805b00021dbc3a0808b013237e41a3808718550266000876f1c3a233c6fe408b972a2e3c4678b8a80b700547078011002a2e4c02d8011064a05240988e2080b700043a681fb0ebe0e74248883512c20e0c1f684811c3101660fd8e1e804b1a1433d4015802a00760028009169d0056207801519960054008801d004a016200ec01d00b32d6c6558049868e0c9c1be9056803b190c65c8cc70c7607cc31f842b2132332200ac01100021d343a08015003a01245e08a571c71012634886ef14d22f04738861708b6151c735401d803a0e745e0885d1c710076000874d003a067c184401d8d221c54377801d03e619bc2a38bc108b639aa00ec0551cc5005600886870d5600043a0874d0d221c5400a8025011601240f98fcf1d06084409b812f03360e74854832b11aa016402d841f003a03640e9408b8a1e107c8544025878a16e42088a6914b629d4805879b0a4e)) (q (ReplayFast.packedGroup 6 0x1a5461e405787ee037a01dc07f00f2250420e82bd01621fe430d4039803a14d4010896f03261f8c0188ddb026e030c799827f13fe066c09286f9052200d61698690805f002c042401d803a099c0178a5b0a82004a017c01d04ce004c00e803b00ae00d4014801d005e048401c803b071a0d6c11d8e1d185e387c5c98e1703d6193c2ff878f0b9900d600e802f007600d47034057803a00bc01d80351256381a021c415219500be2a081b9008600bc00e803b00520484495838d0fc607ac81181c113fe09ac0ed871518ca1a440018bbe805f00bc02180570242150401a838d03261f8c0f582070dfa05e410b81c1175231344ff848f0bfd015e021801d0a8200d4010896f0062030c13f838d0fc627fc0f581370336049437b871320623932021c01d0a82048401a8ef120fa15241c687e303d6081c0178179038227fc13581db0e2a1a446248003174900e62d6805b08360ba41274035806a00e400e8267002600ec70b8ca1185e00bc34a8b92806b00d400e8267002600be02b802f00b23da201ac039003a099c009812100ba00d46438cbf198e2d6c65c8bd10286033c0018f2d06921a642688421106a2b943ca83f509160a6201ac121003a099c009803900ba0e74021803518a6395c34a8bae808701d45b789611af900d61ce832500aa12441228a0f083e010c0358b63177a0e3438581bd047607ac108838f0c9e247c05183ed006a3da2035c39d06920cac0de8747070a2142021cbb50006316a017c54119160e340de83b900ee0c64038802e807716ec0364039803a099c009806b007206f400e802106da0cfc2a0896f0062030c13f832513ca00ea01cc01d04ce004c2a0896f004200c4061827f20fa0c947b4825507da0e141c6838f007227fc03b830b026e0e9c0d582cf05a2010c22e86f909e21d74754848707060e74643867f1971016e184856910ed010e09381250422066c16a403b80ae1f8c4ff80d713f204dc0cd82cf059204942ba80a4803b010c00e841100663da402d8e8d079201bc1bc803b0bbd01be00e841100863da453485410c41016e00e804308223da402b805985721f8a01dc411006600d425c8321063a14a401d8ec48087007425f80130086007453484110066048402b80dd071e3df402c805b01ee0de202cc04300b200745348033011600745348e731cd6347407f8e7080b3007429c836880870074009853306d210447f78a691c4201cc739401d803a274c00e80430a8225bc02b86610475010e730801d0a8201ac3f1838d03262cbc1e78f6907da319c6c48bc1000620d2018c18d02350076009801d1cc20c2419f8205083600c417382a31fde388468e8e4f1cd610b410a8acc80630c2419f8bc1199604ec0308c66803b39840188013003a010c7388e211782171468e40318062007400980439ce2332c68e80431c9e0e740fe8a4e80870c7c735813d148e39cc29c806e806300740098bc10276001468e86871cea41147398083081d00767308013024200742a8803100b62f0400286830dd2388422d8e70806300742a88121006202c407780430a9e11d4110834b05f22d640f084408063004c0448bc0803b0074735801300b22f0471086091ce10076735801300b2024c0188ccb1ce6007431540939256393a045ce0b1c92394c4598d0a80b7016c286836b0c6207345294089800a04ec6c488351ea61a1c1f681eb1cea3d3c03f81251e0a066c1624083892200147a988350d163c9c0f586d31e1a09ac1eb404386ba02c4021822680eb2fec0018b6e80db080c53681e680bb2cf443b805d038e2242035cf3f1bb6407c31940678066297a030c00300d900fe081803e80bb083426d402182d601d200cc31f0699005655580148027004c00c80110041006600c80111b29015e29c805c8033015c03380611b62190c6d081a300320fb441a8d2880cf36fc03083e30b06019c0148da501ca2df46db80f91019019e1f1853d0612106c46f8549021d018602b8dab1b7e0184145849102223692030cdbf002236ec29c81dd1b7a303403080291b3e2df410b800320e224ac04b406183ba36f42dd82811dae1a040f48af51d9e07fc1e6834d0f1e17fc5be405d8722105c19140218042364a02dc011016208fc18d837101cd01661dc8371047d00c62db90c4804f216c02f80f0803f121c1c1401380ae004a00dc0571b55004e0198daa8023004c02b8dab002600440a28dbe8027004c013801b002200c400f8cca8063006c064401f8c0e007c14080fb03d604b40794027802212fc009401b8022004c28380110026026c02d8027003634740188e391f4e107c044805880b7004c008850700b60044739801b8036013202dc027002600cc0088437073a26641d387490d7e016c02e8437010600cc008809b081e036c452896712be08442f78573143e259450d85db04c5016e01983a7086e020c0088ef90306103c72a80db114a259c4af82110bde287c4b289491246098a02cc00d0b7a08bc390817301ea0a3a018c011020e05d2013c013004e00cc72740278022004c118801f003703ec14080eb025a10ca009c01b0026009c65e40138022088c00d8e5f00363984008801b00b217ac009800d0061016602c801b1cc1016600d8011028a390200dc01b1996009e0088231004d006e00882230036009c739401b8036004c006862a804f) (ReplayFast.packedGroup 6 0x66142800b13fe0a140d38b230185002e13c877e8013002c025801b0022004c02a82810b760a2c60f8ef703ce002412b802d006637840c484911bd602bc6e88539003100b62dd8281192a37946ec803d1bc200b42a7844101963742016c2811dee16ec0f382570252018c0168ceb018623540c7911c807b217c0918ceb007a37b200dc0111709002e0058011170a099c5be400b802200fc00d82671bb214bc02a8ed70b76307c14585431bda002464a839d02463784069800b1ba10156133803a80a305540cb8f80809f16e402783e6807f1a040144017802a012c00b8e4f00a600546df800d00a200fc7304051802a36fc00680511ce601541fc8e7080ab3e0c2878487083e332c3ac838b18cd014600a8dbf00a2398417e8e6b003a0a5471c405180a2014e00e8e3880a300546df800d007f014c6654017802a005c00e8e391b7e003401f80bd0af239c2011c0230fe1012e13380128077040c008803b009602f430e8029170a01446e881dd1bdd014605e8deb006637841fb87991bca1b6c6f7404b9bde376402b8de1009637440288d4100aa325202bc03b0b66012c0698dd08097012c006803b05fa37941a2814b192900ee08180111b9600fc08180111bde37646f6803b19d6054402b8de100a20e0202bc3d10b7218740698dd1001a3e1201dc103002237b46f7803b1bc210ac64a90a900a3002460f404b9bc200340298c948077040c1e883c50b72187406986111ba20dec080850d170a02c441f856505f6307c1f6813707161c6201ac015002500c683887ed1d0500be37c86ef0276094c149402d84fa08b477b402b84fa08ac77b40258a76030c0cb8c02802b0054012853b0535009629d804a804300d408f4015803a00b400a82030042059401880250a52079c13d80aa804b080c018835512de047424c8ea716b2079c05c802b0a56019a010c203004a149c294853503ce079413a8b5904b62c64010809506bd0096101896f0072126401040158a7600b40148015003a04844b7803900760084106802503261f8c597802f039e14ac2df90230ae202b419d403b805a00a400a81210326274c3f18469165e00bc0e785bf204615c4095402d8a7600b41018108804300845ac40258a2a146c06b80248073081c132811c805b14ec084820d005a322c00a8038805b04240168015024208342df802f841a064c3f18b2f039e14b42b1806a805b00bc00a801d0242012c29385290a7e14d4028802d00ae05fc08c82e10d2600ec03e8b5901aa250474840578062059429a853f0a52149c02b82ed16b202e434982bd05820b340c2861502261164038837480af05940618239032200ec14e818480630bdc05b8b58805b14d429f85290a4e081c1048115022e00c40c2802d11ae1a4a018c55500620a0a028c0b100a201f402b84f508e6142c82c89f480a302c408a8117005a128c2aa8184809704240178015041a012a01ac035165d012e645803983262cbc6ed80358b522c7c28a8505205d00c61638f5e805f14ec084801d002a0b5c0f587e3026e3884343868d1cea1c4c02e4025883a27e2010c62d0961007e1a7836f0d4a021a00ac02100a214ec0108033002a381c00a801f004a00841cc80330242153c6248033005e1fc410a83ed1546341a012c021003e00541cc803318920e2c01282f4803f0054010801d033900560108015003e16e401984ef001630ba00fc015003a37f200ac0210b7200c401a801f197e00545e8401f873a002c62d81930e1607b4108821513ae016c5f2400b80160e2c555865f0ebe007a01ad07d006a085c017823c806b31940c9838b1bb60c9c5df40318062007471881930e1601641088215173a016c67e4031a0fa0a4400e8e36804b002c1a08675030e07ac025401580160052010cad1004200d4707402195a214ec01a8025004200a400e81590242064c3f184692046073c83f81c30b26196c1c983c9066e107c31d8d50804300a400e815912de008401880c304fe1f8c4ff813700d9009629d8035003a25bc3f1826500de00d401c8025185201ec3f84025806a00e44e9802480df04dc018816d0186056413f89ff00db066c5704039803a00d46fe40259c2e387461783450016009201ac03906b60754014801d0a76064c08f81eb0fc604dc1a080350df21c5402ec12506fe076a02bc0b1054e01f403c84c11d2100e602e805700721c34682403980ae017401c8c451c7e0074712800b0716064c3f1813712662e8c485805a80af017401c801d00ae01b403989d300dd01ce5ef808117e901be00587e3026e2b4c684817719a901b63868cf680af01b402b89d3032601bc62583f70e16082c108805b169501be1c5893303261c2c108805b1749015e6238057085101b600e8e2680bb01b402e801d00e601bc1d0870d17c101ce3868cf880db0174036806f0742314a037c05d0072395a036c05d00720074715853b03261bf461c82111952016c34a8b9880bb274c02e404b8016012c341406b84ca05e202ec05d003a1c2c10a8cfd18ea06ec029405d80720074090805d0a76064c3f1870b2002047c108821703d6016c0bc803503821c5486189fe80bb00e400e81210a76064c3f1870b023e08440f5805b2046073c0e0907f0b2627fc134863d04d61e9c0ed86190e221c5420f8e7d0d22266415b405b8162027425140599956))) (q (q (ReplayFast.packedGroup 5 0x91c1338ee91ce5003601a826700023472005c0490011000600580150026002c00b8009001e000400a82a904ce38e4710801f1cc200cc0068e4e803f002409d8267006215e42d88e708017002c6f7801f001600840048055183e3254140802b09ae023c0c78de5030a1a040cd8dd9073a009a00fc00b1b2a274c3f1813700160084004800f0002083c0048c1f1bd632541c5801f064e15e401e85b91bc100860008dd080170094008803913a64204142819300160082012c53b0021000601d85390002004401c800b850a074400581a713fd00060178045003a009401f83851bb235042488001192a1d7c01b402f803a00fc1c8838f007601046f0803f07220e3c01d8041008a009400480112102395c72087e3069204dc0174045807e0e441c7803b008200240018c53004a00240018c4917f6124400e8c1f007e00ec1c2853921323194215875917a101061bd843d009d00ee00e8def00224204012803f071e002400787e304760e342ee82a51ed205541bc82350ad5009629c8025003a37bc008908101c2019411d8193071a174c5974025803a00fc1c7803b004a010c6ca892b1ed208ec1c6804100ee0c142b2404385e60042012c03b007e0e441c7833f06b20314228804300220ed42a680ed09da0e34857815b0049010e60f8d9500121f8c09b8061192900ee0ee8539007e0e441c780330012040c008803b0c0201342dd82810d0207ac12881890c9e010c0628041067e37b42ec8de50f2637aa020c4511efa0cdc03b8878807f14e4191801d007e37bc0e28010807f0e1c00e83ed037a0024008828b1bc236542488005094d00f66ec8de500d23652017c00f18a6127c572402984ce002402f80171949009629d8050801b16f4074802e801300340128009002a37ba012c011032614ec0d88024801b00246c480090052347466580111bde004c01e8e4f073a05c473980530012003414a885f1cd60bf4730403d801200a468e80111bde004c019801d1cc238e4248800d10da15e473980bd1ce100a600480291c4200446f78025007a393c019801d1cc238e4633808d0af20e2c7388ffb13d6024419f81cc807b00246c48ccb002600f420f862718cd00f600480291c4200446f78025002600747a189f51c7208cc04d800d1ce6048c73040298022002400b8dee804b00245e0401b80aa3652004c01b007a002200dc009004a006c00a8b85032614ec4ff8ddb1806066c0d482c9059e013401483a71bb2016c64a80a11a82307c6f28ceb073a247446a83a1008201146e888930766256a012c01b0012005413c827f004a2e1201ec53b0071006e004801b005b055c3f1401b8012) (ReplayFast.packedGroup 3 0x2c727800f071a06f4021846d072221fa006c00b0066393c019800b000a00546ec40078012001c2bc400b80120034003800a801b00240068013000600440c9853b18ce400400c40138026003400ac011005a0062009c00d0026398471c8011050a064c5348539038a0e348408b1f165d004e00083811a390036009800d000a00041c08cea802700140048003183d00360028def000a374400283871bc1001600e800d002e002401a813b04ce001412390711ea608440f580131c7a3ba47004013801200d400286830d4e3d4c0f586870d42005c1338013186a00a40114013806a0024006813b1ea600140f590710422)) (q (ReplayFast.packedGroup 1 0x90a000c005001637640068de1000233ac003800906b6307c6f68003008e3502003c0051bde00340088e61001e38e400389d31ce1003e00880090002) (ReplayFast.packedGroup 0 0x38015000e002c00280091bb200046ca801b05021a0457a8de503d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28197 : (runProg 6 (evenMask 217) (s28197,get4 s28197 0) p28197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h53 h57 h69 h74 h85 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u37 Z2687 37) 49) 53)
  have u55 := (R u53 (R u49 (R u37 Z2693 37) 49) 53)
  have u61 := (R u53 (R u49 (R u37 Z2698 37) 49) 53)
  have good : Claims4 f s28197 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4770,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u74 Z1339 74),Z5681,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R Z2161 u10 10),(R (R (R Z6945 u61 61) u70 70) u77 77),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3029,(R Z7696 u61 61),Z3029,Z3029⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5045,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u85 Z1510 85),(R Z6079 u70 70),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2285 112),(R (R Z7072 u71 71) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5186,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),Z6546,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),Z7360,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3514⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5328,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R u53 (R u37 Z1885 37) 53),Z6808,(R u53 (R u37 Z1885 37) 53),(R u53 (R u37 Z1885 37) 53)⟩,⟨(R u118 Z2771 118),(R Z7477 u77 77),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3758⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4818,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1389,Z5745,Z1389,Z1389⟩,⟨Z2191,(R Z6968 u70 70),Z2191,Z2191⟩,⟨Z3052,(R (R (R Z7729 u55 55) u61 61) u119 119),Z3052,Z3052⟩⟩,⟨⟨(R Z561 u73 73),Z5072,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1556 96),(R (R (R Z6153 u55 55) u71 71) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z7124 u55 55) u71 71) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3352⟩,⟨⟨Z936,Z5220,Z936,Z936⟩,⟨(R (R Z1762 u66 66) u97 97),Z6646,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),(R Z7397 u61 61),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3572⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5378,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R Z2002 u55 55),(R Z6847 u61 61),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2865 u55 55),Z7522,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3830⟩⟩,⟨⟨⟨Z264,Z4881,Z264,Z264⟩,⟨Z1411,(R Z5954 u70 70),Z1411,Z1411⟩,⟨Z2224,(R Z6999 u70 70),Z2224,Z2224⟩,⟨Z3141,(R (R Z7778 u55 55) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z628,Z5116,Z628,Z628⟩,⟨(R u96 Z1599 96),Z6366,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),(R Z7160 u71 71),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3428⟩,⟨⟨Z998,Z5260,Z998,Z998⟩,⟨Z1819,(R Z6715 u70 70),Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R (R (R Z7419 u55 55) u77 77) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩,⟨⟨(R u96 Z1232 96),Z5407,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),(R (R (R Z6880 u55 55) u61 61) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,Z7564,Z2946,Z2946⟩,Z3863⟩⟩,⟨⟨⟨Z359,Z4926,Z359,Z359⟩,⟨(R u96 Z1451 96),(R Z6028 u61 61),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2241,(R (R Z7026 u61 61) u70 70),Z2241,Z2241⟩,⟨Z3207,(R (R (R Z7829 u55 55) u61 61) u119 119),Z3207,Z3207⟩⟩,⟨⟨Z738,Z5152,Z738,Z738⟩,⟨(R u32 Z1633 32),Z6426,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),Z7310,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3458⟩,⟨⟨Z1024,Z5287,Z1024,Z1024⟩,⟨Z1851,Z6769,Z1851,Z1851⟩,⟨Z2660,(R Z7450 u77 77),Z2660,Z2660⟩,Z3675⟩,⟨⟨Z1284,Z5522,Z1284,Z1284⟩,⟨Z2110,(R Z6925 u70 70),Z2110,Z2110⟩,⟨Z2994,(R (R Z7614 u55 55) u119 119),Z2994,Z2994⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4776,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u74 Z1350 74),Z5690,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2167,(R Z6952 u70 70),Z2167,Z2167⟩,⟨Z3033,Z7702,Z3033,Z3033⟩⟩,⟨⟨Z522,Z5060,Z522,Z522⟩,⟨(R u32 Z1522 32),(R Z6091 u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u37 Z2300 37),(R (R Z7079 u71 71) u77 77),(R u37 Z2300 37),(R u37 Z2300 37)⟩,Z3320⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5196,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),(R Z6568 u61 61),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z7367,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3534⟩,⟨⟨Z1107,Z5339,Z1107,Z1107⟩,⟨(R u37 Z1929 37),(R Z6817 u61 61),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R u118 Z2776 118),(R (R (R (R Z7485 u55 55) u61 61) u77 77) u119 119),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3762⟩⟩,⟨⟨⟨Z185,Z4839,Z185,Z185⟩,⟨Z1397,Z5777,Z1397,Z1397⟩,⟨Z2202,(R Z6983 u70 70),Z2202,Z2202⟩,⟨Z3077,Z7739,Z3077,Z3077⟩⟩,⟨⟨(R Z586 u10 10),Z5081,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1561 96),(R (R Z6278 u55 55) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),(R Z7130 u71 71),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3375⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5230,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6660 u55 55) u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2508 113),(R Z7402 u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩,⟨⟨(R (R Z1199 u71 71) u119 119),Z5390,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),Z6854,(R (R (R Z2027 u71 71) u101 101) u119 119),(R (R (R Z2027 u71 71) u101 101) u119 119)⟩,⟨(R Z2891 u119 119),Z7533,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3847⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4892,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1419 32),Z5974,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,(R (R (R Z7005 u55 55) u70 70) u119 119),Z2229,Z2229⟩,⟨(R Z3155 u117 117),(R Z7786 u61 61),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5133,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),(R (R Z6385 u55 55) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,(R (R (R Z7168 u55 55) u71 71) u119 119),Z2401,Z2401⟩,Z3434⟩,⟨⟨Z1003,Z5264,Z1003,Z1003⟩,⟨Z1828,(R Z6721 u70 70),Z1828,Z1828⟩,⟨(R u113 Z2615 113),(R Z7434 u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3647⟩,⟨⟨(R u96 Z1241 96),Z5415,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),(R (R Z6887 u70 70) u71 71),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,Z7581,Z2965,Z2965⟩,Z3873⟩⟩,⟨⟨⟨Z378,Z4932,Z378,Z378⟩,⟨(R u96 Z1458 96),(R Z6048 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R Z7034 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3250,(R (R Z7838 u55 55) u119 119),Z3250,Z3250⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5167,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1640 32),(R Z6446 u61 61),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2434 112),Z7326,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3488⟩,⟨⟨Z1029,Z5292,Z1029,Z1029⟩,⟨Z1856,(R Z6782 u77 77),Z1856,Z1856⟩,⟨Z2664,(R Z7455 u77 77),Z2664,Z2664⟩,Z3701⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5549,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6930 u70 70),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2998,(R Z7622 u61 61),Z2998,Z2998⟩,Z4739⟩⟩⟩,⟨⟨⟨⟨Z152,Z4783,Z152,Z152⟩,⟨Z1360,Z5699,Z1360,Z1360⟩,⟨(R u74 Z2171 74),(R Z6957 u70 70),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3044,Z7715,Z3044,Z3044⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5064,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),(R (R Z6110 u71 71) u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u37 Z2313 37),(R (R (R Z7091 u55 55) u71 71) u119 119),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3326⟩,⟨⟨Z920,Z5201,Z920,Z920⟩,⟨Z1727,(R (R Z6586 u55 55) u119 119),Z1727,Z1727⟩,⟨(R u112 Z2476 112),Z7380,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3555⟩,⟨⟨(R u85 Z1126 85),Z5356,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u118 Z1967 118),Z6833,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7492,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4860,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1401,Z5841,Z1401,Z1401⟩,⟨Z2206,(R Z6989 u70 70),Z2206,Z2206⟩,⟨Z3092,(R (R Z7755 u55 55) u119 119),Z3092,Z3092⟩⟩,⟨⟨(R u74 Z593 74),Z5087,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1575 32),(R Z6294 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z7141 u55 55) u71 71) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3393⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5242,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1796,(R (R (R Z6697 u55 55) u61 61) u119 119),Z1796,Z1796⟩,⟨(R u113 Z2550 113),(R Z7408 u77 77),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3617⟩,⟨⟨(R u32 Z1210 32),Z5396,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),Z6866,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2928 113),(R Z7538 u61 61),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3852⟩⟩,⟨⟨⟨Z310,Z4904,Z310,Z310⟩,⟨(R u32 Z1430 32),Z5994,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2233,(R Z7016 u70 70),Z2233,Z2233⟩,⟨(R (R Z3179 u54 54) u61 61),Z7794,(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z680,Z5139,Z680,Z680⟩,⟨(R u96 Z1607 96),(R Z6399 u61 61),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),(R Z7296 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3443⟩,⟨⟨Z1014,Z5269,Z1014,Z1014⟩,⟨Z1837,(R Z6728 u70 70),Z1837,Z1837⟩,⟨Z2628,(R (R (R Z7440 u55 55) u77 77) u119 119),Z2628,Z2628⟩,Z3656⟩,⟨⟨(R u96 Z1247 96),Z5452,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),(R (R (R (R Z6897 u55 55) u70 70) u71 71) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7593 u55 55) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z4947,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R (R Z1488 u21 21) u61 61),(R Z6058 u70 70),(R (R Z1488 u21 21) u61 61),(R (R Z1488 u21 21) u61 61)⟩,⟨(R u48 Z2261 48),(R Z7061 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3262 u119 119),(R (R (R Z7850 u55 55) u61 61) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z777,Z5173,Z777,Z777⟩,⟨(R u96 Z1645 96),Z6506,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2453,Z7343,Z2453,Z2453⟩,Z3496⟩,⟨⟨Z1036,Z5301,Z1036,Z1036⟩,⟨Z1860,(R Z6790 u77 77),Z1860,Z1860⟩,⟨Z2673,(R (R Z7460 u61 61) u77 77),Z2673,Z2673⟩,Z3707⟩,⟨⟨Z1312,Z5570,Z1312,Z1312⟩,⟨Z2139,(R (R Z6935 u70 70) u77 77),Z2139,Z2139⟩,⟨Z3009,Z7630,Z3009,Z3009⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨Z158,Z4794,Z158,Z158⟩,⟨Z1376,Z5727,Z1376,Z1376⟩,⟨(R u74 Z2181 74),(R Z6962 u70 70),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3048,Z7721,Z3048,Z3048⟩⟩,⟨⟨Z548,Z5068,Z548,Z548⟩,⟨(R u96 Z1546 96),(R Z6130 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2344 u77 77),(R (R Z7106 u61 61) u71 71),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3335⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5206,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1749,(R Z6599 u61 61),Z1749,Z1749⟩,⟨(R u112 Z2480 112),(R (R Z7392 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3563⟩,⟨⟨(R u118 Z1139 118),Z5362,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u37 Z1981 37),Z6841,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7500 u61 61),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3823⟩⟩,⟨⟨⟨Z260,Z4866,Z260,Z260⟩,⟨Z1407,Z5871,Z1407,Z1407⟩,⟨Z2214,(R Z6994 u70 70),Z2214,Z2214⟩,⟨Z3104,(R (R (R Z7765 u55 55) u61 61) u119 119),Z3104,Z3104⟩⟩,⟨⟨(R u74 Z606 74),Z5104,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1579 32),(R (R (R Z6336 u55 55) u77 77) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7154 u55 55) u71 71) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3399⟩,⟨⟨Z991,Z5252,Z991,Z991⟩,⟨(R (R Z1814 u67 67) u97 97),Z6703,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7413 u77 77),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3632⟩,⟨⟨(R u32 Z1218 32),Z5401,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z6872,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),Z7554,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3857⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4915,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),(R (R Z6014 u55 55) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2237,(R (R Z7021 u61 61) u70 70),Z2237,Z2237⟩,⟨(R u118 Z3189 118),Z7820,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z724,Z5144,Z724,Z724⟩,⟨(R u32 Z1628 32),Z6414,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),(R Z7301 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3452⟩,⟨⟨Z1018,Z5275,Z1018,Z1018⟩,⟨Z1846,(R Z6739 u71 71),Z1846,Z1846⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7444 u77 77),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3663⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5486,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6919 u70 70),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2986,(R (R Z7601 u55 55) u119 119),Z2986,Z2986⟩,Z3881⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4994,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u85 Z1501 85),(R Z6074 u70 70),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2275 112),(R Z7066 u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5182,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),(R (R Z6520 u55 55) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),Z7355,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3505⟩,⟨⟨Z1040,Z5306,Z1040,Z1040⟩,⟨Z1869,Z6796,Z1869,Z1869⟩,⟨Z2677,(R Z7472 u77 77),Z2677,Z2677⟩,Z3713⟩,⟨⟨(R Z1330 u10 10),Z5613,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2150,(R (R Z6940 u70 70) u77 77),Z2150,Z2150⟩,⟨(R (R Z3023 u51 51) u57 57),Z7690,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u74 Z1341 74),Z5685,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2162 u10 10),(R Z6946 u70 70),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3030,Z7698,Z3030,Z3030⟩⟩,⟨⟨Z512,Z5052,Z512,Z512⟩,⟨(R Z1515 u77 77),(R (R (R Z6086 u55 55) u70 70) u119 119),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2286 112),(R (R Z7075 u71 71) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3317⟩,⟨⟨Z883,Z5188,Z883,Z883⟩,⟨(R u96 Z1654 96),(R (R Z6554 u55 55) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2468 48),(R Z7361 u61 61),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3515⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5330,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z6811,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨(R u118 Z2773 118),(R (R Z7478 u61 61) u77 77),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3759⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4822,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1390,Z5746,Z1390,Z1390⟩,⟨Z2197,(R Z6969 u70 70),Z2197,Z2197⟩,⟨Z3054,(R Z7732 u61 61),Z3054,Z3054⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5076,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1557 96),(R (R (R Z6156 u55 55) u71 71) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R Z7126 u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3357⟩,⟨⟨Z941,Z5224,Z941,Z941⟩,⟨(R (R Z1763 u66 66) u97 97),Z6648,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2485 112),(R Z7398 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3591⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5379,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6849,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R Z2866 u54 54),Z7525,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3831⟩⟩,⟨⟨⟨Z265,Z4882,Z265,Z265⟩,⟨Z1412,(R Z5955 u70 70),Z1412,Z1412⟩,⟨Z2225,(R (R Z7000 u61 61) u70 70),Z2225,Z2225⟩,⟨Z3147,Z7779,Z3147,Z3147⟩⟩,⟨⟨Z634,Z5122,Z634,Z634⟩,⟨(R u96 Z1600 96),Z6374,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),(R Z7161 u71 71),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3430⟩,⟨⟨Z999,Z5261,Z999,Z999⟩,⟨Z1820,(R Z6717 u70 70),Z1820,Z1820⟩,⟨(R u113 Z2603 113),(R Z7420 u77 77),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3642⟩,⟨⟨(R u96 Z1235 96),Z5409,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z6881,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,(R Z7565 u61 61),Z2958,Z2958⟩,Z3864⟩⟩,⟨⟨⟨Z365,Z4927,Z365,Z365⟩,⟨(R u96 Z1452 96),(R (R Z6030 u70 70) u71 71),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,(R (R (R Z7031 u55 55) u70 70) u119 119),Z2242,Z2242⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7831 u61 61),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z739,Z5155,Z739,Z739⟩,⟨(R u32 Z1636 32),Z6427,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),(R (R Z7316 u55 55) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3460⟩,⟨⟨Z1025,Z5288,Z1025,Z1025⟩,⟨Z1852,(R (R Z6775 u55 55) u119 119),Z1852,Z1852⟩,⟨Z2661,(R Z7451 u77 77),Z2661,Z2661⟩,Z3680⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5537,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2130 u97 97),(R Z6926 u70 70),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2995,(R Z7617 u61 61),Z2995,Z2995⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4778,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u74 Z1352 74),Z5691,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2168,(R Z6953 u70 70),Z2168,Z2168⟩,⟨Z3034,(R Z7704 u61 61),Z3034,Z3034⟩⟩,⟨⟨Z531,Z5061,Z531,Z531⟩,⟨(R u32 Z1523 32),(R Z6094 u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2302,(R Z7082 u71 71),Z2302,Z2302⟩,Z3321⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5197,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z6574,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),(R Z7369 u61 61),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3536⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5342,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u37 Z1931 37),Z6829,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u118 Z2777 118),(R Z7486 u77 77),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3763⟩⟩,⟨⟨⟨Z187,Z4843,Z187,Z187⟩,⟨Z1398,Z5784,Z1398,Z1398⟩,⟨Z2203,(R Z6985 u70 70),Z2203,Z2203⟩,⟨Z3078,Z7748,Z3078,Z3078⟩⟩,⟨⟨(R Z588 u10 10),Z5083,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1572,(R (R Z6280 u55 55) u119 119),Z1572,Z1572⟩,⟨(R u48 Z2360 48),(R (R (R Z7133 u55 55) u71 71) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3384⟩,⟨⟨Z967,Z5231,Z967,Z967⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6672 u61 61),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2512 113),(R Z7404 u77 77),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3614⟩,⟨⟨Z1201,Z5391,Z1201,Z1201⟩,⟨(R (R Z2028 u71 71) u119 119),(R Z6855 u61 61),(R (R Z2028 u71 71) u119 119),(R (R Z2028 u71 71) u119 119)⟩,⟨(R u113 Z2921 113),(R (R Z7535 u55 55) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3848⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4893,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1424 32),Z5978,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2230,(R Z7006 u70 70),Z2230,Z2230⟩,⟨(R Z3156 u117 117),(R (R Z7791 u55 55) u119 119),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5134,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),(R (R Z6388 u55 55) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),(R (R (R (R Z7169 u55 55) u61 61) u71 71) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3436⟩,⟨⟨Z1004,Z5265,Z1004,Z1004⟩,⟨Z1830,(R Z6722 u70 70),Z1830,Z1830⟩,⟨(R u113 Z2616 113),(R Z7435 u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3649⟩,⟨⟨(R u96 Z1242 96),Z5417,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R (R Z6891 u70 70) u71 71),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7584 u55 55) u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3874⟩⟩,⟨⟨⟨Z379,Z4940,Z379,Z379⟩,⟨Z1466,(R Z6049 u70 70),Z1466,Z1466⟩,⟨(R u48 Z2253 48),(R (R Z7035 u61 61) u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3258 u119 119),(R (R (R Z7839 u55 55) u61 61) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5168,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1642 32),Z6498,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),(R (R Z7328 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3489⟩,⟨⟨Z1030,Z5293,Z1030,Z1030⟩,⟨Z1857,(R Z6786 u77 77),Z1857,Z1857⟩,⟨Z2670,(R (R (R Z7457 u55 55) u77 77) u119 119),Z2670,Z2670⟩,Z3703⟩,⟨⟨Z1307,Z5562,Z1307,Z1307⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6931 u61 61) u70 70),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2999,(R (R Z7627 u55 55) u119 119),Z2999,Z2999⟩,Z4740⟩⟩⟩,⟨⟨⟨⟨Z154,Z4788,Z154,Z154⟩,⟨Z1373,Z5703,Z1373,Z1373⟩,⟨(R u74 Z2172 74),(R (R Z6958 u61 61) u70 70),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3045,Z7716,Z3045,Z3045⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5065,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),(R Z6114 u71 71),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,(R Z7101 u71 71),Z2327,Z2327⟩,Z3327⟩,⟨⟨Z922,Z5202,Z922,Z922⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6587 u55 55) u119 119),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R Z7382 u61 61),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3559⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5357,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R Z6835 u55 55) u119 119),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7494,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3797⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4862,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1402,Z5842,Z1402,Z1402⟩,⟨Z2207,(R Z6990 u70 70),Z2207,Z2207⟩,⟨Z3099,Z7756,Z3099,Z3099⟩⟩,⟨⟨(R u74 Z594 74),Z5091,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1576 32),(R Z6298 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2364 48),(R Z7142 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3394⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5247,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1799,(R (R (R Z6698 u55 55) u61 61) u119 119),Z1799,Z1799⟩,⟨(R u113 Z2551 113),(R Z7409 u77 77),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3618⟩,⟨⟨(R u32 Z1212 32),Z5397,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),(R Z6868 u61 61),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2930 113),(R (R Z7548 u55 55) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3854⟩⟩,⟨⟨⟨Z320,Z4905,Z320,Z320⟩,⟨(R u32 Z1431 32),Z6002,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2234,(R (R (R Z7018 u55 55) u70 70) u119 119),Z2234,Z2234⟩,⟨(R (R Z3180 u54 54) u61 61),(R Z7795 u61 61),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨(R Z697 u10 10),Z5140,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1608 96),(R Z6400 u61 61),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),(R Z7297 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3445⟩,⟨⟨Z1015,Z5271,Z1015,Z1015⟩,⟨Z1843,(R Z6729 u70 70),Z1843,Z1843⟩,⟨Z2646,(R Z7441 u77 77),Z2646,Z2646⟩,Z3658⟩,⟨⟨Z1250,Z5459,Z1250,Z1250⟩,⟨(R u112 Z2076 112),(R (R Z6898 u70 70) u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2979,Z7595,Z2979,Z2979⟩,Z3878⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4948,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1490 u21 21) u61 61),(R Z6065 u70 70),(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R u112 Z2269 112),(R Z7062 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7851 u55 55) u61 61) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5174,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),Z6507,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),Z7346,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3498⟩,⟨⟨Z1037,Z5303,Z1037,Z1037⟩,⟨Z1863,(R Z6791 u77 77),Z1863,Z1863⟩,⟨Z2674,(R Z7468 u77 77),Z2674,Z2674⟩,Z3708⟩,⟨⟨Z1316,Z5582,Z1316,Z1316⟩,⟨Z2141,(R (R Z6936 u70 70) u77 77),Z2141,Z2141⟩,⟨Z3018,(R Z7631 u61 61),Z3018,Z3018⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨Z159,Z4795,Z159,Z159⟩,⟨Z1380,Z5733,Z1380,Z1380⟩,⟨(R u74 Z2182 74),(R Z6964 u70 70),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3049,(R Z7722 u61 61),Z3049,Z3049⟩⟩,⟨⟨Z557,Z5069,Z557,Z557⟩,⟨(R u96 Z1547 96),(R Z6134 u71 71),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7119 u71 71),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3337⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5211,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1759 u97 97),(R (R Z6638 u55 55) u119 119),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z7393 u55 55) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3564⟩,⟨⟨Z1148,Z5368,Z1148,Z1148⟩,⟨(R u37 Z1988 37),Z6842,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2840,Z7512,Z2840,Z2840⟩,Z3826⟩⟩,⟨⟨⟨Z261,Z4876,Z261,Z261⟩,⟨Z1408,(R Z5879 u70 70),Z1408,Z1408⟩,⟨Z2217,(R Z6995 u70 70),Z2217,Z2217⟩,⟨Z3132,(R Z7767 u61 61),Z3132,Z3132⟩⟩,⟨⟨Z616,Z5108,Z616,Z616⟩,⟨(R u32 Z1580 32),(R (R Z6346 u61 61) u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),(R Z7155 u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3424⟩,⟨⟨Z992,Z5253,Z992,Z992⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6708 u61 61),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7414 u77 77),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3633⟩,⟨⟨(R u32 Z1219 32),Z5402,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R Z6873 u61 61),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2937 113),(R (R Z7561 u55 55) u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4916,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),Z6018,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2238,(R (R (R Z7023 u55 55) u70 70) u119 119),Z2238,Z2238⟩,⟨(R u118 Z3192 118),(R Z7822 u61 61),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z735,Z5145,Z735,Z735⟩,⟨(R u32 Z1629 32),Z6422,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z7303 u55 55) u77 77) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3454⟩,⟨⟨Z1019,Z5277,Z1019,Z1019⟩,⟨Z1847,(R (R (R Z6744 u55 55) u71 71) u119 119),Z1847,Z1847⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7446 u77 77),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3665⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5488,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6921 u70 70),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2988,Z7602,Z2988,Z2988⟩,Z3882⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5007,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u85 Z1503 85),(R Z6076 u70 70),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2279 112),(R (R Z7068 u71 71) u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5183,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),(R Z6532 u61 61),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),Z7356,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3506⟩,⟨⟨Z1041,Z5308,Z1041,Z1041⟩,⟨Z1870,Z6799,Z1870,Z1870⟩,⟨Z2678,(R (R Z7473 u61 61) u77 77),Z2678,Z2678⟩,Z3715⟩,⟨⟨(R Z1333 u10 10),Z5614,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2153,(R (R (R (R Z6942 u55 55) u70 70) u77 77) u119 119),Z2153,Z2153⟩,⟨(R (R Z3025 u51 51) u57 57),Z7691,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4774,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u74 Z1343 74),Z5687,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2164,(R Z6949 u70 70),Z2164,Z2164⟩,⟨Z3031,Z7699,Z3031,Z3031⟩⟩,⟨⟨Z518,Z5057,Z518,Z518⟩,⟨(R u32 Z1520 32),(R (R (R Z6088 u55 55) u70 70) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R (R Z7076 u71 71) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3318⟩,⟨⟨Z894,Z5192,Z894,Z894⟩,⟨(R u96 Z1655 96),(R (R Z6556 u55 55) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),Z7363,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3528⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5333,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1924,(R (R Z6814 u55 55) u119 119),Z1924,Z1924⟩,⟨(R u118 Z2774 118),(R (R (R Z7483 u55 55) u77 77) u119 119),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3760⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4823,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1394,Z5766,Z1394,Z1394⟩,⟨Z2199,(R (R Z6970 u61 61) u70 70),Z2199,Z2199⟩,⟨Z3060,Z7734,Z3060,Z3060⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5077,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1558 96),(R Z6162 u71 71),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R (R Z7127 u61 61) u71 71),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3359⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5225,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,(R Z6650 u61 61),Z1765,Z1765⟩,⟨(R u112 Z2487 112),(R Z7400 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3594⟩,⟨⟨(R u85 Z1175 85),Z5380,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R Z6852 u55 55) u119 119),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R u118 Z2878 118),(R (R Z7527 u55 55) u119 119),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3832⟩⟩,⟨⟨⟨Z266,Z4885,Z266,Z266⟩,⟨(R u32 Z1414 32),(R Z5958 u71 71),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,(R Z7002 u70 70),Z2226,Z2226⟩,⟨(R Z3152 u117 117),(R (R Z7783 u55 55) u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5127,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z6376,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),(R (R Z7162 u61 61) u71 71),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3432⟩,⟨⟨Z1001,Z5262,Z1001,Z1001⟩,⟨Z1821,(R Z6718 u70 70),Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R Z7421 u77 77),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3644⟩,⟨⟨(R u96 Z1236 96),Z5413,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),(R Z6882 u61 61),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,(R Z7566 u61 61),Z2959,Z2959⟩,Z3866⟩⟩,⟨⟨⟨Z372,Z4929,Z372,Z372⟩,⟨(R u96 Z1456 96),(R (R Z6042 u70 70) u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z7032 u55 55) u70 70) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3236 u55 55),(R Z7832 u61 61),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z740,Z5160,Z740,Z740⟩,⟨(R u32 Z1638 32),(R (R Z6434 u55 55) u119 119),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),(R Z7319 u61 61),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3465⟩,⟨⟨Z1027,Z5289,Z1027,Z1027⟩,⟨Z1853,(R Z6779 u77 77),Z1853,Z1853⟩,⟨Z2662,(R (R Z7452 u61 61) u77 77),Z2662,Z2662⟩,Z3697⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5543,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z6928 u55 55) u70 70) u119 119),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2996,(R (R Z7619 u55 55) u119 119),Z2996,Z2996⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4779,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u74 Z1353 74),Z5692,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2169 74),(R (R (R Z6955 u55 55) u70 70) u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3035,Z7712,Z3035,Z3035⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5062,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),(R (R Z6098 u61 61) u70 70),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u37 Z2306 37),(R Z7085 u71 71),(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3323⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5198,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1712,Z6575,Z1712,Z1712⟩,⟨(R u112 Z2474 112),Z7377,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3540⟩,⟨⟨(R u85 Z1122 85),Z5349,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1950 u54 54),Z6830,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2778 118),(R (R Z7487 u61 61) u77 77),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4847,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1399,Z5819,Z1399,Z1399⟩,⟨Z2204,(R Z6986 u70 70),Z2204,Z2204⟩,⟨Z3080,(R (R Z7750 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨Z590,Z5085,Z590,Z590⟩,⟨(R u32 Z1573 32),Z6288,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),(R Z7138 u71 71),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3385⟩,⟨⟨Z980,Z5232,Z980,Z980⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6692 u55 55) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7405 u77 77),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3615⟩,⟨⟨(R u32 Z1206 32),Z5393,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2029 u71 71) u101 101) u119 119),Z6863,(R (R (R Z2029 u71 71) u101 101) u119 119),(R (R (R Z2029 u71 71) u101 101) u119 119)⟩,⟨(R u113 Z2924 113),Z7536,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3849⟩⟩,⟨⟨⟨Z308,Z4899,Z308,Z308⟩,⟨(R u32 Z1425 32),Z5986,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2231,(R Z7007 u70 70),Z2231,Z2231⟩,⟨(R Z3157 u117 117),(R (R Z7792 u55 55) u119 119),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z671,Z5136,Z671,Z671⟩,⟨(R u96 Z1605 96),Z6390,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R Z7293 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3437⟩,⟨⟨Z1005,Z5266,Z1005,Z1005⟩,⟨Z1832,(R Z6725 u70 70),Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R Z7437 u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3651⟩,⟨⟨(R u96 Z1244 96),Z5425,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),(R (R Z6892 u70 70) u71 71),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7587 u61 61),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3875⟩⟩,⟨⟨⟨Z398,Z4941,Z398,Z398⟩,⟨Z1472,(R Z6050 u70 70),Z1472,Z1472⟩,⟨(R u48 Z2255 48),(R Z7057 u71 71),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3260,Z7840,Z3260,Z3260⟩⟩,⟨⟨(R Z773 u77 77),Z5170,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1643 96),Z6499,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),Z7329,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3493⟩,⟨⟨Z1031,Z5294,Z1031,Z1031⟩,⟨Z1858,(R Z6787 u77 77),Z1858,Z1858⟩,⟨Z2671,(R Z7458 u77 77),Z2671,Z2671⟩,Z3704⟩,⟨⟨Z1309,Z5564,Z1309,Z1309⟩,⟨Z2136,(R (R Z6932 u70 70) u77 77),Z2136,Z2136⟩,⟨Z3005,(R (R Z7628 u55 55) u119 119),Z3005,Z3005⟩,Z4743⟩⟩⟩,⟨⟨⟨⟨Z156,Z4789,Z156,Z156⟩,⟨Z1374,Z5712,Z1374,Z1374⟩,⟨(R u74 Z2177 74),(R Z6960 u70 70),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3046,(R Z7717 u61 61),Z3046,Z3046⟩⟩,⟨⟨Z544,Z5066,Z544,Z544⟩,⟨(R u32 Z1534 32),(R Z6118 u71 71),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,(R (R (R Z7103 u55 55) u71 71) u119 119),Z2333,Z2333⟩,Z3328⟩,⟨⟨Z924,Z5203,Z924,Z924⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6588 u55 55) u119 119),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R (R Z7384 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3560⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5359,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1977,Z6836,Z1977,Z1977⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z7497 u55 55) u119 119),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3799⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4863,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1403,Z5848,Z1403,Z1403⟩,⟨Z2208,(R (R Z6991 u61 61) u70 70),Z2208,Z2208⟩,⟨Z3101,(R (R Z7763 u55 55) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R u74 Z595 74),Z5097,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1577 32),(R Z6314 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),(R Z7143 u71 71),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3395⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5248,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R Z1812 u97 97),(R (R (R Z6700 u55 55) u61 61) u119 119),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2552 113),(R (R Z7410 u61 61) u77 77),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3619⟩,⟨⟨(R u32 Z1215 32),Z5399,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),(R (R Z6870 u55 55) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),(R Z7551 u61 61),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3855⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4909,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),Z6004,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2235,(R Z7019 u70 70),Z2235,Z2235⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7796 u61 61),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R u74 Z716 74),Z5141,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1624,Z6408,Z1624,Z1624⟩,⟨(R u48 Z2408 48),(R Z7298 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3446⟩,⟨⟨Z1016,Z5272,Z1016,Z1016⟩,⟨Z1844,(R (R Z6730 u61 61) u70 70),Z1844,Z1844⟩,⟨Z2647,(R Z7442 u77 77),Z2647,Z2647⟩,Z3660⟩,⟨⟨Z1254,Z5481,Z1254,Z1254⟩,⟨Z2083,(R (R Z6899 u70 70) u71 71),Z2083,Z2083⟩,⟨Z2984,(R Z7596 u61 61),Z2984,Z2984⟩,Z3879⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4950,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1497 85),(R Z6066 u70 70),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2273 112),(R (R (R Z7064 u55 55) u71 71) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5178,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),Z6508,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R (R Z7349 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3500⟩,⟨⟨Z1038,Z5304,Z1038,Z1038⟩,⟨Z1865,Z6793,Z1865,Z1865⟩,⟨Z2675,(R (R (R Z7470 u55 55) u77 77) u119 119),Z2675,Z2675⟩,Z3710⟩,⟨⟨Z1322,Z5588,Z1322,Z1322⟩,⟨Z2142,(R (R Z6937 u70 70) u77 77),Z2142,Z2142⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7632 u61 61),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4752⟩⟩⟩,⟨⟨⟨⟨Z160,Z4796,Z160,Z160⟩,⟨Z1381,Z5743,Z1381,Z1381⟩,⟨Z2183,(R Z6965 u70 70),Z2183,Z2183⟩,⟨Z3050,(R (R Z7727 u55 55) u119 119),Z3050,Z3050⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5070,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),(R Z6135 u71 71),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7121 u71 71),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3339⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5214,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6640 u55 55) u119 119),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),(R (R (R Z7394 u55 55) u61 61) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3568⟩,⟨⟨Z1154,Z5374,Z1154,Z1154⟩,⟨(R u37 Z1990 37),(R (R Z6844 u55 55) u119 119),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R (R Z2861 u54 54) u55 55),Z7515,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩,Z3827⟩⟩,⟨⟨⟨Z262,Z4879,Z262,Z262⟩,⟨Z1409,Z5943,Z1409,Z1409⟩,⟨Z2219,(R (R (R Z6997 u55 55) u70 70) u119 119),Z2219,Z2219⟩,⟨Z3135,(R Z7768 u61 61),Z3135,Z3135⟩⟩,⟨⟨Z621,Z5110,Z621,Z621⟩,⟨(R u32 Z1581 32),Z6350,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),(R (R Z7157 u61 61) u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3425⟩,⟨⟨Z993,Z5258,Z993,Z993⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6712 u61 61),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2556 113),(R Z7416 u77 77),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3637⟩,⟨⟨(R u32 Z1221 32),Z5404,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),(R (R Z6878 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2939 113),(R (R Z7562 u55 55) u119 119),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3860⟩⟩,⟨⟨⟨Z353,Z4921,Z353,Z353⟩,⟨(R u96 Z1446 96),Z6022,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2239,(R Z7024 u70 70),Z2239,Z2239⟩,⟨(R u118 Z3193 118),(R (R Z7827 u55 55) u119 119),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z736,Z5146,Z736,Z736⟩,⟨(R u32 Z1630 32),Z6424,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2428 112),(R Z7304 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3455⟩,⟨⟨Z1021,Z5280,Z1021,Z1021⟩,⟨Z1848,Z6766,Z1848,Z1848⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7447 u77 77),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3668⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5497,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6922 u70 70),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2991,Z7603,Z2991,Z2991⟩,Z3884⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5019,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1505,(R Z6077 u70 70),Z1505,Z1505⟩,⟨(R u112 Z2280 112),(R (R Z7069 u71 71) u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5184,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z6534,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2463 48),(R (R Z7358 u55 55) u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3509⟩,⟨⟨(R u85 Z1070 85),Z5309,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u53 (R u37 Z1874 37) 53),(R (R Z6802 u55 55) u119 119),(R u53 (R u37 Z1874 37) 53),(R u53 (R u37 Z1874 37) 53)⟩,⟨Z2679,(R (R (R Z7475 u55 55) u77 77) u119 119),Z2679,Z2679⟩,Z3716⟩,⟨⟨Z1335,Z5629,Z1335,Z1335⟩,⟨(R Z2159 u10 10),(R (R Z6943 u70 70) u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3026,(R (R Z7693 u55 55) u119 119),Z3026,Z3026⟩,Z4766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z4775,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u74 Z1347 74),Z5689,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2166 74),(R Z6950 u70 70),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3032,(R (R Z7701 u55 55) u119 119),Z3032,Z3032⟩⟩,⟨⟨Z519,Z5058,Z519,Z519⟩,⟨(R u32 Z1521 32),(R Z6089 u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,(R (R (R (R Z7078 u55 55) u71 71) u77 77) u119 119),Z2295,Z2295⟩,Z3319⟩,⟨⟨Z897,Z5194,Z897,Z897⟩,⟨(R u96 Z1656 96),(R Z6566 u61 61),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),(R (R Z7366 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3533⟩,⟨⟨Z1095,Z5338,Z1095,Z1095⟩,⟨(R u37 Z1925 37),Z6815,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u118 Z2775 118),(R (R (R Z7484 u55 55) u77 77) u119 119),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3761⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4825,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1396,Z5772,Z1396,Z1396⟩,⟨Z2201,(R Z6982 u70 70),Z2201,Z2201⟩,⟨Z3061,(R (R Z7737 u55 55) u119 119),Z3061,Z3061⟩⟩,⟨⟨Z565,Z5080,Z565,Z565⟩,⟨(R u96 Z1559 96),(R (R Z6166 u61 61) u71 71),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R Z7128 u71 71),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3372⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5227,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,(R Z6652 u61 61),Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z7401 u77 77),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3596⟩,⟨⟨(R u85 Z1185 85),Z5387,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R (R Z2026 u71 71) u101 101) u119 119),Z6853,(R (R (R Z2026 u71 71) u101 101) u119 119),(R (R (R Z2026 u71 71) u101 101) u119 119)⟩,⟨(R u118 Z2879 118),(R Z7530 u61 61),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3842⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4887,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u32 Z1418 32),Z5966,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2228,(R Z7003 u70 70),Z2228,Z2228⟩,⟨(R Z3153 u117 117),Z7784,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5132,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z6378,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z7167 u55 55) u71 71) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3433⟩,⟨⟨Z1002,Z5263,Z1002,Z1002⟩,⟨Z1822,(R Z6720 u70 70),Z1822,Z1822⟩,⟨(R u113 Z2605 113),(R (R Z7422 u61 61) u77 77),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3645⟩,⟨⟨(R u96 Z1238 96),Z5414,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),(R Z6883 u61 61),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,Z7578,Z2962,Z2962⟩,Z3868⟩⟩,⟨⟨⟨Z377,Z4931,Z377,Z377⟩,⟨(R u96 Z1457 96),(R Z6046 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),(R (R (R (R Z7033 u55 55) u61 61) u70 70) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3249,(R (R Z7837 u55 55) u119 119),Z3249,Z3249⟩⟩,⟨⟨Z749,Z5165,Z749,Z749⟩,⟨(R u32 Z1639 32),(R (R Z6436 u55 55) u119 119),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2433 112),Z7322,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3467⟩,⟨⟨Z1028,Z5291,Z1028,Z1028⟩,⟨Z1854,(R Z6780 u77 77),Z1854,Z1854⟩,⟨Z2663,(R Z7454 u77 77),Z2663,Z2663⟩,Z3699⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5547,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6929 u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2997,Z7620,Z2997,Z2997⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨Z141,Z4780,Z141,Z141⟩,⟨Z1355,Z5696,Z1355,Z1355⟩,⟨Z2170,(R Z6956 u70 70),Z2170,Z2170⟩,⟨Z3043,(R (R Z7714 u55 55) u119 119),Z3043,Z3043⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5063,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),(R (R Z6100 u61 61) u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u37 Z2310 37),(R Z7086 u71 71),(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3325⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5200,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1723,Z6578,Z1723,Z1723⟩,⟨(R u112 Z2475 112),(R (R Z7379 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3553⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5353,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u118 Z1962 118),Z6832,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2780 118),Z7491,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4854,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1400,Z5833,Z1400,Z1400⟩,⟨Z2205,(R (R (R Z6988 u55 55) u70 70) u119 119),Z2205,Z2205⟩,⟨Z3081,(R Z7753 u61 61),Z3081,Z3081⟩⟩,⟨⟨(R Z591 u10 10),Z5086,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1574 32),(R Z6290 u61 61),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),(R Z7139 u71 71),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3392⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5236,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6696 u55 55) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R (R Z7407 u55 55) u77 77) u119 119),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3616⟩,⟨⟨(R u32 Z1209 32),Z5395,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2030,(R (R Z6865 u55 55) u119 119),Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z7537,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3850⟩⟩,⟨⟨⟨Z309,Z4903,Z309,Z309⟩,⟨(R u32 Z1426 32),Z5990,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,(R (R Z7008 u61 61) u70 70),Z2232,Z2232⟩,⟨Z3158,(R (R (R Z7793 u55 55) u61 61) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z679,Z5138,Z679,Z679⟩,⟨(R u96 Z1606 96),(R Z6398 u61 61),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R Z7294 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3439⟩,⟨⟨Z1008,Z5267,Z1008,Z1008⟩,⟨Z1834,(R (R (R Z6727 u55 55) u70 70) u119 119),Z1834,Z1834⟩,⟨(R Z2626 u119 119),(R Z7438 u77 77),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3654⟩,⟨⟨(R u96 Z1245 96),Z5429,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),(R (R Z6895 u70 70) u71 71),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7591,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z4946,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1478,(R Z6051 u70 70),Z1478,Z1478⟩,⟨(R u48 Z2260 48),(R Z7059 u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3261 u119 119),(R (R Z7849 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5172,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1644 96),Z6505,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),(R Z7331 u61 61),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3495⟩,⟨⟨Z1034,Z5298,Z1034,Z1034⟩,⟨Z1859,(R (R (R Z6789 u55 55) u77 77) u119 119),Z1859,Z1859⟩,⟨Z2672,(R Z7459 u77 77),Z2672,Z2672⟩,Z3706⟩,⟨⟨Z1311,Z5565,Z1311,Z1311⟩,⟨Z2138,(R (R Z6933 u70 70) u77 77),Z2138,Z2138⟩,⟨Z3006,(R (R (R Z7629 u55 55) u61 61) u119 119),Z3006,Z3006⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨Z157,Z4791,Z157,Z157⟩,⟨Z1375,Z5720,Z1375,Z1375⟩,⟨(R u74 Z2180 74),(R Z6961 u70 70),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3047,(R (R Z7719 u55 55) u119 119),Z3047,Z3047⟩⟩,⟨⟨Z545,Z5067,Z545,Z545⟩,⟨(R u32 Z1535 32),(R Z6126 u71 71),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z7104 u71 71),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3333⟩,⟨⟨Z927,Z5204,Z927,Z927⟩,⟨(R (R Z1737 u33 33) u50 50),Z6594,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z7387 u61 61),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3561⟩,⟨⟨(R u118 Z1134 118),Z5361,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u37 Z1978 37),(R Z6838 u61 61),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7498,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3800⟩⟩,⟨⟨⟨Z258,Z4864,Z258,Z258⟩,⟨Z1406,Z5862,Z1406,Z1406⟩,⟨Z2209,(R Z6992 u70 70),Z2209,Z2209⟩,⟨Z3103,(R (R Z7764 u55 55) u119 119),Z3103,Z3103⟩⟩,⟨⟨(R u74 Z605 74),Z5100,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1578 32),(R (R (R Z6334 u55 55) u77 77) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),(R Z7152 u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3397⟩,⟨⟨Z989,Z5250,Z989,Z989⟩,⟨(R (R Z1813 u67 67) u97 97),Z6701,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7412 u77 77),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3620⟩,⟨⟨(R u32 Z1216 32),Z5400,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2041 48),Z6871,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2934 113),(R (R Z7553 u55 55) u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3856⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4910,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),Z6006,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,(R Z7020 u70 70),Z2236,Z2236⟩,⟨(R Z3184 u54 54),(R (R Z7819 u55 55) u119 119),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5143,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1627 32),Z6410,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2409 48),(R Z7300 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3447⟩,⟨⟨Z1017,Z5273,Z1017,Z1017⟩,⟨Z1845,(R Z6738 u71 71),Z1845,Z1845⟩,⟨Z2648,(R (R Z7443 u61 61) u77 77),Z2648,Z2648⟩,Z3661⟩,⟨⟨Z1255,Z5482,Z1255,Z1255⟩,⟨Z2084,(R Z6918 u70 70),Z2084,Z2084⟩,⟨Z2985,Z7599,Z2985,Z2985⟩,Z3880⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4971,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1499,(R Z6067 u70 70),Z1499,Z1499⟩,⟨(R u112 Z2274 112),(R Z7065 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5181,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),(R (R Z6518 u55 55) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2460 48),Z7353,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3503⟩,⟨⟨Z1039,Z5305,Z1039,Z1039⟩,⟨Z1866,Z6795,Z1866,Z1866⟩,⟨Z2676,(R Z7471 u77 77),Z2676,Z2676⟩,Z3712⟩,⟨⟨Z1325,Z5603,Z1325,Z1325⟩,⟨Z2144,(R (R Z6939 u70 70) u77 77),Z2144,Z2144⟩,⟨(R (R Z3021 u51 51) u57 57),Z7688,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨Z161,Z4816,Z161,Z161⟩,⟨Z1388,Z5744,Z1388,Z1388⟩,⟨Z2189,(R (R (R Z6967 u55 55) u70 70) u119 119),Z2189,Z2189⟩,⟨Z3051,(R (R Z7728 u55 55) u119 119),Z3051,Z3051⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5071,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1549 96),(R Z6142 u71 71),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,(R Z7122 u71 71),Z2348,Z2348⟩,Z3351⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5217,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6644,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R Z7396 u61 61),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3569⟩,⟨⟨Z1165,Z5376,Z1165,Z1165⟩,⟨(R u37 Z1992 37),Z6846,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R Z7518 u55 55) u119 119),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3829⟩⟩,⟨⟨⟨Z263,Z4880,Z263,Z263⟩,⟨Z1410,(R Z5951 u61 61),Z1410,Z1410⟩,⟨Z2223,(R Z6998 u70 70),Z2223,Z2223⟩,⟨Z3138,Z7776,Z3138,Z3138⟩⟩,⟨⟨Z622,Z5113,Z622,Z622⟩,⟨(R u32 Z1582 32),Z6362,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z7159 u55 55) u71 71) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3427⟩,⟨⟨Z996,Z5259,Z996,Z996⟩,⟨Z1818,(R (R Z6713 u70 70) u71 71),Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R Z7417 u77 77),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3639⟩,⟨⟨(R u96 Z1229 96),Z5406,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),(R (R Z6879 u55 55) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2942,(R (R (R Z7563 u55 55) u61 61) u119 119),Z2942,Z2942⟩,Z3861⟩⟩,⟨⟨⟨Z354,Z4923,Z354,Z354⟩,⟨(R u96 Z1450 96),(R Z6026 u61 61),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2240,(R Z7025 u70 70),Z2240,Z2240⟩,⟨(R u118 Z3201 118),(R (R Z7828 u55 55) u119 119),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z737,Z5147,Z737,Z737⟩,⟨(R u32 Z1632 32),Z6425,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2429 112),(R Z7305 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3456⟩,⟨⟨Z1023,Z5286,Z1023,Z1023⟩,⟨Z1850,Z6768,Z1850,Z1850⟩,⟨Z2659,(R (R (R Z7449 u55 55) u77 77) u119 119),Z2659,Z2659⟩,Z3670⟩,⟨⟨Z1281,Z5508,Z1281,Z1281⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6923 u70 70),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2993,(R Z7604 u61 61),Z2993,Z2993⟩,Z3885⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5030,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u85 Z1507 85),(R Z6078 u70 70),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2281 112),(R (R Z7071 u71 71) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5185,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z6542,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2465 48),Z7359,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3510⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5324,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R u53 (R u37 Z1879 37) 53),(R Z6805 u61 61),(R u53 (R u37 Z1879 37) 53),(R u53 (R u37 Z1879 37) 53)⟩,⟨Z2680,(R Z7476 u77 77),Z2680,Z2680⟩,Z3756⟩,⟨⟨(R u74 Z1336 74),Z5658,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2160 u10 10),(R (R Z6944 u70 70) u77 77),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3028,Z7694,Z3028,Z3028⟩,Z4768⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28197 ok28197)
