import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s24447 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 6862900447727854010392) (lf 2113540) (lf 2113540)) (node (lf 483381) (lf 7600977388355065577518) (lf 483381) (lf 483381)) (node (lf 135254830145746) (lf 17248927854) (lf 135254830145746) (lf 135254830145746)) (node (lf 9445872513899808129212) (lf 127553684439066) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99516339658901) (lf 7896134288639582126104) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107765) (lf 725164211797442572) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 1062964970176479244) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 1062942977796128810) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 8855419025868775440412) (lf 1302559) (lf 1302559)) (node (lf 1459208065542299652) (lf 17247551510) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1621357445551554600) (lf 1720334) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293515) (lf 2048070) (lf 3293515) (lf 3293515))) (node (node (lf 33538124898341) (lf 7527082322370501181480) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898083468) (lf 93469293461546) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485263) (lf 137449288450070) (lf 140203773485263) (lf 140203773485263)) (lf 3506559))) (node (node (node (lf 13490266265) (lf 7600815246673852039192) (lf 13490266265) (lf 13490266265)) (node (lf 1499191) (lf 8043618184630142189620) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 9395355660) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 8781415881189735350308) (lf 1056881) (lf 1056881))) (node (node (lf 1253401) (lf 8043492070646436053020) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 10805673996) (lf 4228341791) (lf 4228341791)) (node (lf 17114587295) (lf 137455463399436) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 129753781469226) (lf 3309863) (lf 3309863))) (node (node (lf 270365) (lf 8855220868584682405918) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 882790193923629082) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 81368558256148) (lf 15906726059) (lf 15906726059)) (node (lf 3539291) (lf 135255501193320) (lf 3539291) (lf 3539291))) (node (node (lf 97318390243469) (lf 9371873823335123632168) (lf 97318390243469) (lf 97318390243469)) (node (lf 130856783569098) (lf 107760797139012) (lf 130856783569098) (lf 130856783569098)) (node (lf 111225898279994892218925104) (lf 16509354006) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6862891436130552741904))) (node (node (node (lf 112160656195725) (lf 7527055291976643887128) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416639157) (lf 8043735278220454035508) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 84671790792716) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 137453047676964) (lf 3350935) (lf 3350935))) (node (node (lf 1270064574955225115) (lf 9297933718055750565916) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 17114325151) (lf 10805100558) (lf 17114325151) (lf 17114325151)) (node (lf 1826977) (lf 909817289648668686) (lf 1826977) (lf 1826977)) (node (lf 3195187) (lf 14094467140) (lf 3195187) (lf 3195187))) (node (node (lf 1026919682631073957) (lf 8043618172535514284062) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 181425459019851) (lf 882795691481792545) (lf 181425459019851) (lf 181425459019851)) (node (lf 132507057873069) (lf 8781415872393642328084) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211631) (lf 16510713964) (lf 3211631) (lf 3211631))) (node (node (lf 61026049777679) (lf 7600896322462261133356) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432081) (lf 17248993350) (lf 14027432081) (lf 14027432081)) (node (lf 140204310323383) (lf 2048022) (lf 140204310323383) (lf 140204310323383)) (lf 7822131135164449013776))) (node (node (node (lf 82209907429036952849072140) (lf 7822239225953552613400) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001394393259) (lf 9150566947541339553850) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241755165) (lf 945863683283124236) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 15838576678) (lf 3490065) (lf 3490065))) (node (node (lf 51129237069837) (lf 7822239228152575868956) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105535) (lf 738678859507204116) (lf 2105535) (lf 2105535)) (node (lf 15638241477) (lf 13153894414) (lf 15638241477) (lf 15638241477)) (node (lf 3227973) (lf 130855977467974) (lf 3227973) (lf 3227973))) (node (node (lf 12416524453) (lf 9150566932148176764958) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114897932) (lf 107762944606246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298226494919463764140) (lf 137448886157332) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3449251)) (node (node (lf 3288702993) (lf 9371909854331165917228) (lf 3288702993) (lf 3288702993)) (node (lf 121510330785941) (lf 130855977885806) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445854497302006923448) (lf 8560172040397571784730) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 8855364976076177129488)))) (node (node (node (node (lf 2483200005) (lf 7895918115857467949080) (lf 2483200005) (lf 2483200005)) (node (lf 4094074917) (lf 8855364992568851546158) (lf 4094074917) (lf 4094074917)) (node (lf 5973385289) (lf 2015393) (lf 5973385289) (lf 5973385289)) (node (lf 1720445434923434046) (lf 130852219371546) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 98966516727957) (lf 9371909843336049639448) (lf 98966516727957) (lf 98966516727957)) (node (lf 12685107381) (lf 88520081588236) (lf 12685107381) (lf 12685107381)) (node (lf 8523604047) (lf 8781695091172493295628) (lf 8523604047) (lf 8523604047)) (node (lf 3359007) (lf 8560199070791429079082) (lf 3359007) (lf 3359007))) (node (node (lf 34636696870927) (lf 6862945487022662680606) (lf 34636696870927) (lf 34636696870927)) (node (lf 125907840344261) (lf 141302814277654) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899593) (lf 1071984262045827086) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490125) (lf 135254024732746) (lf 3490125) (lf 3490125))) (node (node (lf 59926403964941) (lf 7527091329569755938856) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232104534031) (lf 115460130742314) (lf 52232104534031) (lf 52232104534031)) (node (lf 131407143362735) (lf 11006148630) (lf 131407143362735) (lf 131407143362735)) (lf 6346364587667236257808))) (node (node (node (lf 24740957921293) (lf 6420241640352802766872) (lf 24740957921293) (lf 24740957921293)) (node (lf 12752191671) (lf 8043681235024925491252) (lf 12752191671) (lf 12752191671)) (node (lf 1558297154291458074) (lf 666609715362562060) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 2105585) (lf 8707745998485074772004) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107210772) (lf 9371657643955939688476) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228243487) (lf 137449759145996) (lf 4228243487) (lf 4228243487)) (node (lf 778273) (lf 1044916484389896206) (lf 778273) (lf 778273)) (node (lf 3522857) (lf 137455463645226) (lf 3522857) (lf 3522857))) (node (node (lf 1319069) (lf 7822230222052832739358) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095364) (lf 1157536165243994138) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16846250187) (lf 84672327663636) (lf 16846250187) (lf 16846250187)) (node (lf 3440993) (lf 137454792884332) (lf 3440993) (lf 3440993))) (node (node (lf 8707709976289488486564) (lf 6641611587432091074604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465169) (lf 13153894433) (lf 5436465169) (lf 5436465169)) (node (lf 132507191877809) (lf 13556596758) (lf 132507191877809) (lf 132507191877809)) (lf 8043483056850111528976))) (node (node (node (lf 25840603766799) (lf 8043564126041450856472) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 7600959378354602573878) (lf 12416622761) (lf 12416622761)) (node (lf 8191345281055680184474) (lf 90169349013516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3547567) (lf 1126030759733084196) (lf 3547567) (lf 3547567))) (node (node (lf 120407194837147) (lf 7600842270470639566876) (lf 120407194837147) (lf 120407194837147)) (node (lf 516129) (lf 14094180366) (lf 516129) (lf 516129)) (node (lf 1810593) (lf 137449959620622) (lf 1810593) (lf 1810593)) (node (lf 3506485) (lf 130855037943876) (lf 3506485) (lf 3506485))) (node (node (lf 30239724216359) (lf 9371783745845017919518) (lf 30239724216359) (lf 30239724216359)) (node (lf 119860593524939) (lf 909817295487451172) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104396091621) (lf 945863683819995156) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342703) (lf 2048246) (lf 3342703) (lf 3342703))) (node (node (lf 104465417232554) (lf 7600959372857044434988) (lf 104465417232554) (lf 104465417232554)) (node (lf 120410953392339) (lf 115462278225994) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050661371723958) (lf 8781388854094412939290) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 9297870661063897497616))) (node (node (node (lf 14026940557) (lf 7379535382582227583000) (lf 14026940557) (lf 14026940557)) (node (lf 855787295844155546) (lf 9371864833728054919240) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16980353243) (lf 1126007668377944076) (lf 16980353243) (lf 16980353243)) (node (lf 3227927) (lf 2048038) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 7527109337371195686940) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105533) (lf 81372518072340) (lf 2105533) (lf 2105533)) (node (lf 15369543845) (lf 129749620408334) (lf 15369543845) (lf 15369543845)) (node (lf 3211591) (lf 1062977062656868422) (lf 3211591) (lf 3211591))) (node (node (lf 32438747504683) (lf 7527046293573482151976) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871749) (lf 111061479538726) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574767) (lf 135254024290324) (lf 69826572574767) (lf 69826572574767)) (lf 3219847)) (node (node (lf 7583703057) (lf 7822230230848925761582) (lf 7583703057) (lf 7583703057)) (node (lf 990910679573217476) (lf 16510501025) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144052860663447770) (lf 1126007669317468186) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 6420169582758764707864)))) (node (node (node (node (lf 1384593) (lf 9297870665461944008728) (lf 1384593) (lf 1384593)) (node (lf 11363464596172608667668) (lf 9371900848231422787630) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14564384981) (lf 17249026294) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889951) (lf 90164651409444) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 954862087519273109) (lf 6641539521041959993372) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685058221) (lf 909815644810723340) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 8781713105571002810380) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 1044950573680230442) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614550798350) (lf 7527046288075924013086) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125358017413317) (lf 17248993302) (lf 125358017413317) (lf 125358017413317)) (node (lf 136904835670185) (lf 15838576654) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391829) (lf 129755928952906) (lf 3391829) (lf 3391829))) (node (node (lf 90673421238059478307602444) (lf 7822320299542938452008) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929432590) (lf 1157555957527330858) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 93463186325526) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 7600743184681767469072))) (node (node (node (lf 42334217805837) (lf 7822194189957278826520) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 7896125296833490157620) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439131) (lf 8781316788803793485836) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 909817289648947236) (lf 3219847) (lf 3219847))) (node (node (lf 14563877013) (lf 7600815248872875294748) (lf 14563877013) (lf 14563877013)) (node (lf 12819325103) (lf 90162369667086) (lf 12819325103) (lf 12819325103)) (node (lf 729121) (lf 111055640641550) (lf 729121) (lf 729121)) (node (lf 3309867) (lf 137452107382852) (lf 3309867) (lf 3309867))) (node (node (lf 29140078370853) (lf 6863008537417445982238) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270277) (lf 1157552657918656538) (lf 14564270277) (lf 14564270277)) (node (lf 68727060930637) (lf 8781388850795878055956) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539297) (lf 2015442) (lf 3539297) (lf 3539297))) (node (node (lf 8707709976289488437388) (lf 7822203208151649861676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416017) (lf 141300800766022) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464106941382832) (lf 129756465823766) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 6346391609265000529936))) (node (node (node (lf 1215997190170869775) (lf 7379508360984463310872) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622809) (lf 8855364996966898057270) (lf 16711622809) (lf 16711622809)) (node (lf 6241869909) (lf 765688907164893196) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 1044942872669356070) (lf 3326221) (lf 3326221))) (node (node (lf 981886983952629915) (lf 7379508363183486566428) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466993) (lf 1318926) (lf 466993) (lf 466993)) (node (lf 2105553) (lf 1071950177184858126) (lf 2105553) (lf 2105553)) (node (lf 3375425) (lf 1044946171204288582) (lf 3375425) (lf 3375425))) (node (node (lf 1384489) (lf 8043699237328807100446) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1071946878649925665) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 1107993270405333012) (lf 132507057627309) (lf 132507057627309)) (lf 3457393)) (node (node (lf 130854635831471) (lf 7822338316140471222316) (lf 130854635831471) (lf 130854635831471)) (node (lf 14631469267) (lf 13557309514) (lf 14631469267) (lf 14631469267)) (node (lf 2039929) (lf 7231889373497756303386) (lf 2039929) (lf 2039929)) (lf 6715398548333900709904))) (node (node (node (lf 29139004497941) (lf 7527172385566955733016) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372998013082) (lf 10805583886) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832803997) (lf 945866981818056716) (lf 14832803997) (lf 14832803997)) (node (lf 3375385) (lf 8560172049193664806954) (lf 3375385) (lf 3375385))) (node (node (lf 121506572230797) (lf 8043618171436002656284) (lf 121506572230797) (lf 121506572230797)) (node (lf 1450145) (lf 1157554856539291668) (lf 1450145) (lf 1450145)) (node (lf 16577847527) (lf 16777789454) (lf 16577847527) (lf 16577847527)) (node (lf 3424585) (lf 137454523580486) (lf 3424585) (lf 3424585))) (node (node (lf 163831125229611) (lf 7379481348182792060968) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912724033677) (lf 130852689133606) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648386740299874350) (lf 1126029659147698196) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3441021)) (node (node (lf 16174686383) (lf 7822257252446690033710) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 17248878696) (lf 1761367) (lf 1761367)) (node (lf 1144052309766652090) (lf 1071941381092065306) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 7895909108658213191704)))) (node (node (node (node (lf 1646761) (lf 6641584554839210524696) (lf 1646761) (lf 1646761)) (node (lf 103366442524820) (lf 7379535397975390371892) (lf 103366442524820) (lf 103366442524820)) (node (lf 14564368585) (lf 909804095508955148) (lf 14564368585) (lf 14564368585)) (node (lf 9445881518900173848766) (lf 1071946878649942052) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 47832447049751) (lf 7526983236581629083676) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 1062938032141598732) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 130851279847436) (lf 17114587351) (lf 17114587351)) (node (lf 3162407) (lf 135254024470570) (lf 3162407) (lf 3162407))) (node (node (lf 999903581619609754) (lf 6715398556030482104350) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1468220762757857351) (lf 738678859909857306) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9150666052578913616040) (lf 2015246) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3424599) (lf 16778870858) (lf 3424599) (lf 3424599))) (node (node (lf 95119232770189) (lf 7896125290236420390952) (lf 95119232770189) (lf 95119232770189)) (node (lf 122059751022794) (lf 135251340042282) (lf 122059751022794) (lf 122059751022794)) (node (lf 1974385) (lf 115461874810902) (lf 1974385) (lf 1974385)) (lf 5829873768000938803216))) (node (node (node (lf 112710479126669) (lf 6641611576436974796824) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639541) (lf 7896134304032744914996) (lf 8120639541) (lf 8120639541)) (node (lf 122610245066907) (lf 882782497342144524) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 137449959899172) (lf 3285391) (lf 3285391))) (node (node (lf 50029859676187) (lf 6862963500321660567580) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 93469293232142) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 16777396238) (lf 1827037) (lf 1827037)) (node (lf 3457325) (lf 1126010970670972996) (lf 3457325) (lf 3457325))) (node (node (lf 1315079681447600132) (lf 7527109338470707314718) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 50033081294923) (lf 17248239642) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639371844329504812) (lf 7231889370199221420052) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3178861) (lf 130857453863016) (lf 3178861) (lf 3178861))) (node (node (lf 61026049810471) (lf 7600869300864496861228) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948559) (lf 141303216980038) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672183) (lf 15570108438) (lf 140204444672183) (lf 140204444672183)) (lf 6862900443329807499280))) (node (node (node (lf 1187857) (lf 9371756720948718764056) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 8043681238323460374586) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 8781415867995595816972) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 13556596774) (lf 3375377) (lf 3375377))) (node (node (lf 15944730714125) (lf 8043591149838238384156) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564861) (lf 16778534926) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 909834881834975246) (lf 1925349) (lf 1925349)) (node (lf 3506497) (lf 135253486813254) (lf 3506497) (lf 3506497))) (node (node (lf 10920724719606218145828) (lf 9150512888952648220702) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 59928551710733) (lf 135250937389092) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167116) (lf 1062930883168223252) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3252619)) (node (node (lf 3288719401) (lf 8043708252224643252268) (lf 3288719401) (lf 3288719401)) (node (lf 12544200349672429617172) (lf 137452510068769) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 136905775456473) (lf 8707628899397204787226) (lf 136905775456473) (lf 136905775456473)) (lf 7896026197850478526480))) (node (node (node (lf 29139004465157) (lf 7600977376260437671960) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094124061) (lf 76968028651532) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 111060070252556) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 1126007670391210026) (lf 3490073) (lf 3490073))) (node (node (lf 8117288054694580748428) (lf 9371783744745506291740) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 135250735955988) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 13556596750) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162443) (lf 15972810822) (lf 3162443) (lf 3162443))) (node (node (lf 128654538801323) (lf 7895990182247599030312) (lf 128654538801323) (lf 128654538801323)) (node (lf 130306960629901) (lf 17248993318) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192058031) (lf 16778428436) (lf 132507192058031) (lf 132507192058031)) (lf 3359103)) (node (node (lf 11879653521) (lf 7822320302841473335342) (lf 11879653521) (lf 11879653521)) (node (lf 135804653068499) (lf 1157555961956515948) (lf 135804653068499) (lf 135804653068499)) (node (lf 14020102025498287898684) (lf 1071972170370760730) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 6198817661073102192664))))) (node (node (node (node (node (lf 1409392645) (lf 7379409281792660979736) (lf 1409392645) (lf 1409392645)) (node (lf 483383) (lf 7822338317239982850094) (lf 483383) (lf 483383)) (node (lf 1777753) (lf 137454926282785) (lf 1777753) (lf 1777753)) (node (lf 1153060608667254972) (lf 1126027460527063066) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 117108525703317) (lf 9371873814539030609944) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009373) (lf 738667307118895116) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 1071972169431236620) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 11409080362) (lf 3473693) (lf 3473693))) (node (node (lf 17044242358287) (lf 9150566931048665137180) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463588810756) (lf 111061479538710) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1621361843598065704) (lf 16510500878) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3342667) (lf 1044950575827714122) (lf 3342667) (lf 3342667))) (node (node (lf 24741897609229) (lf 7600869298665473605672) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 909820594022334506) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 90164651393046) (lf 140203773485231) (lf 140203773485231)) (lf 3539327))) (node (node (node (lf 109962438312080) (lf 7822176175558769311768) (lf 109962438312080) (lf 109962438312080)) (node (lf 31339772698647) (lf 7527172400960118521908) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 135249325572108) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 93469494558756) (lf 2105599) (lf 2105599))) (node (node (lf 31337759301653) (lf 8855148809891132719132) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341883) (lf 17248124940) (lf 8523341883) (lf 8523341883)) (node (lf 778333) (lf 81365337014286) (lf 778333) (lf 778333)) (node (lf 3326247) (lf 130853293113386) (lf 3326247) (lf 3326247))) (node (node (lf 270361) (lf 9371729702649489375262) (lf 270361) (lf 270361)) (node (lf 44535120453701) (lf 88521021374490) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846282987) (lf 115458653208596) (lf 16846282987) (lf 16846282987)) (node (lf 3318163) (lf 137454524448872) (lf 3318163) (lf 3318163))) (node (node (lf 103915460010125) (lf 7896161319033439420456) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 909834887673495620) (lf 5436465229) (lf 5436465229)) (node (lf 132507192107241) (lf 16777789462) (lf 132507192107241) (lf 132507192107241)) (lf 7379400270195359711248))) (node (node (node (lf 112161729937549) (lf 7600842268271616311320) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416639145) (lf 9371900851529957670964) (lf 12416639145) (lf 12416639145)) (node (lf 138003407855771) (lf 738667309400621068) (lf 138003407855771) (lf 138003407855771)) (node (lf 3449251) (lf 127554355527716) (lf 3449251) (lf 3449251))) (node (node (lf 1270064576834273307) (lf 6641611578635998052380) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 516157) (lf 17247551502) (lf 516157) (lf 516157)) (node (lf 1810649) (lf 115459727065102) (lf 1810649) (lf 1810649)) (node (lf 3277107) (lf 135254024683588) (lf 3277107) (lf 3277107))) (node (node (lf 125355869667493) (lf 8855274911780210950174) (lf 125355869667493) (lf 125355869667493)) (node (lf 120410416455883) (lf 882795695575695396) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127639757) (lf 93468420816916) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244399) (lf 16779149420) (lf 3244399) (lf 3244399))) (node (node (lf 91277957943850287122169870) (lf 7822257251347178405932) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948553) (lf 16777789473) (lf 16174948553) (lf 16174948553)) (node (lf 140204310192311) (lf 6272631660065350516762) (lf 140204310192311) (lf 140204310192311)) (lf 7895918111459421437968))) (node (node (node (lf 10035389090458612408334) (lf 7896026202248525037592) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 105015911211163) (lf 9298140900131284402234) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369885) (lf 8781532961585907662860) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 15972810790) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280084) (lf 7896026204447548293148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548473) (lf 88520618459156) (lf 1548473) (lf 1548473)) (node (lf 15638241445) (lf 135253084110862) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 1720390) (lf 3293509) (lf 3293509))) (node (node (lf 15637749925) (lf 9298140884738121613342) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 4697931809) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 111060607123476) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3506553)) (node (node (lf 7583703085) (lf 7379508373079091216430) (lf 7583703085) (lf 7583703085)) (node (lf 117112149942421) (lf 1720353) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058409375531192) (lf 8707745992987516633114) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 9150512881256066826256)))) (node (node (node (node (lf 4630683653) (lf 8043492068447412797464) (lf 4630683653) (lf 4630683653)) (node (lf 3557072917) (lf 9150512897748741242926) (lf 3557072917) (lf 3557072917)) (node (lf 5973385241) (lf 2105590) (lf 5973385241) (lf 5973385241)) (node (lf 1720445434923302974) (lf 16510042138) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 116558702772373) (lf 6198817663272125448220) (lf 116558702772373) (lf 116558702772373)) (node (lf 12685107373) (lf 765700456734605324) (lf 12685107373) (lf 12685107373)) (node (lf 6375989279) (lf 127552744914956) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 8707773023381373927466) (lf 3440927) (lf 3440927))) (node (node (lf 52228882915343) (lf 7527028273677414498334) (lf 52228882915343) (lf 52228882915343)) (node (lf 125908377247941) (lf 270358) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803273) (lf 15570108430) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539277) (lf 127556905664586) (lf 3539277) (lf 3539277))) (node (node (lf 59926403915789) (lf 8043618178033072422952) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 115460130480170) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773255855) (lf 137449959620630) (lf 140203773255855) (lf 140203773255855)) (lf 6420151563962208682000))) (node (node (node (lf 42333143965709) (lf 7379472332187444281368) (lf 42333143965709) (lf 42333143965709)) (node (lf 135252682408119) (lf 9371846808334429126708) (lf 135252682408119) (lf 135252682408119)) (node (lf 12765570287955624935450) (lf 7453151215494289850380) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162371) (lf 8781532974780047196196) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028833030774806) (lf 6420223628153316507676) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341871) (lf 88520618311694) (lf 8523341871) (lf 8523341871)) (node (lf 761937) (lf 9932275726) (lf 761937) (lf 761937)) (node (lf 3162411) (lf 115461874827332) (lf 3162411) (lf 3162411))) (node (node (lf 1319065) (lf 8043591150937750011934) (lf 1319065) (lf 1319065)) (node (lf 12101532535098593321030) (lf 115459526705178) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16846250155) (lf 7231862348601457147924) (lf 16846250155) (lf 16846250155)) (node (lf 3473761) (lf 15973630062) (lf 3473761) (lf 3473761))) (node (node (lf 8707655931444491223180) (lf 7379481350381815316524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448841) (lf 13154656324) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107210014928) (lf 135253486813206) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 8855139796094808195088))) (node (node (node (lf 43432789811215) (lf 8855220865286147522584) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622745) (lf 9371846809433940754486) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 1125990076191637516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 16510124068) (lf 3383707) (lf 3383707))) (node (node (lf 120409073885339) (lf 7822203199355556839452) (lf 120409073885339) (lf 120409073885339)) (node (lf 499769) (lf 17248698382) (lf 499769) (lf 499769)) (node (lf 1777873) (lf 311310) (lf 1777873) (lf 1777873)) (node (lf 3473723) (lf 16510386244) (lf 3473723) (lf 3473723))) (node (node (lf 161631296618535) (lf 7600959365160463040542) (lf 161631296618535) (lf 161631296618535)) (node (lf 128656686547147) (lf 115459728089124) (lf 128656686547147) (lf 128656686547147)) (node (lf 132507057823917) (lf 8560172037099036901396) (lf 132507057823917) (lf 132507057823917)) (lf 3375473)) (node (node (lf 1071961176731410602) (lf 7822320301741961707564) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 119861130461395) (lf 1071967772794011722) (lf 119861130461395) (lf 119861130461395)) (node (lf 1144050661371592886) (lf 90170288537626) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7379454313390888255504))) (node (node (node (lf 936845490254913676) (lf 7600896311467144855576) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1126004373065261226) (lf 9371873840927309676616) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853149) (lf 909804095509413900) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 882798990151155754) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186389) (lf 7600896313666168111132) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515697) (lf 909815645347594260) (lf 1515697) (lf 1515697)) (node (lf 1062977070777794724) (lf 130849266253838) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3227975) (lf 1071984262045827142) (lf 3227975) (lf 3227975))) (node (node (lf 1342104577880981547) (lf 7600833269868454576168) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 112713566560397) (lf 141300800765990) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856700463) (lf 127553281785876) (lf 62129856700463) (lf 62129856700463)) (lf 3375485)) (node (node (lf 11879702701) (lf 9371756733043346669614) (lf 11879702701) (lf 11879702701)) (node (lf 8117540287063797563540) (lf 16778936481) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144052860663447738) (lf 115459056255002) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 6862891440528599253016)))) (node (node (node (node (lf 1646737) (lf 9371657641756916432920) (lf 1646737) (lf 1646737)) (node (lf 101716973625493) (lf 9150666020136072118318) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 666609712007069708) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889919) (lf 909817289648685092) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 30238650343447) (lf 6715326497336932417564) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058205) (lf 115459526590476) (lf 12685058205) (lf 12685058205)) (node (lf 17114587355) (lf 129751768203276) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 1062964972189745194) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614550765582) (lf 7600833264370896437278) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125358554284229) (lf 16778534934) (lf 125358554284229) (lf 125358554284229)) (node (lf 9150666052579048063144) (lf 135255768793102) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424597) (lf 130855440597066) (lf 3424597) (lf 3424597))) (node (node (lf 97318390292645) (lf 7896107275837910876200) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967755) (lf 11408850977) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762365821102) (lf 909820588183601174) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 7895891089861657165840))) (node (node (node (lf 9887797121270329483268) (lf 7895981166252251250712) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825655833) (lf 8043699249423435006004) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139083) (lf 81373255860236) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227907) (lf 1044925280483328036) (lf 3227907) (lf 3227907))) (node (node (lf 972878685320454292) (lf 7895963154052764991516) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325087) (lf 90170758299662) (lf 12819325087) (lf 12819325087)) (node (lf 1056849) (lf 129749620015118) (lf 1056849) (lf 1056849)) (node (lf 3326251) (lf 945866985576153156) (lf 3326251) (lf 3326251))) (node (node (lf 24741763391493) (lf 7600878300367170224158) (lf 24741763391493) (lf 24741763391493)) (node (lf 15638012101) (lf 1157554856941944858) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930605) (lf 1125990076728508436) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178857) (lf 2048210) (lf 3178857) (lf 3178857))) (node (node (lf 1433647) (lf 9371729710346070769708) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 14094180422) (lf 7583965201) (lf 7583965201)) (node (lf 9445818463007429755056) (lf 130855977467926) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 6420178585559972954128))) (node (node (node (lf 1216014782356914191) (lf 7527082313574408159256) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1531963) (lf 9150512902146787754038) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 7453250294686092181516) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 1062957271447273510) (lf 3211535) (lf 3211535))) (node (node (lf 119859250954395) (lf 7527082315773431414812) (lf 119859250954395) (lf 119859250954395)) (node (lf 466977) (lf 16510099470) (lf 466977) (lf 466977)) (node (lf 1712289) (lf 11408850958) (lf 1712289) (lf 1712289)) (node (lf 3408193) (lf 1062960569982206022) (lf 3408193) (lf 3408193))) (node (node (lf 26940786663461) (lf 7896134291938117009438) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458688581) (lf 11006148641) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127590605) (lf 1126007668914814996) (lf 139104127590605) (lf 139104127590605)) (lf 3482023)) (node (node (lf 130854635823274) (lf 8043699245025388494892) (lf 130854635823274) (lf 130854635823274)) (node (lf 14631485651) (lf 13557047370) (lf 14631485651) (lf 14631485651)) (node (lf 1693423836756377656) (lf 765696603746287642) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 7527055287578597376016))) (node (node (node (lf 46731190542357) (lf 7600959361861928157208) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548349) (lf 10805583910) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 8560199054298754662412) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 8707746001783609655338) (lf 3408153) (lf 3408153))) (node (node (lf 103914386137229) (lf 8855274910680699322396) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105521) (lf 1071945231933227028) (lf 2105521) (lf 2105521)) (node (lf 135255904026855) (lf 1044946171204288526) (lf 135255904026855) (lf 135255904026855)) (node (lf 3457353) (lf 1071986461069115462) (lf 3457353) (lf 3457353))) (node (node (lf 102816082665643) (lf 7527055300772736909352) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 141303216980006) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192090799) (lf 130851816718356) (lf 132507192090799) (lf 132507192090799)) (lf 3473789)) (node (node (lf 11879686313) (lf 8043618181331607306286) (lf 11879686313) (lf 11879686313)) (node (lf 48934106488855) (lf 137454524047464) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 10335338522) (lf 2072701) (lf 2072701)) (lf 8043483061248158040088)))) (node (node (node (node (lf 11342651537) (lf 6862945483724127797272) (lf 11342651537) (lf 11342651537)) (node (lf 101167217803412) (lf 7527109350565335220276) (lf 101167217803412) (lf 101167217803412)) (node (lf 16711885013) (lf 115458116272140) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 11006165028) (lf 1056895) (lf 1056895))) (node (node (lf 1252030385236410391) (lf 7600770212876601507868) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091037) (lf 1071933684510367756) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 1108016359612989452) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 137453047726122) (lf 3211559) (lf 3211559))) (node (node (lf 122058542678175) (lf 6862972508620426952734) (lf 122058542678175) (lf 122058542678175)) (node (lf 179225630408775) (lf 1157515274522755098) (lf 179225630408775) (lf 179225630408775)) (node (lf 16040960235) (lf 2048014) (lf 16040960235) (lf 16040960235)) (node (lf 3359067) (lf 1062977069502005352) (lf 3359067) (lf 3359067))) (node (node (lf 130303739125925) (lf 9371864816135868874792) (lf 130303739125925) (lf 130303739125925)) (node (lf 130855844045002) (lf 137450363297834) (lf 130855844045002) (lf 130855844045002)) (node (lf 62129856946281) (lf 13153894422) (lf 62129856946281) (lf 62129856946281)) (lf 6198808649475800924176))) (node (node (node (lf 112711552868493) (lf 6715398552731947221016) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825541145) (lf 8043708256622689763380) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356811) (lf 76970511745036) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293443) (lf 111061680865316) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 7527046286976412385308) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 107756703195150) (lf 17114325175) (lf 17114325175)) (node (lf 1827033) (lf 84667093172238) (lf 1827033) (lf 1827033)) (node (lf 3506477) (lf 1044950575425060932) (lf 3506477) (lf 3506477))) (node (node (lf 99517413531813) (lf 7600896314765679738910) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486237360290627659) (lf 137449759260698) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1639378441399271468) (lf 765693305211404308) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3244397) (lf 16510681192) (lf 3244397) (lf 3244397))) (node (node (lf 34637770743823) (lf 7822230229749414133804) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448465) (lf 1318982) (lf 14027448465) (lf 14027448465)) (node (lf 136905775440055) (lf 15838576662) (lf 136905775440055) (lf 136905775440055)) (lf 7379409277394614468624))) (node (node (node (lf 26939175854093) (lf 7379517368183718068248) (lf 26939175854093) (lf 26939175854093)) (node (lf 3959775259) (lf 8043699252721969889338) (lf 3959775259) (lf 3959775259)) (node (lf 8389369941) (lf 93467883945996) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 1720358) (lf 3408145) (lf 3408145))) (node (node (lf 33537051025429) (lf 9371756723147742019612) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564857) (lf 17249026062) (lf 1564857) (lf 1564857)) (node (lf 1925351) (lf 115461874810894) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 137452510068806) (lf 3522881) (lf 3522881))) (node (node (lf 10920940896786848227366) (lf 9298086841542593069086) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 59928551661581) (lf 93469293232166) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167084) (lf 1071938082557181972) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375481)) (node (node (lf 3288719377) (lf 9371873825534146887724) (lf 3288719377) (lf 3288719377)) (node (lf 119311307530437) (lf 137452510781514) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410315186392) (lf 8781415875692177211418) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 8043618164838932889616))) (node (node (node (lf 46732801187861) (lf 7896125281440327368728) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107771) (lf 88520081391628) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 1107996568403394572) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 909820588183830570) (lf 3522841) (lf 3522841))) (node (node (lf 8117414157133615939732) (lf 8043699236229295472668) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 137449759211540) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129453998121) (lf 135253486813198) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195211) (lf 135255903027270) (lf 3195211) (lf 3195211))) (node (node (lf 128655344107691) (lf 8855220874082240544808) (lf 128655344107691) (lf 128655344107691)) (node (lf 8707854109071898132676) (lf 16778534950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735759) (lf 137455463464980) (lf 140203907735759) (lf 140203907735759)) (lf 3383707)) (node (node (lf 16174686377) (lf 8855337970971087274030) (lf 16174686377) (lf 16174686377)) (node (lf 122060287959250) (lf 15838576673) (lf 122060287959250) (lf 122060287959250)) (node (lf 1153060609606910172) (lf 14094123034) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 6346391613663047041048))))) (node (node (node (node (node (lf 2483134469) (lf 7526983234382605828120) (lf 2483134469) (lf 2483134469)) (node (lf 168229171806260) (lf 7822347324439237607470) (lf 168229171806260) (lf 168229171806260)) (node (lf 5973401673) (lf 137454926700654) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 8781713113267584204826) (lf 2089087) (lf 2089087))) (node (node (lf 117110136316053) (lf 7896161310237346398232) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107757) (lf 738678858970333196) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 14094008332) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 137450362552362) (lf 3490077) (lf 3490077))) (node (node (lf 34636696870935) (lf 9298140883638609985564) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463857246212) (lf 141300800765974) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 132506789404841) (lf 16778936334) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391821) (lf 1062964974337228874) (lf 3391821) (lf 3391821))) (node (node (lf 59926403964965) (lf 7822230227550390878248) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 1157536166317735978) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773452495) (lf 909817289648668694) (lf 140203773452495) (lf 140203773452495)) (lf 5756068777307456864272))) (node (node (node (lf 1155085) (lf 7895963151853741735960) (lf 1155085) (lf 1155085)) (node (lf 4228309031) (lf 7600959377255090946100) (lf 4228309031) (lf 4228309031)) (node (lf 51133398212635) (lf 6272559594774731063308) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105597) (lf 882795691616272420) (lf 2105597) (lf 2105597))) (node (node (lf 48929945346069) (lf 9150296715071022415900) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309023) (lf 135250735890444) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 909808493555515406) (lf 778329) (lf 778329)) (node (lf 3424553) (lf 16510173226) (lf 3424553) (lf 3424553))) (node (node (lf 270353) (lf 7527082316872943042590) (lf 270353) (lf 270353)) (node (lf 48933166964805) (lf 141297579507738) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 9932292116) (lf 16040943819) (lf 16040943819)) (node (lf 3375457) (lf 15839412332) (lf 3375457) (lf 3375457))) (node (node (lf 130303739076749) (lf 9371900844932887904296) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 1044942872669356065) (lf 5436465225) (lf 5436465225)) (node (lf 132507192107217) (lf 115462277513238) (lf 132507192107217) (lf 132507192107217)) (lf 7600761199080276983824))) (node (node (node (lf 112161730035853) (lf 7822203197156533583896) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416639129) (lf 9371909858729212428340) (lf 12416639129) (lf 12416639129)) (node (lf 138003407790235) (lf 7453223273088327909388) (lf 138003407790235) (lf 138003407790235)) (node (lf 3482023) (lf 129753378816036) (lf 3482023) (lf 3482023))) (node (node (lf 1270064576834289691) (lf 6862972507520915324956) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 516153) (lf 111061479538702) (lf 516153) (lf 516153)) (node (lf 1810641) (lf 1071946878649925646) (lf 1810641) (lf 1810641)) (node (lf 3309875) (lf 127556503011396) (lf 3309875) (lf 3309875))) (node (node (lf 125356406538405) (lf 9150422816960100646942) (lf 125356406538405) (lf 125356406538405)) (node (lf 129206509478091) (lf 90164651393057) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104127639725) (lf 882786895523250196) (lf 139104127639725) (lf 139104127639725)) (node (lf 3285391) (lf 16510730350) (lf 3285391) (lf 3285391))) (node (node (lf 131403519221931) (lf 8043618180232095678508) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027399313) (lf 16778534982) (lf 14027399313) (lf 14027399313)) (node (lf 135805189939383) (lf 738675005982015514) (lf 135805189939383) (lf 135805189939383)) (lf 8043492064049366286352))) (node (node (node (lf 10035389090458612408332) (lf 8855256894083166552088) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 138001528610987) (lf 9371927876426256826426) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832853205) (lf 107761535320076) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 137454926282790) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 8043600157037493141532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 81368558346260) (lf 1548465) (lf 1548465)) (node (lf 15906676933) (lf 137452107366414) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 16510500934) (lf 3342661) (lf 3342661))) (node (node (lf 1044936280432255140) (lf 9371927861033094037534) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 114912724082829) (lf 10805100582) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1126010967449747476) (lf 1957999) (lf 1957999)) (lf 3539321)) (node (node (lf 3288670225) (lf 7527082325669036064814) (lf 3288670225) (lf 3288670225)) (node (lf 119311307415701) (lf 1720481) (lf 119311307415701) (lf 119311307415701)) (node (lf 139105067032763) (lf 8781532969282489057306) (lf 139105067032763) (lf 139105067032763)) (lf 5829873772398985314328)))) (node (node (node (node (lf 4630814725) (lf 8855148807692109463576) (lf 4630814725) (lf 4630814725)) (node (lf 31339638464533) (lf 9298086850338686091310) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973286937) (lf 2048033) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002892771967038) (lf 16778477594) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 116560313385109) (lf 6346391615862070296604) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685107357) (lf 76970511835148) (lf 12685107357) (lf 12685107357)) (node (lf 8523603999) (lf 1108013061078056972) (lf 8523603999) (lf 8523603999)) (node (lf 3490079) (lf 111062083518506) (lf 3490079) (lf 3490079))) (node (node (lf 52231030431771) (lf 8043537107742221467678) (lf 52231030431771) (lf 52231030431771)) (node (lf 1026937276964864197) (lf 1318934) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 136905372803241) (lf 135255500324878) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490127) (lf 1126027463748288586) (lf 3490127) (lf 3490127))) (node (node (lf 90673421238059478307651620) (lf 7527172394363048755240) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 61028197523471) (lf 1157554858015686698) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372026984762366017742) (lf 111055640772630) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 6862873421732043227152))) (node (node (node (lf 42334217707533) (lf 7527046284777389129752) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252682408119) (lf 7600977391653600460852) (lf 135252682408119) (lf 135252682408119)) (node (lf 121510733439179) (lf 945837295003664396) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 107763145932836) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028833030774804) (lf 6862945485923151052828) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341855) (lf 10804707342) (lf 8523341855) (lf 8523341855)) (node (lf 761889) (lf 137448885747726) (lf 761889) (lf 761889)) (node (lf 3195179) (lf 13153910852) (lf 3195179) (lf 3195179))) (node (node (lf 1319057) (lf 9150395795362336374814) (lf 1319057) (lf 1319057)) (node (lf 12101532535098593321028) (lf 141301338292250) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15772246187) (lf 738671707447132180) (lf 15772246187) (lf 15772246187)) (node (lf 3490145) (lf 135255903846510) (lf 3490145) (lf 3490145))) (node (node (lf 8707709976289488486540) (lf 7527055302971760164908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448785) (lf 111055641034785) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107210014896) (lf 137452510068758) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 9150287701274697891856))) (node (node (node (lf 43433863553039) (lf 9371729699350954491928) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622837) (lf 7822347328837284118582) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029609626) (lf 9395552268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 16778559524) (lf 3178765) (lf 3178765))) (node (node (lf 102265185861787) (lf 8043564128240474112028) (lf 102265185861787) (lf 102265185861787)) (node (lf 499761) (lf 141303082745870) (lf 499761) (lf 499761)) (node (lf 2105561) (lf 882798990016725006) (lf 2105561) (lf 2105561)) (node (lf 3522875) (lf 16778821700) (lf 3522875) (lf 3522875))) (node (node (lf 161631833489447) (lf 8043681222930297585694) (lf 161631833489447) (lf 161631833489447)) (node (lf 128657491853515) (lf 1062939679260966945) (lf 128657491853515) (lf 128657491853515)) (node (lf 139104396091597) (lf 8781532965983954173972) (lf 139104396091597) (lf 139104396091597)) (lf 3408241)) (node (node (lf 130853696299178) (lf 9371846803936382615596) (lf 130853696299178) (lf 130853696299178)) (node (lf 119861130461395) (lf 1157555959674814538) (lf 119861130461395) (lf 119861130461395)) (node (lf 1117028512710705334) (lf 1125990077131161626) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 6420241635954756255760))) (node (node (node (lf 1220629) (lf 7896044216647034552344) (lf 1220629) (lf 1220629)) (node (lf 1126004373065261210) (lf 9371900862525073948744) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832804045) (lf 115458116730892) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 7453367404769078444074) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230805) (lf 7822257242551085383708) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515681) (lf 115459526656020) (lf 1515681) (lf 1515681)) (node (lf 16040927463) (lf 573454) (lf 16040927463) (lf 16040927463)) (node (lf 3293511) (lf 15570108486) (lf 3293511) (lf 3293511))) (node (node (lf 163830319906859) (lf 7822194198753371848744) (lf 163830319906859) (lf 163830319906859)) (node (lf 121509793849485) (lf 14094180390) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438094895) (lf 1126027460124409876) (lf 69826438094895) (lf 69826438094895)) (lf 3391869)) (node (node (lf 11879702697) (lf 7600878309163263246382) (lf 11879702697) (lf 11879702697)) (node (lf 990910679573217428) (lf 1157555961688080488) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1144052860663316666) (lf 1044919782925189146) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 7379400274593406222360)))) (node (node (node (node (lf 1384601) (lf 6346436649659320827928) (lf 1384601) (lf 1384601)) (node (lf 103915996881045) (lf 9298239972726016966702) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885015) (lf 882782497342078988) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099733975230) (lf 115459727081508) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 47830836387863) (lf 6862900449926877265948) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 141301338177548) (lf 16980091061) (lf 16980091061)) (node (lf 14967070879) (lf 1108015260101345292) (lf 14967070879) (lf 14967070879)) (node (lf 3309861) (lf 1071972171444502570) (lf 3309861) (lf 3309861))) (node (node (lf 104464343359642) (lf 7822194193255813709854) (lf 104464343359642) (lf 104464343359642)) (node (lf 125358554316997) (lf 17249026070) (lf 125358554316997) (lf 125358554316997)) (node (lf 8855486620552901755048) (lf 15972810766) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490133) (lf 1126030762283221066) (lf 3490133) (lf 3490133))) (node (node (lf 97318390292621) (lf 9371846801737359360040) (lf 97318390292621) (lf 97318390292621)) (node (lf 131406606491851) (lf 11409825834) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762097385646) (lf 115460129767446) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 8043465042451602014224))) (node (node (node (lf 9887797121271134789636) (lf 8043555118842196099096) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3825639465) (lf 9371864822732938641460) (lf 3825639465) (lf 3825639465)) (node (lf 122610245066955) (lf 1107966881589002252) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 1062939679261245476) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 8043537106642709839900) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 10804838414) (lf 17114325179) (lf 17114325179)) (node (lf 663585) (lf 130849265860622) (lf 663585) (lf 663585)) (node (lf 3391789) (lf 8560199085085080240196) (lf 3391789) (lf 3391789))) (node (node (lf 1315075283132653572) (lf 8043600158137004769310) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1044953874766045380) (lf 1071945232335880218) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 62129722466349) (lf 882786895388786708) (lf 62129722466349) (lf 62129722466349)) (node (lf 3228009) (lf 16779231442) (lf 3228009) (lf 3228009))) (node (node (lf 26941189349391) (lf 7379508371979579588652) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448525) (lf 141303082745926) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672231) (lf 1720342) (lf 140204444672231) (lf 140204444672231)) (lf 6641539514444890226704))) (node (node (node (lf 1216014783430656015) (lf 7600869289869380583448) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4094124059) (lf 8855392018564662329398) (lf 4094124059) (lf 4094124059)) (node (lf 8389369947) (lf 945849389631750156) (lf 8389369947) (lf 8389369947)) (node (lf 3244303) (lf 13153894438) (lf 3244303) (lf 3244303))) (node (node (lf 119859250970779) (lf 7600869292068403839004) (lf 119859250970779) (lf 119859250970779)) (node (lf 401441) (lf 17248993294) (lf 401441) (lf 401441)) (node (lf 9445732885817342951584) (lf 135251339067406) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440961) (lf 1071967769371164742) (lf 3440961) (lf 3440961))) (node (node (lf 31338833174565) (lf 8043708244528061857822) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 11007172644) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 909808493555925012) (lf 139104127590573) (lf 139104127590573)) (lf 3506545)) (node (node (lf 1450033) (lf 9371864818334892130348) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 17248632906) (lf 1744981) (lf 1744981)) (node (lf 13872528070709319761976) (lf 945849390571274266) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 7600842263873569800208))) (node (node (node (lf 29138736029701) (lf 7822320290746845429784) (lf 29138736029701) (lf 29138736029701)) (node (lf 4094124085) (lf 1319041) (lf 4094124085) (lf 4094124085)) (node (lf 14832738461) (lf 8707773006888699510796) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 107763548586026) (lf 3424537) (lf 3424537))) (node (node (lf 121506572181645) (lf 9150422815860589019164) (lf 121506572181645) (lf 121506572181645)) (node (lf 2105505) (lf 10805739540) (lf 2105505) (lf 2105505)) (node (lf 1908841) (lf 1062960569982205966) (lf 1908841) (lf 1908841)) (node (lf 3490121) (lf 15838576710) (lf 3490121) (lf 3490121))) (node (node (lf 102266259734699) (lf 7600842277067709333544) (lf 102266259734699) (lf 102266259734699)) (node (lf 121509793800333) (lf 2105382) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735783) (lf 1108016360149860372) (lf 140203907735783) (lf 140203907735783)) (lf 3506557)) (node (node (lf 11879686289) (lf 7527172397661583638574) (lf 11879686289) (lf 11879686289)) (node (lf 1540282755513507862) (lf 141304023285864) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 1711438235534327868) (lf 111061009776666) (lf 1711438235534327868) (lf 1711438235534327868)) (lf 8855139800492854706200)))) (node (node (node (node (lf 13490135185) (lf 7379454317788934766616) (lf 13490135185) (lf 13490135185)) (node (lf 103366241058964) (lf 7600896326860307644468) (lf 103366241058964) (lf 103366241058964)) (node (lf 14564368537) (lf 1044912086343335948) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 137449959637028) (lf 1056893) (lf 1056893))) (node (node (lf 1252047979033067543) (lf 7822131141761518780444) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341815) (lf 1071945231396356108) (lf 4228341815) (lf 4228341815)) (node (lf 17114587343) (lf 16509927436) (lf 17114587343) (lf 17114587343)) (node (lf 3227943) (lf 127554758180906) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 7600842271570151194654) (lf 1318945) (lf 1318945)) (node (lf 179226167279687) (lf 88521021112346) (lf 179226167279687) (lf 179226167279687)) (node (lf 16846266603) (lf 765693303332192276) (lf 16846266603) (lf 16846266603)) (node (lf 3391835) (lf 1071984268756762728) (lf 3391835) (lf 3391835))) (node (node (lf 103915460059277) (lf 7896134297435675148328) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071978771065200842) (lf 107756837699617) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 111225898279995991998988336) (lf 127550328717334) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 6346382602065745772560))) (node (node (node (lf 112711552966797) (lf 6862972505321892069400) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639529) (lf 9371873829932193398836) (lf 8120639529) (lf 8120639529)) (node (lf 138003676356763) (lf 909804095509020684) (lf 138003676356763) (lf 138003676356763)) (node (lf 3318163) (lf 1126010968523489316) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 7822194192156302082076) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 107762944606222) (lf 12819226783) (lf 12819226783)) (node (lf 1827025) (lf 137449288450062) (lf 1827025) (lf 1827025)) (node (lf 3522861) (lf 1062964973934575684) (lf 3522861) (lf 3522861))) (node (node (lf 125905692598437) (lf 7822257243650597011486) (lf 125905692598437) (lf 125905692598437)) (node (lf 181424653697099) (lf 90162503909409) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104396091627) (lf 7453250299084138692628) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309933) (lf 16779116648) (lf 3309933) (lf 3309933))) (node (node (lf 61026049810447) (lf 9371756731943835041836) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432137) (lf 2105414) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 137454792048662) (lf 136905775308983) (lf 136905775308983)) (lf 7526983229984559317008))) (node (node (node (lf 44531361898509) (lf 7527091320773662916632) (lf 44531361898509) (lf 44531361898509)) (node (lf 11584834534455803985946) (lf 8043708259921224646714) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6241820701) (lf 882782497476739084) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 1062977062656868390) (lf 3440913) (lf 3440913))) (node (node (lf 51129237069845) (lf 6863008536317934354460) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564849) (lf 725164212334313492) (lf 1564849) (lf 1564849)) (node (lf 15705358564) (lf 1044942872669356046) (lf 15705358564) (lf 15705358564)) (node (lf 3547567) (lf 127557442535494) (lf 3547567) (lf 3547567))) (node (node (lf 10920940896786848227364) (lf 8043744273325080887326) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 100344827939109294114947140) (lf 141298653020198) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855504637150434525356) (lf 9932685332) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408249)) (node (node (lf 7583703087) (lf 8043735273822407524396) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530389) (lf 127557443002472) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410315186360) (lf 93468823470106) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 7600959357463881646096))) (node (node (node (lf 46732801122309) (lf 9371864807339775852568) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094074925) (lf 725160913262510092) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 1126010966912876556) (lf 6376087631) (lf 6376087631)) (node (lf 3244315) (lf 115460129996842) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615939724) (lf 8043708243428550230044) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 42336097181701) (lf 90162369667094) (lf 42336097181701) (lf 42336097181701)) (node (lf 66527500509225) (lf 127557442535438) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244363) (lf 137454926282822) (lf 3244363) (lf 3244363))) (node (node (lf 128655344124075) (lf 9150368779262130241576) (lf 128655344124075) (lf 128655344124075)) (node (lf 8117504253868195217548) (lf 17249026086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735727) (lf 84667093172246) (lf 140203907735727) (lf 140203907735727)) (lf 3408255)) (node (node (lf 16174686353) (lf 9150485876150976970798) (lf 16174686353) (lf 16174686353)) (node (lf 135254427492562) (lf 17248911468) (lf 135254427492562) (lf 135254427492562)) (node (lf 1153060609606910140) (lf 8707908122574102265882) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 6420178589958019465240))))) (node (node (node (node (node (lf 4630618117) (lf 7600770210677578252312) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 8043708253324154880046) (lf 1482805) (lf 1482805)) (node (lf 5973401625) (lf 141304023335022) (lf 5973401625) (lf 5973401625)) (node (lf 1720445434923434078) (lf 129752707727386) (lf 1720445434923434078) (lf 1720445434923434078))) (node (node (lf 117110136348821) (lf 9371900836136794882072) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107741) (lf 1157515273583230988) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 135254024224780) (lf 6376054815) (lf 6376054815)) (node (lf 3522845) (lf 945866983831322666) (lf 3522845) (lf 3522845))) (node (node (lf 52228882915351) (lf 9371927859933582409756) (lf 52228882915351) (lf 52228882915351)) (node (lf 117111747322053) (lf 14093918230) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803301) (lf 1062977062656868366) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457357) (lf 14094516298) (lf 3457357) (lf 3457357))) (node (node (lf 33538124898317) (lf 7896017203845363302440) (lf 33538124898317) (lf 33538124898317)) (node (lf 43435743043599) (lf 115460129767457) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773452463) (lf 1071946878649925654) (lf 140203773452463) (lf 140203773452463)) (lf 5829855753602429288464))) (node (node (node (lf 15944059559941) (lf 9371702677753190219800) (lf 15944059559941) (lf 15944059559941)) (node (lf 3691307031) (lf 7822320306140008218676) (lf 3691307031) (lf 3691307031)) (node (lf 52232909840411) (lf 7231790286609372577804) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105593) (lf 7453367401470543560740) (lf 2105593) (lf 2105593))) (node (node (lf 10330428900450345598996) (lf 9297870667660967264284) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8523341879) (lf 141303754096652) (lf 8523341879) (lf 8523341879)) (node (lf 778321) (lf 115458653192206) (lf 778321) (lf 778321)) (node (lf 3457321) (lf 16778608682) (lf 3457321) (lf 3457321))) (node (node (lf 1319071) (lf 7600869293167915466782) (lf 1319071) (lf 1319071)) (node (lf 57729259987013) (lf 909815645750247450) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 135249862508564) (lf 16040943787) (lf 16040943787)) (node (lf 3408225) (lf 135255769628780) (lf 3408225) (lf 3408225))) (node (node (lf 6936768500368374268044) (lf 9371909852132142661672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965263) (lf 1157555959272161348) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074449) (lf 1044946171204288534) (lf 132507192074449) (lf 132507192074449)) (lf 7895909104260166680592))) (node (node (node (lf 918828892453732493) (lf 7895990173451506008088) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622839) (lf 8043618185729653817398) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 8781388846397831544844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 130852890460196) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 7527055294175667142684) (lf 102815008792731) (lf 102815008792731)) (node (lf 516145) (lf 141300800765966) (lf 516145) (lf 516145)) (node (lf 2105565) (lf 11006148622) (lf 2105565) (lf 2105565)) (node (lf 3424565) (lf 129755526299716) (lf 3424565) (lf 3424565))) (node (node (lf 125356406571173) (lf 9297996769550045495326) (lf 125356406571173) (lf 125356406571173)) (node (lf 1053962173398221003) (lf 90170758578212) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 130307900154029) (lf 7453367392674450538516) (lf 130307900154029) (lf 130307900154029)) (node (lf 3309935) (lf 16779165806) (lf 3309935) (lf 3309935))) (node (node (lf 131404458746027) (lf 7527172396562072010796) (lf 131404458746027) (lf 131404458746027)) (node (lf 16174948497) (lf 17249026118) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371723990) (lf 8707601877799440515098) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 8855148803294062952464))) (node (node (node (lf 11879456909) (lf 9371765728147973521432) (lf 11879456909) (lf 11879456909)) (node (lf 138001260044443) (lf 7822338331533634011208) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853197) (lf 1107993269868462092) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 2015270) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736230924) (lf 7379535384781250838556) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 88520618721300) (lf 1548449) (lf 1548449)) (node (lf 15906676901) (lf 111055641034766) (lf 15906676901) (lf 15906676901)) (node (lf 3162439) (lf 16778936390) (lf 3162439) (lf 3162439))) (node (node (lf 1400875) (lf 7379472340983537303592) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 17247551526) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574799) (lf 14094073876) (lf 69826572574799) (lf 69826572574799)) (lf 3187075)) (node (node (lf 7583703081) (lf 7600869301964008489006) (lf 7583703081) (lf 7583703081)) (node (lf 121510330671253) (lf 2105554) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204578660539) (lf 107762474844186) (lf 140204578660539) (lf 140204578660539)) (lf 6346382606463792283672)))) (node (node (node (node (lf 1253521) (lf 9150296712871999160344) (lf 1253521) (lf 1253521)) (node (lf 33538661720085) (lf 8043735274921919152174) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901657) (lf 2048161) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889967) (lf 882795691481808932) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 116560313417877) (lf 6420178592157042720796) (lf 116560313417877) (lf 116560313417877)) (node (lf 16980091067) (lf 88520081850380) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 1126027459587538956) (lf 14967070935) (lf 14967070935)) (node (lf 3522847) (lf 1107996570416660522) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550798358) (lf 6862963501421172195358) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 116561924391109) (lf 2105366) (lf 116561924391109) (lf 116561924391109)) (node (lf 132506789159081) (lf 1071986461069115406) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539279) (lf 8781713139655863271498) (lf 3539279) (lf 3539279))) (node (node (lf 90673421238059478307651596) (lf 7600959370658021179432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61029271330831) (lf 1071950180607967274) (lf 61029271330831) (lf 61029271330831)) (node (lf 9372026984762366017710) (lf 311318) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 7526956208386795044880))) (node (node (node (lf 42333143932933) (lf 7600833261072361553944) (lf 42333143932933) (lf 42333143932933)) (node (lf 135252682408119) (lf 7822338320538517733428) (lf 135252682408119) (lf 135252682408119)) (node (lf 138003542139091) (lf 8559955859918876213260) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 1126007669988556836) (lf 3195139) (lf 3195139))) (node (node (lf 12416393365) (lf 7527028272577902870556) (lf 12416393365) (lf 12416393365)) (node (lf 12819325111) (lf 88521021014030) (lf 12819325111) (lf 12819325111)) (node (lf 1056857) (lf 107756703105038) (lf 1056857) (lf 1056857)) (node (lf 3244331) (lf 135253084127300) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 9297969747952281223198) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1044923634571608090) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 7453223277486374420500) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 137454927102062) (lf 3514795) (lf 3514795))) (node (node (lf 8707709974640019669132) (lf 7600842279266732589100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965257) (lf 111061479538758) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464107209818288) (lf 127557442535446) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 6198817656675055681552))) (node (node (node (lf 43433863667727) (lf 6862999526919656341528) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622825) (lf 7896134305132256542774) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 7231889365801174908940) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 11408850982) (lf 3244301) (lf 3244301))) (node (node (lf 119857371906203) (lf 6862999529118679597084) (lf 119857371906203) (lf 119857371906203)) (node (lf 499745) (lf 130852689133582) (lf 499745) (lf 499745)) (node (lf 1777825) (lf 115460129767438) (lf 1777825) (lf 1777825)) (node (lf 3350935) (lf 115462277513286) (lf 3350935) (lf 3350935))) (node (node (lf 161631833538599) (lf 7600977379558972555294) (lf 161631833538599) (lf 161631833538599)) (node (lf 128657491869899) (lf 1157554857613033508) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104396091565) (lf 107762072190996) (lf 139104396091565) (lf 139104396091565)) (lf 3441009)) (node (node (lf 1071961176731410602) (lf 7600977387255553949740) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 14363033811) (lf 13556596769) (lf 14363033811) (lf 14363033811)) (node (lf 1144050110474928310) (lf 10335076378) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 7600833256674315042832))) (node (node (node (lf 15944596496389) (lf 8043618169236979400728) (lf 15944596496389) (lf 15944596496389)) (node (lf 1126003273486385306) (lf 88520082333708) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16980353237) (lf 9395814412) (lf 16980353237) (lf 16980353237)) (node (lf 3326231) (lf 945863685296390186) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 7896044218846057807900) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105529) (lf 1062938032678469652) (lf 2105529) (lf 2105529)) (node (lf 16577798375) (lf 16509353998) (lf 16577798375) (lf 16577798375)) (node (lf 3342663) (lf 135255500324934) (lf 3342663) (lf 3342663))) (node (node (lf 163831125213227) (lf 7895981175048344272936) (lf 163831125213227) (lf 163831125213227)) (node (lf 130305886871693) (lf 141302814277670) (lf 130305886871693) (lf 130305886871693)) (node (lf 1648379043718479918) (lf 129752305074196) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3416479)) (node (node (lf 11879702673) (lf 7822239238048180518958) (lf 11879702673) (lf 11879702673)) (node (lf 990910679573102740) (lf 15570575464) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1135045110511911098) (lf 1062934181703106586) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 7600761203478323494936)))) (node (node (node (node (lf 1646745) (lf 6420223625954293252120) (lf 1646745) (lf 1646745)) (node (lf 103366442524836) (lf 7527091336166825705524) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564384921) (lf 76970511679500) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099197104318) (lf 1044925280483065892) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47832447000599) (lf 7379409283991684235292) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 1044923633632083980) (lf 12684992669) (lf 12684992669)) (node (lf 14967038159) (lf 1126029658610827276) (lf 14967038159) (lf 14967038159)) (node (lf 3326245) (lf 14094254122) (lf 3326245) (lf 3326245))) (node (node (lf 122056529404058) (lf 8043555122140730982430) (lf 122056529404058) (lf 122056529404058)) (node (lf 47834058006599) (lf 738675003700289562) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579047833768) (lf 137454926282766) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3539285) (lf 16510435402) (lf 3539285) (lf 3539285))) (node (node (lf 103915460059301) (lf 7600977385056530694184) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071978771065200842) (lf 17248370730) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9372022478413690945710) (lf 909834881834975254) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 9371630615761105649680))) (node (node (node (lf 95118293082253) (lf 9371720692151699734552) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825639449) (lf 7822347327737772490804) (lf 3825639449) (lf 3825639449)) (node (lf 138003676356819) (lf 1125981280098484236) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260675) (lf 11006427172) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 6641602571436743295004) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 17247289358) (lf 12819292335) (lf 12819292335)) (node (lf 106390194915959185433296928) (lf 180238) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440941) (lf 111063828348996) (lf 3440941) (lf 3440941))) (node (node (lf 1315079681179164676) (lf 7379535385880762466334) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1663051) (lf 10805788698) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 9932423188) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309929) (lf 129757942218856) (lf 3309929) (lf 3309929))) (node (node (lf 25841409253391) (lf 7527082324569524437036) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448521) (lf 130852689133638) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672215) (lf 16510500886) (lf 140204444672215) (lf 140204444672215)) (lf 6715326490739862650896))) (node (node (node (lf 1216014783430770703) (lf 7822230218754297856024) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228341803) (lf 9371900852629469298742) (lf 4228341803) (lf 4228341803)) (node (lf 6241869853) (lf 8560054939110678544396) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 573478) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 7822230220953321111580) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 16777486350) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1892581) (lf 107756837699598) (lf 1892581) (lf 1892581)) (node (lf 3473729) (lf 13556596806) (lf 3473729) (lf 3473729))) (node (node (lf 57727112241189) (lf 8855364983772758523934) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 17248321572) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 115458653601812) (lf 139104127393965) (lf 139104127393965)) (lf 3539313)) (node (node (lf 3288719405) (lf 7822347323339725979692) (lf 3288719405) (lf 3288719405)) (node (lf 1531274456747122708) (lf 141303754604618) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 13872528070709319761976) (lf 8560054946807259938842) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 8855220860888101011472))) (node (node (node (lf 46732801155093) (lf 9371846792941266337816) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124077) (lf 16778535041) (lf 4094124077) (lf 4094124077)) (node (lf 16980353181) (lf 8781559983183671934988) (lf 16980353181) (lf 16980353181)) (node (lf 3473689) (lf 1107993271881728042) (lf 3473689) (lf 3473689))) (node (node (lf 6936696433977169445004) (lf 9297996768450533867548) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445588753034933305504) (lf 17248190484) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642313) (lf 1071967769371164686) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539273) (lf 137454792048710) (lf 3539273) (lf 3539273))) (node (node (lf 1053944579064430763) (lf 7822203205952626606120) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 130305886822541) (lf 16510099494) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058063) (lf 16509992980) (lf 132507192058063) (lf 132507192058063)) (lf 3539325)) (node (node (lf 16174686381) (lf 7600959373956556062766) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415315) (lf 1071986461069115425) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025498287898684) (lf 1062964971116003354) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 9371648634557661675544)))) (node (node (node (node (lf 13490266257) (lf 7527028270378879615000) (lf 13490266257) (lf 13490266257)) (node (lf 846777897163456660) (lf 7822257255745224917044) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16711885001) (lf 1071933684510212108) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 765702101304426532) (lf 1056889) (lf 1056889))) (node (node (lf 1252047979033116695) (lf 7895918118056491204636) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341807) (lf 9395511308) (lf 4228341807) (lf 4228341807)) (node (lf 14966972575) (lf 16778362892) (lf 14966972575) (lf 14966972575)) (node (lf 3260711) (lf 1126027461600804906) (lf 3260711) (lf 3260711))) (node (node (lf 270367) (lf 8043564129339985739806) (lf 270367) (lf 270367)) (node (lf 179226167328839) (lf 765700457674129434) (lf 179226167328839) (lf 179226167328839)) (node (lf 15906726091) (lf 882786895388655636) (lf 15906726091) (lf 15906726091)) (node (lf 3490139) (lf 15570976872) (lf 3490139) (lf 3490139))) (node (node (lf 130303739125901) (lf 8855364989270316662824) (lf 130303739125901) (lf 130303739125901)) (node (lf 130856783577295) (lf 107762944622660) (lf 130856783577295) (lf 130856783577295)) (node (lf 111225898279995991730552880) (lf 573462) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 6420169578360718196752))) (node (node (node (lf 94568470151309) (lf 7379481339386699038744) (lf 94568470151309) (lf 94568470151309)) (node (lf 8120639513) (lf 7896161325630509187124) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855819) (lf 115458116337676) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326211) (lf 14094204964) (lf 3326211) (lf 3326211))) (node (node (lf 1270046982769180699) (lf 8043555121041219354652) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325167) (lf 4697890830) (lf 17114325167) (lf 17114325167)) (node (lf 2105567) (lf 90162503909390) (lf 2105567) (lf 2105567)) (node (lf 3522863) (lf 1071972173189333060) (lf 3522863) (lf 3522863))) (node (node (lf 98967590600869) (lf 7896044219945569435678) (lf 98967590600869) (lf 98967590600869)) (node (lf 181425459003467) (lf 90170758316068) (lf 181425459003467) (lf 181425459003467)) (node (lf 132507057873101) (lf 945849390168621076) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342701) (lf 130857722298476) (lf 3342701) (lf 3342701))) (node (node (lf 34637770711055) (lf 7527109346167288709164) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948557) (lf 16510099526) (lf 16174948557) (lf 16174948557)) (node (lf 140204310323415) (lf 2015254) (lf 140204310323415) (lf 140204310323415)) (lf 7600770206279531741200))) (node (node (node (lf 10035244966473436872716) (lf 7600878297068635340824) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 103916399583387) (lf 8855419042361449857082) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369933) (lf 7453367388276404027404) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 15570108454) (lf 3457297) (lf 3457297))) (node (node (lf 33537051025421) (lf 7527091322972686172188) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564833) (lf 1157509776561881108) (lf 1564833) (lf 1564833)) (node (lf 15906709733) (lf 1071964470836232206) (lf 15906709733) (lf 15906709733)) (node (lf 3178821) (lf 129756465823814) (lf 3178821) (lf 3178821))) (node (node (lf 11879653541) (lf 8855419026968287068190) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 107756703236129) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368015970476) (lf 135249862901780) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3424633)) (node (node (lf 3288703017) (lf 9371900847131911159852) (lf 3288703017) (lf 3288703017)) (node (lf 121510330785989) (lf 129756466258028) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315055288) (lf 882790194058133530) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 7600977371862391160848))) (node (node (node (lf 10182981059645553156100) (lf 7822347312344609701912) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4094074909) (lf 693631310643806220) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 1044950571666964492) (lf 8523604059) (lf 8523604059)) (node (lf 3277083) (lf 1044928579018211370) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615890572) (lf 8043744272225569259548) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459212463857270853) (lf 93469293232150) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621361844068098088) (lf 130855977467918) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260747) (lf 2015302) (lf 3260747) (lf 3260747))) (node (node (lf 1417261) (lf 7379508369780556333096) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 882798996258062378) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507191861423) (lf 10334978070) (lf 132507191861423) (lf 132507191861423)) (lf 3473791)) (node (node (lf 450613) (lf 9371846805035894243374) (lf 450613) (lf 450613)) (node (lf 135254830153943) (lf 137454792482924) (lf 135254830153943) (lf 135254830153943)) (node (lf 1153060609606779068) (lf 8781695098869074690074) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 6641539518842936737816))))))
set_option maxRecDepth 524288 in
private def p24447 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158c07345d7896e175c32187288d231a445bc4fbb86660c423a8cfbb026d198e32486628d030c047dd81348ac71a043b786728abf19143a845198ac613642af45178a32135c28b46f38ea61bca7e5c2f91f891aa632486a89f93058c0a14fc7863a0c0c373c6df0dcd3f1603683ee9f8707a41d985a08bf30a042fc4fc1850e118c2eb85f91f7f1d743b6c76f0ed93ef6359814c9f771a54371c7230dc519ee3b087708b2b192433d45938b2a136c2c940c385d20b84061826c9f7313c42c64fb78c4a188c2f48443018527be35189ef06391276311849d09a9230628685e2850b0a1413d827711810a1645c828511ed046617084bf0231154e2a984dc9f273e4c30645118c4e14427dac129051a0abc17b4fb3856e08a27d8c4e902893e86026804b0ff90d0e1db84911f563e8426a83431f5f106418a4fad897e130417b45b38c5216ca7d5c46508ce0c527d4c34307313e9e403804910851b4e36982d69f4b166c2b74fa38346051a7d0c3b707313e7e3058f939f260b5a3afc6490e61190e321875e9f3b12dc340876f0e4d3e6e3698f998ede1ad23bcc12908ea00f407e47118ede1c42396c6470e5a12da325c4b70e4a192c3bc860a9f2f12ec1cc47098e5e1c22118c2311f2b0b5c5de8f938da23e463bd87788ccf1da43334f8f883e178233ec7590cf93e3627083129f1714ac7c4c26502f9144628885e29f0f14742ae4f8589d2051a543ca87150a0bda363c7610d8d3e0e29584dc9eff04ec7bf4f8189be13727bfc291042d3df627384e906f5045609381149ef7147426e4f79870e0c6a5adcb5b16ba0bda7bbc2af04d13dd62f7862508e6180a582c33d160a05ba7b9c0571ebe1baa7b8c5231ed13dbe2938f6989e213727b1c0571ec31a747afc7590ca93006296834e97fb183c27885ce97e30f8c1e74bd58a461372306c61b091218325dec61b0c192ed63b78680974f18842cf8b4f85ae1d443a986d696730f8c1e84b1b896e1c6c3bd87249623066401f4b0f8d561ce63b3873895ef2c1419f4af1836e2e34356816c8d3f1a7c335c7450cd52b7e37e831a8ddb1c8c3764ad597f20d02319c63300012b360db81708d67156c34c46418c821aca563c6b10c7b000431dc63d0c752b0e1a08aa3960a05c250aca150635030e0618c0a94ab190435140c3818613c43164a4d8d460c7c4f7c6410ddd194e3b486528dfb1bb439186a08d371d6437e40c38c4a188c34d80c30bd1267e00681388d2f190434b40c381862f9a46fc0d9000600d237fc17f0d8300047b181388c7306e40b646358382053a061c0c30c5a302a318c327063518b6313862305de0b8411485c880ff0364001807e81871b0431882070d3610fc31286230bd63d7c26382e905ea108c60080c30c6a18b407e84d705de0b8431c822b15aa14bc26384d106fe0ba417a80fd16722f545518af706b2036446f46398c62081c34d843f0c4a188c2f58f5f08463004061852f098e134431a862d06fe0ba417a80fd09ae189c25f83970dfe172c58783f10792023c1038629028a051c0a88173029a267c34f86390cd6027403b8af68dff135c2e283cf15aa2b32318c69b087e189431185eb18021bfc26b8253099a12fc1e783f107fe13bc31886c1844e2c3a318c205154e1b040e08631158e2b0c3748ba6933f29344f7856b14a91bfe2118f5f1802030c31a862d079214bc26384d106fe2b3417482f501fa135c3138623097e0bbc1708adf0dfe050c0b983970452172c4cf4adf89ae2b560a2801501112b3626b84cd098e0fbc566801906212b3617782e904320512553c205029e3d4436046ff82761bfc0bc499f8a5e131c268837f17ae2b54553838b03820d6450046ff85e60b840e84691844e2c4231acc0b17aa18a426884bf05e60bbc2778397177a05945668bf1070a166c4cf40c381862f522adc7670d21030e26b82530c52189406183510ab518b617982e103322b7a061c4d70c52189419f86f90df61bf437f862d0c6218d431c86910dd218cc33f80c30ab715645fe40c389ae18a431284d1098e0bd417782e901863d8426b84d1098e0dec1f183cf06260fc4190831d1769030e26884c705e60b84061837f15e2156c56fc1d102f1156e0cc8b4f00120002061c6290c4a156c0bf819b033e030c58d8adf0012082c09c40c381862bdc06c8aa28c9b1d9c3264f618ab6066c0cf821701fa0df41f1808e8d871d143614bf980021bf45cbc7590c652e367a8814a96af003409a4b338e020d02582c6b10e031c8c3804acd96ae055c5f8469b8c4a188c28e85290a563da42f68b0508461a6c5998b8d17f22b341a087010c7a1ac412d8f60959b0e2c566469b8d362e5a7b6c3851ed70d045c2c31f142b3d6c37d46df8ece1b7a34dcb0505c20bcc0e58c010846136c34d86230c4e1724605469b83722854318869b165308840a74a158d5a1bec0b6833f0c52189429a853714292c1626d86270c462ca45c28bcd03722f5c2e385c907e20884582814f0d3e18e4335809f02062b1a7b4c52b1ebd3d9e09b8f6580023d8e34887670c553d865c68f4d17f13d7e17482e104d13d760a78f5302e13d6e3b486e88d5f1d643574f59829e18d434e4f5783723d347aac14f1ea71ab47a8c7690d353d3e1c2831e9e9b06e40b84ba7863e0c741c2832117da0c4c1938ba69e970ebc0f384fb0b3d) (q (ReplayFast.packedGroup 6 0x1d84378471b8ede1c72382c76f0e091b6e3bd871a8cff1d1433f46658e8a199236cc7590e75193e3ac864e8daf1d9c39944b78e6212da368c72b096d1a9639484b68d471c9c25b463f8e4a12da16bc6d905ad18ae36b82d6800318ac000462f8c7e00021d7c62f0001043e08f810e8223047c0884063824a018a089c11f0225079e1d781e68d2312447d446258c4a3fea32bc6271f1d18de0969000878b04b41e2462d824a2592314c6211f85188e1248f7e81f704a407d406b825a01aa07cc12901f103de09480f681fb04a407e411b824e046a2d8c6290b6116be31485ae8b5b18a42d645ab8c5216aa30cc6211e9502ce09580b28c07189430145e38c4e178a30bc6230c31178631385e08bbf189c2ef45dd8c4e17722edc6270bb5045e09381168c2b188c30b46018c4618522ffc6250c0117f631285fe8bf718942fe45898c4a17ea268c12b1fd1133614b8778898f1d8435244bf85ae12dc3af86da87431b4416b439b85ae1b7436d41d3874212f41cd41cd839a0b740e940c38186302a17ac521033e05ea179c63700010ba6133817c85c3003418140c3818618b2115cf63029d04663918656818727f426884bf05e60b8406181c916de04647f0839f16ba25ec55b89ec82332ec4061cbe713fa136c26884bf05e60b84115839f03a205f408c897d13f62f34061411989b60b84179822b03a205f408c82e904ce2c02177c6a306821b3c38142e985c2046427784db05e608ac0e8817d01862de208cc4db13fa0b84179822b03a205e425f84d1073e046417a82ef02ca16240cc806b16ea0064174900d12450ba631486270fae07043ee8bec84572f9c4fe84db09da13c417485890456131c5e68b311781131e27684f105d216241158be7099a12fc1ff83d3164a2f9c4fe84db098e12fc3488fb708991a465b3838716d5162617a84bf05c2046a115c11905de0b8411586290c4e133425f869107fe005400c8a5314a224cc42f8a4f1492025427b8b0885d313c45f384db09a2133425f82e905c20e642c48bb902fa09b41ff900e8fbb1f8c02487dd09ee1f823f1c95709ee252a3ebc95900921f8a08cc7d70232282c5b7cbe709b6189431182e905c217ac2f4844304d1282e580892392462dba4bdcbc7071a301a08cc2f305c21f5c4fe81c917622d744bd84f517ce136c26884bf073e282c4be8bb9179a04625d8c4f1200a2c965dc8c108faf0b8417987d703a213c45928b7896630e1c5eb4b2585c20bcc3eb8fd503a11f5e4fe84d1097e40543eb8b7909e213bc1cf89fb14162dba3ebd01509b605f45f389fd09a212fc7db80c30fae0e7c5e6897d1416248c580c4ef1821248e5f384db1f6e2fd23ebc6290c46134426684bf09e2164c1cc83ff1761046625f84d113fa0e7c17a811900261f5c505891d1662040c58447d785ea27f408c86290c46301c1c687d7164a2c040818922a02b2dd47ea89fd03822f9c26d8fb7180d3f562788be709b63edc6084bcd88820d3a5dccbe709b61894311843f0bd12ec65f382e905c20f4c8078b91887e09b25b9c00d0609282e314862712ea282c27c8a0892f7189c4bd49fb96ce0e345b9497d97622f345dc497b92f627ec4be84f712e12d765ae81b703822e425aecfd516b9404e18f90119eb61ab25d8c38b071a2ec25e6c38717992df618f856f162b1d0c375471f8e3e1cbc3c04adf95be053a509ca130dd51d0e3ac874292f718a4313897a95b7053c31dc0010c761a8255bcab716f92b2e0028134956f089c58a4a138eb21d0c2b849fd89b62b6c55b8fb7159527ee27c84fb13f925ee509897b09fa27ea807c44107a53d667ac87428ed30c7c374c0010dd21da4317500d8c52189c5058a0909ee27da3a0c7690e81402e526814ea0130fc418f492189ae0c423ebc5670fae012c4904af7864e0c023efcaf702dd1f4e3e987df009e1ef2803c04b009a247a802c4d1097e0e648024b978206195602b8001172e1952802c6290c460bcc17081c90b25400e0908073047602b20f3c62103ce13ec2d0500183ea01aa7ffc56f067a1c043a34fa9876a3ea27fec3bd08ce13522cfc6210b3d0f161e2806a9ff711bc2ff40ff825203fa7fcc1f503593fde14385f69f7713847dd4fe9848a3fa27fac4e506213fce25c84bd06fd3fc62098497076e13527e7c2fb07560d82347c4b71f9e044a194c40905f60ca2324c10f085219243474fef880e02540544fed824a00ac23080e69fd70484141802901cd197e11f840f096e197c0544fe9882e02ca4f7c9ef02993f9e187831309ca0dfa11ec23d02b93f961b5804094cb01cc22e85628cc31cbc330496583d20ecc03049498eea1a163978684920f14b426e48f99292241c47c80bd115125264b28949017229927f1c30707012d3e5a785a092cb02ec05b89649fc30bbc17082289fbf0a1c23185f51f7e174a7eec4e31fb713bc26e4fd989d20c527e8c4e906253e6e091846300e23f42353c7530d4d158e09185628ceb1d8433a46d58daa0b5a35acf9b05ad196e35a876f0cb53f5e09180ad00ca1c5633a87610cb9191e32387149fab06f45b94f9d824202e42408f9d01c93f4e11f85d3015a1d8c33cc72f0cf13f4614380e69f9f1a243924721896e197e33a87610e511916322865e8c93192439046898ef61a2233dc67b0e25285650a833c9f9b139418a4563815a) (ReplayFast.packedGroup 6 0x42ca822c1a5028d1f0e232848f20891e4e066846b01fd06be3e180930f2506ae0d582e5035d431e26f8fa8a18b0e1c3b4465186ae1942861c2eb05c609040a2813f09ce06b2318c38d0c611c560f483b30b3d100611f840f01561c5403143fd880212ec1fe4921847e174a250c4a1023518961b58920834706840d1826e852b0a5431250c1882a176a85fc36f034a010a85ec19902f542d60cc90b4a177066c273855ca173091c13750b789c613bc7c150b582f205ec8299098a16707bc03550b18332066c1c050af8a5a0afc15a817ca15b13a42969097028e050c0bd8289213942ae296841988320d2a854c58d214f165c7ecc1f10b6510662748fd9069a0c4420c849108ca0edc1384413891e104a852c59b0a71428e1228228a133066481790932132051a850c1b302f1426e0bd81790286051c84b8289213542661449098a13f099c069509d8a5a41ec0bc909b856242660f6826ea12f051c1248142a12b05840a25093833240bc1248146a1230f0c2d8505b842a416a847c14305220512846c521032e05ea845c5c90b9e10542f147378e6e140a844c49707a5421e21f83d2a10b05f414581788827104c7da508387160d02840c2470bc50986130817aa0ff0ae483ec49b023541ee296817aa0f304b40948040a0ef09ac066507584ce0332404c12d024e04ac440879300962022839c3b90afe07c42d85071864e140418d87378dda1cda337c09f063e19bc377506f882241b624b8270a0d713c430785c6a0d3089c8025067852e03ea832c529069916ee1238bb90bc616ec58050638b7a2ee20f1c53303c5418620a85e08a23093c288505f88c641763b685f6847308e42e941e383c616727fbc3691fed15ce2a085730b5d416e0798088a0b310842f15057887e0d3282ac3770621414e0bc82b102f53ff627685a30b213fc6233846d07a13e062d1855c960314747c040c381862c02598c0c316613ed60618ffc89ab030c7f8434381860d0a17bc0c31f6909c606184d484df030c17b421d84de0b64138421b843a0b8c10d5011a0220c6a828c35107060d2a827c73912c5413605c88f68ea31d44181504b891a0ab43255049913e024c3f8504791f6254405b8a5a922f110c067490f911a245c05d890ea08b0f2422450438096012452950418a56099c0bd503f86420c6a174c52b05d11ce653180b712091be639c86f8a07b3e44305503b801a0c02022c0e9008940e6074808ea06f11041a6503582062ade0b88ab700ad40ce1b5834aa06306a401f4a15870e2852817c199028540b609d81a895472a8c19e502b82ae052a814c3010dbe1aaa340c00d0d01409e13382f4a04b146c26e4a5394a60cf2811c52109b940860818056a03f05445ab501d82ae053280dc1c102954066290819f02f1405e3b686a296672ccc35850158e9640367c88bbca00b18ec0a650038a3e0dbc1a55001864e0c04373c6e706353fee27384dc9fef147c1a54fef850e118c3ba85f69fd3091c2f04fe188860f42374c6e906353f7e19085149fab0e1419e4fd38eda1b4a7e7c7430d361abc1c581bd181605b27e1c355060a0cfc7e0c3d508460f427dbc0d9006a193c3194fb387aa0f3a7d4c4ed09b93e9e1f88fa188860f4a4a5c17f12950306179867f01812f062f885eb08d22f0254aca9515260bda596cb2d16560bda7cecac702d93e3e1df85b29f1b10740594f7f83ee16ba7a5c69b067d1f5e0bf87d698230f0431b4a5394a61c0a605c33d0a6a15ba603c6410e912fd61998f8c97db0c141ea83d08d871b0c1794be79eca04d25ebc5f10bd20a3c3014bc788a20c125e0c2950c052ee612385de96f32de40204b5d87a20f3c187843716b91d9e1c3876697630d4418747678ece0c6a5bcc29703511926240864896eb0f544bdc97b06092dbe1f083d096d7108c5b3c3f107a52d7620983fe966310bc21b84d4964b25ec1804b09877216ba580c0cf025203c426a4ab782321ac2532c32105fd194618080330ca21b92529c64102d929460de816c8d1b1a3416b4a4988460d02505c1b7029d27f67aa816c93f7094c066497d89c213724bdc6df00012596001863c8273061409c4959836e05b2491c4e902fe248c4a5c1510285248e1a8853506220c8428048c1870e2e1419e409d813a1f8e33582f28fc308540a347dd88ee0a6c07f47d784a605ba3aec75d0eda17d21bac37506291dee5a084be8ef30a64301476f8e5a1e023b3c33d0ec30c841a883108ebf0ebc7ad831c8eb303a40694753870e0c7a3a2c59d0e77157c3684231854e08c2324c11f0c911cce30e8fde8cbf048c32f47318c3a3f02397c61f1fa51cae22b8f9c8e53090c7d9472788162992392cfa11f4d1c8e205900286530eac194471d82463fba386c4591f9d1b7630e8ff68bf3187c2fc46278c4e23022eac61f0ba9039609080e481c7048407140e78242039a305c61b0c15181e30d86068c13186c304405f824a017a2e9c61f0ba50196092806480c3049403045a18c421682056c123015902a609180a8814f048c05340ab824602aa2fac61d0be917de30e85f68b3b18842ce46cd8dba1b3235fc6dd0d7d1af636e86bc8d0f1b7434346f58e5e1c32367c72f0de91a36397868c8c5f1b3c317466f8d9e19ba328c6cf0ca119b6391866c8e0f1d4c38346b98ea61ae238cc7610e311c4e3b087128de3))) (q (ReplayFast.packedGroup 6 0x8f60968129021a02e43d087eb024e0b1c1568109020a0aa415288f9118a23743b7858311e6445c1d98400821b049c094823d1282043452f85f3055a0aa447c876f13e517ce094823d11e2049c4a084d305e2043452f85af22421ce414384630aca04ac43785f314c2103c11f890d025a1f6c08e892111f212345de87810f061cb41cd83a903b629742bf89f29243134c17885af025a1f6c0938941023a1dbc2bd89f314ba076c24583a9097d1d763ae85d4821b04ac11e886f0be62984486812911e204b43ed81271282047417384c90cbe2482054c10d076607a425f82d701ba038433086790c5a040c054410d83d2043232fc1e9081e08fc143865f021b0434085810705ae198433c91128cbf0a1c23183b303d2103c11f84bf096e042408286630c5a036432f45f3921a08f4095886f025223c409687db024e2504267811d05ce13242f9823b0466262c523910d0b06297c47c83b30c06144439c8a5908c61034825490d847a049c4a0812905ce132430e89208be708f44b0892b0be604ac437812911e204b43ed81271282133c176811d05ce132417882d70da61b5433088d90eda131c52c890d1316180c2f1873909ea142c23186dd02ba297c09783b30a6601944e280250361243611e8961125617cc4864961824e250409482ad054a23e42c18a46925704a411e88f1024e250417384c9050e24863018738921b04ac437812911e204b43ed84cf023a0b5c46c851114b1236633c8661081a24822f9c12d0fb607940f4898b221a297a11ec12d024e0474094880b0be602dc13c87c5047a12942578407081a103c4ae894d12c218042db88f911b2240c1cd81e503d224347bf895e9207133c093823b0a22243246cc7830c1516de26782ed0b6e177a300c12702520a7415189350ae7160c47c423d824e17cc05b812d0f8a09e440582ed023a04a41738573121a079411d860111f223644af86210766182414e89350b06258427c89031fae019403680710cba24ac263823d025e087a481c23b03ca049c09482e705e2009401480d9121e02b40d88677025e1a9c11e46098476079416b86090cc2240a46cc12d024e1f1408e84d305e216bc2bd876f12aa247c1d49007053e29c43464601901608ec0968127016e1f140f28279023a134c178861b054618241cd82d701b21e0c3308065094e0ecc5de895f0aca16ba2b9c1270be602dc09687c51016047409482e7099223642b982c5046608fc49a8961221a257c1d9858311f216e42de895d090a182c3c0872d0c06443a2dcc4cf1771160e26785b9177115ce2f980b7024e04a42b9829f053a0a8c48f893511f244844b1911f0b06448c26082df0bde1802891c1270b721ccc4b0511f89820bc416f911ea2430b9c2648602a23f18540e590cd8a5617ba3b7c4d305e215f42d745738be602dc46c812d024e1f1408e812905ce134c26482f1219a07840ed81e9121e247c4af85730b5e3dfc2b2857f0afa25344aa88f90be20ec424485ff177a443c3b750cd8be602dc08e88d904f20e6c3bb82e70992180c2f98279016e049c88785f512c53dfe26982f10a1e16ca490c3b1120b02b4481c0d900c9236609386210c3e257c88689608e3314a426e45f382520b9c26485f30c062412304c1e5219a02b22f9c12702522284150812d0f52202c26985f304f61c64481823f081e18242f6892109ea23640f081db03d222fc46689010afa3dfa46cc40f047e187408e88d8924308fc30e8129025a1ea408e84d305e216cc48081e907361d94207892091b30e6c3b285d48eb7190c2ea46098c3a04a409687a9024e047426988d909ea17543ad87651f220e6c0f081db03d222fc46689011efe15f42b2860911f123665ff861d025204b43d4811d09a60bc42d98bf3120207a427c8533073622d445f87650472188c46c47198be61c642f68129024e228488ecad92237040c58947198be6130416f87190c2e180429185ee8e3317cc09381291142202c2dc88e501262c4c2f7852b04b62bfa1fac6a50e320fd288cc12d024e1ee40f48942a22f049c0948945017223d2826c1270252413288ac12d024e1ee41d983a9128615ec49d47eb824e04a409587eb01722002889c62d01b202a2888c903016e2582887c0b708c6258a405c127025204ac40580b70fe5175e30f823f081e175a886c4d305e214342d9468d80c619143154113812608cc3468112a09b41344a3407b801601ec182503185e20b9c094812d20610afe15f858703a1442e0f581b0a21311ac07d506788d6419a883c183026900760908125023e1e6400e8896a20b06f42b75103800a00341b0510188d603f287fc52d069543f612685e2a1f70da41a650f98206026a87bc51d0be143d61a683b5069d43ce233837ea1e315dc1dc85b0811f0f5404750ef86d60d22876c52109ce426a875c52917ad41be1da8ff107a641bc1e850e99fee12441a650e789de25f2872c4d309920dec83c4acb83162b2a7dcc60f1f71438e093812b100e025c4a950e189a613244be84dd09be0e0286fc6ed06354376376903ea1b7133c09684d302560cd486cd0cf0045435e21f8b3a8d671acc09a50d5825a04a401f50d3922e2b6283bc91720ed43461138b64a19f0bb41788164a19b19d436a50cb891a0ab408850c9850e17d23a8c12d02560544011407380e601c43a850b38776) (q (ReplayFast.packedGroup 6 0x1cee1d9873b0c511d8e0938129120202dc4af47458476019406f839a8e73146c7b4463f8bae18fc53047158bae049c094904e8d1f0a8c3054177836605da321c19b02ed18fe09381292221181e2eb81270252291c49880b911b9154e28e85528bff13b44be45d7824e04a40688b368b5f146c863453385e20b7c2bc81ca8a6307a42ce45098a7a13721a2c1e907661d1211ec51f06de0d3211cc4550855078e5fc833c827b002456e40198252049c0688019166d04361c581bd14a5006626782ed025a049c08e812905ce1324095810d027a02f405d87e50f3208f4451862103d20ecc00c83450aca078c47c85d7054617fc5de88a70efe3e4422a855f0c7e167c20784f50bc622920f1c3450aca0064094810d027a02f4096812701761e6411e88a30766188408e82e70992174c0f187150eaa142439641e3821a04f405e80bb0ba60d1400c8129025a049c3cc823d11460ecc31084cf05da047417384c909ea078c30785ff17fe229c22a85330d4a243c32185e3114a13e411c888b0c4622420f1c4f50252049c09587e5099e0bb417384c90bc2229411f81e30a1311542d741e38ba61594094812d024e1e641d981e90c4204ac3f2811d05ce132435286d10cea19142af80ad00ca167400186330c9e16bc0f1853100690d161a284db003204a4086813d017a04b409380bb0f3208f445183b30c4204ac3f284cf05da0b9c26486030c0e229c2f788f908aa2ffc60282a30b36192c5f9840f09de177c4524345803204a4086813d017a04b409380bb0f3208f445183b30c4204ac3f282e709a6132430188a708aa181c47c85ed05462ffc60285310ace166c44c889b17e6192c205840d081e227444b88a5060e14241bd834509b9192e08e864a8c0f04a4086813d017a049c05d84c905ce180c453827b08aa00640968799047a228c1d981e90c42130408e84d305be18542e985ef0d461b44294876d0c8a17dc298889906fe009403245d38252049c09587e5080e103c44f85b711490066086813d017a04a409380bb09820b9c26482df08fe11f447c889b124204a4086813d017602f409382e70992006413d85af8c06229a00cc13d021a02f405d8127025211fc47c847d1136162c447829f0aca04ac3f2847b113e16dc452823f025a1e6411e88a3076607a408e8ba709ee13e444b8019111508f6086813d017602f4093812909a60bc42d7823d08fe11f447c857b113508f6086813d017a02ec2e9823d024e04a489088a704f6115430e811d0e5a1dd42fa45d3824e04ac09487e5081a103c44b876f114908f609e8127021a02f405d812909a60bc42d79121114e09ec30e8565025a1e6409587e5023a129c1d483b11136225c477857f0ede23e444788a50546076c11f8f94827b04340968127023a04a417384d309920bc43f5823d112a1ee43478739222e08fc09e84a707660ea44a1893b0b5e23bc2bf86030aca23e448d904d0556076c1438f94827b04343f58739222e103c11f868f024e04a411e889508ae04b43dc811d09a60bc409e88f908fe1cb425b87810ba616bc2b28bbd058e16022e9c10d0fd61ce488b840f023a049c094823d112a115c347813d11f211fc39687630f0208fc2ea85d30aca181a2e9c127047a04343f58129112a1ce488b840f0d1e115c08e813d11f211fc4a1872d05ce1324301904d0bda3fbc2cd8c04827b04343f58739222e103c11f868f024e04a411e889508ae047409e872d0ec6174a2c0c5950cc6241209ec10d0e72445c0938129047a0b9c26482f108fa24ec477894311ee24ac2c0858b0b0a24342ff8bff17e64134299817d09f2243c26e8909027a06a2486c2e709922432495c4c105ce132416f89218c2a248426084d3072d2486294890d8c0617ba47bc4f5047a049c08687eb0e72445c207823f0252225422b9121209a0a1c3ae48ef89a60bc42bd85ae8e731a3c093823d021a04a447788f70e7211ec23f893f0b6e23e2347c127047a0b9c264861d0d1d23de093823d025204343f584cf05da102c203840d127a24fc49b85b711f223dc2f1876f2232049c4a188ef025a1ee417882df09ea019433087550b3e15942b481d1123523de093812d0f7204a444a84d3099200940158fe312711dbe26982f10edd23be093812d0f72134c17883b30762250c49b876f8a1616ca39cc10d024e04a411e889508ae04743968775021a049c094823d112a115c0938129112a0b9c26490c90d1f180c4a3423d85ce1324301823d0bda44722ebc5230be10a062858022847b04b4094810d01721e8426982f1047a23cc2d7876f118a012456c860f15a508f6094810d01721fac26782ed047a0a042eb91170b0623740498b130c1e177a2ebc12d025202e43d088c500920ecc0f4862109021fac08e840f121a17ca140c10d017204a426082e709920b7c140423d847a043405c84c102520b9c26482df0d1e0a0630a8739222e23dc08687eb081e08fc096812901721e841d981e90c4208f4240811d05ce132417885d7097e13e44568603209a17bc14282810a5640b44674739825202e43f5858311ba024c586468f825a04a405c87a10766188424087eb023a162c475804b121a1ce488b85830b6e23744778093080e1a3a39cc40f0e71243609482e7099223de22a860311ed1ce609681290f420ecc0f48621023a17ce25b866300c5) (ReplayFast.packedGroup 6 0x1ea40f088bf0032175c47881e90ec6154447d845f059a14bc82e867280e7040c08587210155018600c812900be01cc0308127114204b43d48049119a012c47e80dd01bf130426982f105be162c15f8615073a154c28e834c81530b9c26485fc80c3133c17680a901ce04a4096805f0f52018409388a102561fcc17682df0802024c11688e4815304a4096805f0f52018403186591f221984478812711420a8409587f30bae02a431f84010126025408388e511fe182c2e188f8815301cc094805f11e2049c45082a100320474054811305ae09dc45f85450aaa037c06e41138252017c47885d70032049c310861b14ee1d8c47c851d0a92037e2da84dc815304ac094805f0fe608cc472858301b901ce030812900be23c42eb812711420a8409687a900e6128c05488f901be018c81e865881cf177c31f40df815217b409381290bae017c88d88a0815304a4093805f114204b43d480df11fa02a402488cd0b16447a054c05f02521c540398127094623c413d861d00c22284150812b0fe604b43d4811d0151037e094805f0e2a01cc09384a311e209ec30e806111420a8409587f3025a1ea408e804b0153044c47285830c7e08fc34640738e2a04a402f88f104f6187409388a1054204ac3f985d7003214bc08e85f70ed61ddc7c8839b046608fc472863f0b0623e4246860a80c304a402f88f1024e2284150812b0fe604b43d485d7003214bc267811d096612ac1d683b3208e1d8c2a8854d0e2a0a142fb8777073608ec119823f116a239431f850d2101017e2eb80190a5e04b409380a9101602dc3e280df01ce01cc162829f0c0218fc20780610e2a443c36e87710ee61ddc33a8645015a160405580d900de0ea45cb805e80c3175c054880b016e037c07380730c0218fc207812702520a8c47c829f123e0a7449a8259025a1f1413c80190a5e130408e84d306c21d8c1d9838f121e155c2aa89510056118425287550cc21c24396806106be0e2419b89550b160e72252c12d024e1f141d984c105e20b7c29884078aca185430b85c11f06072a1c7c3b30052063c35d866100c90d86093812d0f8a130409484d305e20b7c2a685490afa153c4a880470b62185430b802b09de3e0c54540e7825a049c2eb80a9016e1f1400c81290c4218743b189630a9a153c4a88047005629ba06fc12d024e175c05480b70f8a0064260812905be07840ed81e9121e247c3b185410a9e037c070c57d0bde185206fc12d024e175c05480b70f8a07a43b1801902520784487855112a200ac2a7854b0a82076c48f85ed15520bd429984dc80e7049c2eb80a9016e09e4405811d025201cc2528407081e10344ae863f129a16dc4818f9f11f101ce09385d7015202dc40580190a5e04a40398233047e24d431f858311f2037438a910f0dba1dac7c8860b090a25742de85b881bb006417384c901b743dc2fe4073825a049c2eb80a9016e1f1413c880b023a18ac1cd86d305ae1ae4383855f0eee2ed433c88d901be182406d8073097e037405640738bae02a413c80190a5e128c073859d0ec6038409681270bae02a405b87c504f2202c00c852f0252153c2a6890f12a200a40c88feb06c2440c03940e7824e175c05480b70982134c2b2838f073e255206dc11d015209e436980df07361ddc3158645025a049c2eb80b70f8a0064297812901b6018425180290056243c823855701c317dc38a40df825a049c2eb80a9016e1f1413c80190a5e04a41d683b3208e1d8c2a6905f0e29036e31584bf0c8a038403040a9825621bc2bf863f081e187c07380db025a1f6c09389410bae047406f8a5f03d20ecc0548109020a100206fc1271282175c00c84c10252134c17882df01be0ab415488f913e615f42d886150b77185c165c4ef1601037e095886f0afe18fc207861f01ce036c09687db003214bc08e812909a60bc42dd84f50b62037c1cd82cb0eee27140148aa1008e153438a84630bed037e095886f0afe18fc207861f01b604b43ed81271282175c00c852f023a04a40f081db138a27cc06f85510afa1c5452d88f908c617dc1d6848d202d16ee30f852f0e62175453187650a9e0e6c0f089c48aff039c06d812d0fb604ac2eb80190a5e133c176811d12c229d42f184f50ede297c313828081cf04ac437823f0c7e08cc303823b13160b4400c84cf05da0b9c26486270b76297c2fe80e70e290b2e06f871508c604b43ed81271282006429784c109a6039c52f855114b60eb401582cb0c8a1c1c030835f0092012c19b89f314ba15fc1ce42cb825a1f6c00c80df0e2a039c52f855114b600ac06d812b10de0bb417386831fda3e6c03682191441039e231861d01b604b43ed812b10de049c4a085d7003214bc26782ed023a04a432f83b30c7e178c4b084f50c521d543ab855f0cc20e6c3a282331316181c288858314b223e4206848d0da1037e06d812d0fb604ac43780190a9e155c52f8a5b0056118406f868301ce01b4165807114410b2e17682e70431037e09687db076607a400c852f0982134c32287070abe18b41af859d07160cdc2b2839d14b9036e2eb801905960b3414180df04fe036c14389c51442298c2a78a5f025a1f6c1d9812b10de006429784cf00ca3f5c330840f0eaa18fc2d084f521f91dbe0f483b3169d1db6094812d0f5223c42eb801903c207a445f854f0ec5)))) (q (q (ReplayFast.packedGroup 6 0x229c22a827b0bee1dd43bb872d07360eb41d981e11132228c2a8890e81b7018c151805f08fe01842eb80bb024e04ac09480bd0fca08fc09687990c3e006408e80db08a622642a685571146243c0f482771f3d036e00c85d700be018c05d80bd014e0a8c23f8061024e04ac09487e5081e187c32540a7825204b40938799075a0ecc44c854d114501ce05683d90e2219ca031c0190bae017c0398455209a029c05c812908a623a42a182e7099217f422888ed025a1e8406d88f300c21fac29780630092012c46288eb01be17c2031c12d02521e841d981e9047e103c26784c900c6197433086750eaa02b4314806d09ee0fbc18388e680e704b4094805f0bae029c05c87a101b623cc1d981e9090201843f5823f081e187c08e807281b704a402f85d7014e02e424080610fd6103c30f8019023a042408288ad01b612dc39686630b2a1dd408988b9020e039c4744113821204a43f5823f081e14bc17682e70a9e41342fc88cf0276087c085c06d0159041e09681290f420784016806481cf042429781290aa2153414285f72099036e02f85d7014e02e40948105115a04b43d080610fd608fc30f8019024e0eb41d483b111d223ac47385510a1e22e407381e111f20ab406d41058032175c02f80610fd608fc207861f017204a409687a1023a1fac2408109020e0eb4474854d209a154414281e50a5e036c2fb81050ee219d4055410982521154229904d0a9a23a2083c1e500e701cc2f940db825a04a43d0852f023a12ac1d688e90aa21534142904d07361ddc2fb40a780c2175c02f87eb047e103c00c84cf025a049c09484c90f72225422b80a701b60eb41d98939128615442a6890f0bda0a0c0148aa90e4e158c1bb8fc51279029e09380a7121204b43dc806100be175c00c84c105be041c1d683b3222a24e44a186150a7e15342f741078fd6049c09687b903ca04a444a8457047e103c30f852f0982047417384c905be16043bb8757096e11f436e893b209a17f406e894301ce15ec2dd40dd89f218a2053c127025a1ee42eb80190252134c17880a7223207840ed890f1236154449c83ad01b603742be85b0814f017c0938129112a115c09687b900c2175c3f5823f081e187c00c852f023a029c47c847f020e24dc08480db075a0ecc1d48939128624ec2a8854d20e6243c826891b050617dc1558fd281b7175c02f8127025223e423f889508ae01843f5840f0c3e0064297811d05ce132439687750dba036c8264109824e04b43dc811d09ea143c08541078762041a053c05f024e04a444a8457025a1ee403085d70fd608fc207861f003214bc08e80a7021213d406e810b8e76250a06ec4c105be0372084c1270252225409687b9023a134c1788109128616c488a8106821304741d981078b0212da053c1270bae017c3f58061003214bc26082df094e11f423d893b127e029c0738943020e185c30a85bf0a3a3fec8674107824e04a444a812d0f7208fc20785650a6216043ab40e789a60bc42bd85b0814f049c253852f09820b7c27a80a70b42250c06ec5a30a0a2c0430a40a789ea1fac11f840f0eb61d3a030c05f0bae006429784cf05da04b4093811d025204ac03080b908ae02ec3dc8801128a037428885e30c4e24dc27a80a71286446420686210c521d5446c872d046611fc2b9860681bb017c2eb80610172049c05d89090bae017c03080bb024e02e409687b903ca251400c852f099e0bb409485df0bc613bc05380dd00ca0094014802b121e24e42a390e081bb049c09687b905da133c2f180a709ea04ac40081e50476132432e86610cea1bc43aa87230b4224f44a1850b126e10341968fcb0159029e1d983b11286142c49b406180be175c00c852f099e0bb4096812901ba178c03080e70fd61e84053810707660ec4479850b11cd041e09681290f4222b40f2810700c5029e09681290f4222b40f2823b024e225417684cf0bc613d4297811d05ce040c0248109118a042c47986210c521dbc3aa87570cf21aa4053815d00da04bc107821f119d042e17882df0b460742083c12d02521e8445681e505da133c2f184f5025619843aa85a1050223ca073c2ed099e017c2f184f50bae04b40938129025602f4073888b020e0a044514107824e04ac09485d700be02f43f2812d0f32079411d80190a5e047431083b30c521d2c3aa87571f221984354806502ba001417986330cca193c08385d30d1e23e2083c0050cf208ec39680ad08a6114403f8131006901862eb805f01ba0bb426785e309ea006429780610a22041c0968127023a04a43f587a1112a23cc47384810c4207a41d98629081a1d5433086cf0e5a0194196845308a2001c4bd410785da133c02f85e309ea175c00c852f025a049c08e8129025602f43cc87e51146225c31081e9076618a420687550abe19843678065065a001c31786e501ce1b442298bc681cf017c2eb8127025211fc23d88f90b6e227a06ec1270252445c05e88a480c3133c176812900c2189c47a406180be175c26782ed024e04a405e86271149017e2eb84cf05da04b4094805f11e21ea403081e503d222d43b180dd0c4e18fa06ec01900be01842eb812911e204b43d481e90ec6078445f854b0a820b4409388a102561fcc17682df081e03740558093012a239447f822f0b8a137206ec05f00c21db438a8129025a) (q (ReplayFast.packedGroup 6 0x1e0427384df1c851fce6e584e31c011fae71d84e31e151f6e6dd84df1b711ea673084df1cbd1e8675084e71c451e0672284e31e6d1dfe74584df1d111dde78584df1e211dd631783870e060cf23b7c7031fa91db6006800718891d960038763864e2c9237fc6ff20811d6e72284e51c591d5e0c4816e8e9738fc2748ec08e8b38fc2718f1e8e8700140c186c08e77060c31e87318d820806358820102dd1cbe1c190088e4f17040ab86990ab618fa390c18b0d811c5674884e11cdd1c4663f84e118c11c2e76084e11e3d1c2670084df1c0d1b9e78f84df1e491b7630785f08db3055c16246b382ae1acc81546bd89b2410413382e9088a442c14c85ee8d6b0d6c4bd462d8c7a096c3164693852e05ea347c007000634e2346c4e709b211148208267069a065c7ba46838d06001c0018d528d0731a40058c368227044c374466399261394632465f8d521d5a32ec35b15ed19660d98f730635193e1c6864b83822e5a322c38d037a40d2321c445069d18fe004820b026d18b6358816e8c5325ec1c1862787aa1da41f883ca8c3f0c9c37786e501cf0c6c82880e68c3b18f435889588c130e343b44607837a0e345be4601830a25622f9c3830ed117b676384df1d89175e73c825b1bd1174e0ab84d90d2a1a842e2c135090240aa09cc009041604e22e0c227203916fe0b08213027d16f612d816e8aa7154c29c45bb87ca0cc418745b99dda137c77a45b7864e1b9c07340dd8ade037481545b583de09ba2cec4d909ae183c85382848a6b06e47ce4407880e165a089c38302262c92280c3270ab61b7c36b8b5701ce14d428043eb88220faa2c5c4b909860fea2c3c03f008611d407d4583832a05ea2c0c26f1f5a133c1fd437986f209c22bfc0e9011515f610b8293011515ee0c286c08ae710441f7456b85220a2483d456387820dea2a9c6d90d25152e079819d007d151e06585428a8b0abc137436d86ca0db22a1c28d01f515062f2828f0bf914fe1a790f520d914ce30785e88a63136426b858d0a9217a208bc495022d144e12280b28a23215c04a892889670f3c25983d28a1b0af408d4505825604a404444f7841632aa259c46507dd12ae25e844c894f1ad40c744a588ca11b41a644a38836176a250c327063912361c98365069512060bf90a088fb10fc12c845fa0de0d3a22bca4907a511562e8906a88972ff408290b920d5101e0d9902a820b067408244018366165a1b6c36d04e10ea62258018871f07bc01f438986422c921b0c195038a05e2118c61b04610d16310873a85a304943b742cd823e412a163c2b121310776091872e820f13b4083406383ba018a162c005220d0b0e12190c285830da487442bf8a42190a156c3b30a610a8623190c8853b147c87d42858a463ee2140c19b21d909ee28d8ffc84c306240b642598a52415a11fc52d0699029e27380a68467139c822422d8582128210fc25120b1083e20a906283db139482a41e58a5a05f20edc4e90621044e1a8834a82130eec03541078b46144a082c52b04c1039e193903a81c30e340e0900a81bf0b74175822881bb1d0c34e40db88d217f205dc1eb039102a609182370da5029e0d2814280c715ac2cf406183da017e15b81c880331304093812905be006429785d700be018c05d80bd01b623e405384a3094e11f444d8061114e09ec2fb87730abe02a430a851d0bdd02a6094812d024e1e642b2857b0a62228a030c1270252175c06d88f900be018c05e80bb0032029c23e889b08f6227c06e8427094e128c030812b0fca08fc09687990c3e14bc08e80a90a3a154c26e88990aaa243c023802d15220d7c83d870b1516096407340dd89820b7c2c285bf0c2d029e09381290bae036c47c806100be018c05d812b017a1f94207812d0f32187c00c852f0982047416f80dd05860a7414f8893111e041c05388a70bee1dd439683ad07662264451853f01c1029e00c80610c3e175c02f8063017602f4093812b02521f9420780dd0586036c47c829d11260a7c4478107020a1af412c82c7025a1e6429784c1023a0bc416f80a70da2157c06f88990212243c2a785551146101c1a24109805a063a06fc0a70a5e049c094854d0a86155c06f88a2820f049c09482e70992115422988a71132041c2c385530bf9041e26082df0c2a185c2e0855281bf0bc416f859d0aca05ec0e540dd824e04a42eb806100be018c05d812b017a1f9411f840f025a1e6430f80190a5e133c08e84d301ba037c4878277020a11542298451114e226444e854d11461dbc27a84f7112e0c1c19a41058eee14bc093811d025212dc2fb80a7114d037e094812d024e1e6408e80df096e0eb41d988990aa2228a06fc1270252037a06ec0610bae017c03180bb024e04ac09480bd0fca08fc09687990c3e006408e80e7121e037406fc45508a6229c2ab889881bb175c094812700be018c05e811d00c2187c05d812d0f3204ac3f2823f01ce243c20780190a5e0bb417880df114e029c368855f0a9e228c0f4873b01ba12fc27a888b04ea224409d816481cf09dc0f0839a81bf01842eb805f00c602ec093812b025202f43f2823f081e04b43cc861f003214bc08e827b0bee0e6c3ba81e903c21cb4451890f075a154444c40db80c2175c02f80630176049c0958129017a1f9411f840f025a1e6430f80190a5e047423f82a301b6) (ReplayFast.packedGroup 6 0x49408f817f052e13340c787bd01ee08e423e84c301ea02ca23ec125023e1ee43de80fb01061f0400b87bb061e0bec12d8b208473014414b81671eed03de0b38125023e03dc88080fd00da020c3e284770f821f2411c8f770f7108e625884ad059e12a409285f50ed61dc436d871307b2096c17d8a7f08fa08e21e2c123024a047c3c383c5031f0a5c01b818f098a03f21e2c125023e048c3c3805102ce1fec1e2880102d21ff415b81ef03910f16028816714c109760988ab1036e2cf20c7c0370c6d01460c78a7704ba014415c8b930236048c0908495093e034c3f78c0104ce2b5c5ec83871785063e0c7805084bb01440c7825d00a20ae45c9811d018e204c0f783c5006e05ec27cc52703a10f1615c881303de0f14035425d80a229dc15c82cf059212a40918125022a08b405a80c70f2e1e3412e860b0d9a1e0a1e2c4bd0235063e15c811480a329dc5c98123024a047c3c384f90a6e148453a80510a5e048c53b8121023e1f9414681250f0e2e4c08e82f70a8a091c12187ff101e1fe40c787fb02e615a427e83c5100515a6091811f101e1ffc29784b1095a0b4c2b488110bf23efc2ea45698246048408f87e508ee03f417485fc831f048c08f81250f0e0b5416982cf0262063435b84c715a60572028c52f024629dc090811f0fca0a34092878717260b5416982cf023a08840128067006e406417b85450ff606cc12187ff0466063c3fc86b70262131c5588159029e3d840284537824629dc090811f0fca13e41468aa9024629dc08f84f9024a1e1c40885690a6e20141e080df00d514de53b84f9023e048c408856902421f9414681250f0e047429b87fb03ea296c17b8545212a13a45fd8a9f06b62ea229bca77023e048c408853717f515a60918121023e1f9414681250f0e04740338039006e0bdc2a288050ff6090c3ff813f0a6e1fe40988b4c89f3303427c8b9314ee15a4092811f02461e1c09087e5023a14ac0bd8a4702fe0a5c01b8a5b048e090412190950ff23ec45548123023e203c29581210fca12c425682d3059e049440885ef0eba2a7c5d4910109fa11f43108bce89f3049453b811f02461e1c08e8b9302421f942b48801096212b416982cf0a420bd40bd8a47048e090c40787f909f220443ae8ad389fa1b2e009880289f3048c090811f0fca0a5c29784b505aa0b3c16484770a9e03f440680b509f21684365825c955311dc301481382fa05d426c852103ea0a5c52d826f048242522b4c123023e0b7415b82af05761ff40be890f102614842938c030ada15a44038b09101929de5c990a3056e0abc4878c0c94eb07d40f78178948f05f40bd81ef052e09ba268c2451f1a13421e3c3c7148d134626883cf17c511ae0078798879b134407c846b079929c60cc817494c7064c0af814294c30a347bb47e38fc62512154c00d064e1ba2088c2a90221151612085448a7314e40b6453f810a02ca0e3c52b0be107160e381c4894b129429f4a5f8a5a05e2365c55f0d9529766638d890206372a349c6930199296e0fa803703610e8613a83a094b30f1c2d84a4988ee03f21d0c2350741291e0fe806a94430adc0f8826e93e741ac7b88bfd048e13842f1445f89b6117c1a6453f882214fa299c5230a6527162328411091e09c2209c4130625262e1ab833e92fb0acc135449da1ea12741a7496384d60acc067496181d2033a209c31508260f4235ec36b062107ae0f589608d1b060c30e465d89c63a72118c48504611946003865c8c431a3435e4345824a0d12168c62105a111f60038650859b186c16643a78a5211f2031c3a700c5041e26f81068583147c160448d8a4a12324b0c0d5057a07424afc0e901992576125821692ab094c08080d492a306e468a42558cf2095416b41c5838a09ba4a6c1b3121d239e19088e69273058c0a24937926e24e24a5cfa5162a0c6a4a3c52b121924e67ad8f51063624e40a540e7864e171437686e301cd233e29488ce8c8714a43214945823e048c04d4943800e18ba4a0c5251ed1171634a86a10b8924fe0b180a6927b29542e2493b971a0eba32dc65b0321168e2d18514927305447ef49378b3215ba31ac63b0c69112631d8a0a881f112400c40c5820603120eec40f03b90ea616f84c905ce09b41d445538432066c0a341358aa604d249ac17f03661aca2e2c1570b8924c6081892992520bca45fc103117e0bca495c0070c7924a6335809e8fc3065c3f0491f837218f435086b1123d1ad600386b4924306e448fc16d1296052a48dc199028d243e295817c856b0ad430b447388e60e02486d0b503324352484c25b044e3d5a482c1b91207089c56d49018372089c7ac856e91ff0e0c1a890fe91fb38dc2718eec91f705fc82048e582ae239247cc25b158e2b3247bc1c100ad23d6144821891e706dc5cb4539961e14e21bcc10304b62ada1b9c37306f123c60c2816c91df06f45cb48eb9d42137c74e48e99a22137c68548e786a240ea38bc1bd02e11a1e343871691cb18ec80d48dd888a08f246cc2dd0351233e222834c890312045ab48cd853217aa462c38b1ffd22fe33f80c49173096c7a648b5844e18d2456c1850b79229e6f384e51c0d22961c38ad49143173c84085c6913b055c5f34897870e3daa44ac59b01b922461f887528bdb17b427084e51e6d21be2cc8284901738ec2738f108f03))) (q (q (ReplayFast.packedGroup 6 0x486005800714f9045608a812d025204ac282808b0c460f545328022822b1b944a18aa081bf0be40bf8351025a04a409580df034a439407e8115088210fc0ae85050116188c1ea802306420bfc37086af02422e6a0aec2f921ca10fc5cd8afb001618f43588b7b12b22b6208ac2f901f22e24576800b0229056e00c82e705be09aa090c5bd167504565b6861d159103e62678129099204ac1f4808a81bf03e417382f103520dbc06f41098846094c00c40fd899e130409382e709a60b7c00c80c304d103e626484d305f20cdc1be837b033e06941a8833705f205fc26084d305be436c05d839904f603de07b8bb7158204345c040f785da049c17382f105be04ac0778b8f16b62ae457f838b038223044218095123903be0758acf156a03b60dc838514a503ae1c3810d14a606dc5b840df82fe2d245c1800d16d21874562408187ca0f9c138406788ee03fa031c4e31271018620d83ce80bf11bc2f44051882e10741e74021883a14fa00ecfcd0669006e2718fc8802f0c5c1c8401580be008402884b505aa0484092811f01be00543cc801d00360f1c44588a309f6005c44d8109216607d4447888d00c2131c3a786190b4206f40c48a7880c30b54169815b02ba06dc0c18a78802f13ec092811f02421e640b384b50962005c45482bb00c2018c30c888f0aca07bc0e74061857609143aa86cf06560c5c44f85c3045d005e27d8060802b017c0108121024a005400b4061896a0b5416484a90ace40542cf401580be003c00a82b9023641fc24f80df004201440b384b509620b541698121024a1e9c3d28317151a2afc19586f70d5201843cd808102ba1e7c0c180bb0f39018655f802100a2059c090812500c2019a00ac05f002a017c0108121024a03ac00bc00f002e1e8a075d07f0572046c24f84bd01be00840288121024a03ac3cd88b3116201ac18b81ef157e020445540eb89ea017c06f80210242049427d84fd01d60f1c10f87ac81d7003c3d540df81be03ac15c849f023503ae0908021023e017c092846a81bf017c0108121024a047c06f800f0f3241fc3d340df80be008402881670242049408f8017001e1e643d187a5007e0ae418b80bb157e019e040879e80bf048c0108121023e1f9415c805120fe1fc4116811b097a127c02f81250f0a019c3f7816701be07243f440df82460484092878500261fb418b8abf010306dc5b1405f8242048c3f787f7024a1e141e3806b0c6e1fd40fc81ef0fce159c2c98a9b030606245a88bf7006f139c0a1402181be020401b8021057201440b38123024a046c08a84bd018e08a4175805f00d61e2c3c481690f19037e01b8021057201440b3829704520bac16181a68103008415c90a2806f037c01082b9022a03a408d84bb0a2603bc06380b5093e125483f822d00a2059c25682c90952048c092805f1f5a090412180370f2a1e443c687970f1615b40b48bbd0f121df401e871b0f1e0ce42154037824600dc01c8013027e0d2407680811082210c423884901d620fa076c123106a20bc419882d105603ae19c831717590206091816910d2206c427886d10d604c4075402180a2059c091811d024a047c01080810f0e03b4077803700ce1fec02f87fd02d220042a28011023e048c3ff87fb0ff204fc12e40ed824a047c09180810f0e01440b380ed025e03e43fd82971ff214bc07b8123023e020409280110f0d03e6092811f024602043c3801102fe03b402881670586049408f812301021e1c08e813f0526063c3fe81691002037c17b40ed823e048c040805102ce037c07687fb01f20a3414988010ffe05a43fe806101fa1fe207cc0510102047c091816701be03b43fd80f9024a1e1c08e823905ee15140f3423980a2020408f812302ce037c07687fb01f204943c3811d100205a43fe818f0482079e12187ff0ff204c407bc6cb023e048c3fc81250f0e08e41e3880c81db0a5c0d340eb862e2d12040c00f09a2020c040802101d201b425884ad05a60b3c092811f04421ed43e080eb025e0844364864707b22a7c58580070fc503ae2688081023e04943da80ed0f92008407580e900da005402884ad05a60b3c092811f0f5e079c3d880f9026203dc2fb41e7823e04943d7805102ce12b416781a7035607dc29787c70bee1dcc2af81e7056d03b600b8125023e003c1e287b109a2020c3e08081004203ac07680e900a2059c25a84b10f760f3400a81450aaa180a1e6c1a7035607dc0f9852f0aae1f1c3d781e70f7a13ec3aa82fb0d9e0cb21e2c00f048a0f141578228878b05fc09284d1023e02043da802101d603a41228051023a1ee40b487b314421ca43e387af027e04c407c8239056f005c3dd423985aa0b4c27d81e70cbe05720c7c2b70b6903f60988b5281f306140c48a8281ef1dc43638210816713a40a14021878a003c1e280f7004203e423883cd17c5008607b8125023e02cc3d883c500a2059c11080810106063c03087b302d21ee414680fd004211d43de418f823e04943da87b10246063a07bc125023e02cc3d883c500a2048c11080f701021ed400a818f8f5e04fc0988b1715622bf459e81b7029e1a7c87c40f7824a047c07b87bd08ea02cc3d8805102ce161c2a182d905ca1ee40b481c90f650086092811f0f820d4401087bb061e0bec55d81b716bd03de0598351008502ce1e2824500a2) (ReplayFast.packedGroup 6 0xa44678b2a831f303c0148259159100ae6078029119e08fc87f8423087e0e0c5648b0d00560b7c17382ed05e22cb2023cc0f00520f1c17682e705e20b7c832843f152900ae45f8b9704a62532014c0290056011c1e38a80808f00ac607812d0252011c08ac1270252245c0fc402b88e22b443178703005600bc5ca8bd1067a0cfc1c18423009600640d98253083900ae6078029166e049c0949074805311ac319867d088e045423a8357031e2b441ab8b0d12861b9438181270252040c0148899005603640cd8aef1f862bb223acb0d15d62b1406c8109820602fc08480c0831f2b4458681270252040c014889901b2063c570411588d62f441ab812902560452016c623004500a60968127025200b444c80290f7900b60968127025200c40168798888f11ac5e889430e0602d417382df088e262a238c35717a1011e0178047154111ae1e38aa0888f108c1348018805704b409381291222223401587b0885706f420ecac702e1030608180c0881f2c7c0dc8b3488030cfc09381290846033a1f4cb0d15022a2c54e8a7b151e0f9e12d8644878f0f1c83c43e589be408a1e6c0050d810f1e06f90d4878b110413c416b84b605aa1d4cbef16aa1c9c57a4037833600da1cbc19b06d215721c8c227154d0e26133844500310cd631e85c486570d440ed42ff8a4e17fa16ac0090c5d0b4e30784f108010b3e559800915550b0e2768bd4809b04b409382c2809704b4093812900961f4c02689ad0052231a026c049009a253a164c00b0c5d03ae0758acc8577003409b42ad863a2d9214fc2e705be10fc00c82bb04d10a5e5608b65098204b409384d305e20b7c5db81d1073e07041614279824e04a40674243825204ac1f1808a836b0da47fa41a785da04b409482e709a6132427481db1fa22c441f1855306fd03be26083a8809704b409380ef0096069c01887b1009e1f320d3c12d024e04a43cf804f0f31012e0938129005a012c015888c81df069c01580ee834f04b409487cf00621e920adcf71017104ee26084d30732049c07b8809149e024c4a940fd86a21f7a07bc0f7175e090c5db40f7870e0e345e540eb9ea6282a05cc22f0576056a017c02f158a03ac5b481b702fe05b40178ac501d62da40db8baf05be02ec3568f5b1ea2282c0a58151025a049c095802306420c74581809701321ff2017c0eb0982134c1cc82df0176069c0178ad0816f049c09480cc805f05fc0968127025202dc1c38b6512b206dc358870101ee1ecc3cf802f067e108c05c80cf164500be0bf835120f22a3c017861c81ef25643588701036e0e1c09381290096223c07b833f06a200ac83c8a8e81ef108c30e802701fa2a3a05bc17f016e03bc07b8b0514a60cf48218279053e06dc0da86fb0d362d947ad813b004e18ca09dc12702561c9418d8a73025a049c08e812b06420ec403280230cc204ec16b8237124d03de077817f06a241e40158a89151e25640db86ad1eb63d4416740ef824e04a44648049113502de0bf812d024e04a417382f10faa1efc3d281b716ca02dc1a89079035a2a242738357005e0ab45b040b7824e04a45828253016e033458e40eb8982134c1cc82df017603ac0d382ed025a049c09482e705e204ac5c18b5b17022ae41c380ef0f7e1e4414b8b81070e04a409687a5024e0b9c17881ad1516139c07b87d306ae00bc5bf82ad86220c8437440f78a3615442c884f1173103be07b83870aca049c09482e705e204ac392804911360ab40d68a8b0a5e00ac4a785570aa2256c0778956855b0e1c0968129025601041a88a1511820cf419086fb1ea2008c0a88aff012e053207bc387025a049c094812b1086247407b829780820d44460809515fd03de09687d5025223242b282e705e206b4545852f005628042ab8551141a2824077c28708c60ab482e874c81d7069c0bf84c105da04b409482e709a60bc416f8397039603ac0d280ef17062e3c5ad8ab91516090c0e088c90faa00ac07b40ef834e03ac0d284c109a60e5c17882df039605fc0968129059203bc14b8bb716e22b3c54e8387036e0b4a14bc0ef05e20b7c0e5812d0252090c14b8ab514f606e4169c8c900561f5214bc2f105be072c0968129052e05b446487d50d5a00ac7ad8f5115122a3c167c14b207e1d42164c4c109a60e5c1648bca81d70bc416f81cb02fe04b409482e7035a01041a880eb01ed03be0778ac1021a2eda07bc2f105be072c26084d3072e03dc5c140eb859e2edc5e580eb159d0b3e26084d3072e0b2408680ef15810b26093812b175e2da4562838d0382210c48e89fd01262c0a161c9ed0fa2012c48c41f589820b9c26482df03e9056e26084c9088e056a15dc12702520b9c16f9076856f2ae455a8aaf12122ab214bc2ed05ce0bc416f81bd03822d6a13dc10304bb049c871893284870e141c58ac0842f2ccc0b641a7842e0bc41739079034d08e60db86b2845f1304264844d02b5085e06f82f105ce06a40d3837706a205fc5d18b7f21b62af45cf85af01d507e626081270252132406780cd04ce111a0fac269081d037e06f82f909a61324858817f06a2063c5aa41e795c2073e10b8504831f0034096812b164a0004190855b203e008a090c1b3120504565ba808a81bf037c1a8811502420bc417381a7071204b4095802302c618bc3728bbb15ee2fba0aec1b70295)) (q (ReplayFast.packedGroup 6 0x4b4093812909a604ac1e2824307322a4453e8387013218f431784230d621c0c068833d04a610740b780490f221e9407080a505060eac395402f80962a3c5458a6f005602d40138029161a13040968127023a04a4269812b01de0f14121802f07322a4453e8387129e244c04c87bf113618cc0f0828308a63d7c0728057100e1a140dd80a305ad03be549804b8056012c1e288cf17d503860138b0d012a18bc37783188097130426982f105be00bc1cc81c90095037e13e839a81b302dc0154099804e2fe41a08a9081270e245f5407b978a00ac0938129122e2eca037c4e5204901361c3833c805700ac604404786d2147c2ac402b8056135c01484e1099e0bb42f182df045217341f884e905e205945dd8027025a04ac3af8321004500ae023894100de011c17882df03a2130417384d3073e00ac0f28b91180100ae26984c1073e00a4094812d1fca090c013829f01260fa4026802b01b22bea037c2ed05be08a458684cf0982134c077806f1ee201ec1fd8093073e013413d838d17c101ee17682df04522c348688296809b0bc416f81cb05da08a45868aaf163a103c113804c80df011c077852900520bb416f8229099e130426982f11ede439c1cf81d107f6300448785e70bc6172a023c2ed05be08a426784c100de07d47b783fb008e2b22037c02900de01ec18a831306a20c8417382df04d2006421180270c5e1bbc381809907e20c7419f8bae813308bc17682df04522ff40238093856e2b3a03dc2e705be01bc1348019045e0bb411487c317fa024a037cf6f00de01ec049c2ed05be08a43e1804715a101ee0148f6f00de1304264844d0a56439c03d84d304860bb4173831506fe154c01483130642090c013862f0dde2c341e783f107520ab203dc0270c6619f4317870305e20b7c26084c9089a07442958423161a41e41a8817d04a62b4407b80c506762c9a037c2df05ce006413680290a56439c03783d1060e069c03d406f80523dbc013862f0dde2c34188832107a60fc456882ad063a03dc5db864b1645011e07b84c109a60e74586812b04ba04ec04c815a804f0bb416f822901be04f40148129025a009c7f2806f0982134c09583990126011c586812701c2040c08480cf022a108c07c8b3f168e0e1c44b822702b7025442f40f981be002457d40e181be04f40148129025a009c7f2806f0982134c1cc8047161a049c07c800915c60384573413d808e00a4094812d004e3f945a4800915d50426023813d163103e65868127167e2d1c070c387044e24ca06fc04705da0b9c0e74093808e009c014907906ee40c2037c04700520b3c1218ac880cb0e2c19e4047805204a409680271fca2c44017803e804f009c17682e7008e0194001800503cd0196023802905da0b9c17882df02122a12023c029025a04ac19981630045009e58684cf0982037c0238065000603e45738ae3004e0fc41ff815b15e62aac0d7809301c1009e0018b0d00de009c04a8af902b606be5798ae7098204b409384d305e20b7c0958aab03a20e7c1c687250f21009e17682df0452009a07cc02904862f92013c12d0252238c01387d880df2c340968127025204ac04c9049004e06ba032ca8f00520bb417382f105be03e454b804701be04bc58682ed09a60bc416f812b15122a9403780950132056c2d88a9d00ca07a454c859b045221920f4c02909d200dc29090bb02a20e5c1a8814d15221a840c7c7011fa9019654e8a89025a04a417882df02562a2c0e581b910961e2c3f489fd076607a42cd82830cb601920adc02909d213c47b7815b09b901be06f8aa51512011c01484e9161a0bb4093812905ce0bc416f806f0b02063c53d810301c22a0454e83c5122e3dbc05c418f9512089c586415b8a4a056a037ca89161a089c17682df045204a409588e300de218a023caa100522c3409681270252000c0c78be50486011c571418f85da0b7c11440df8052037c00282df05da0b9c1788109801203e653e82431529037e01482ed05ce0bc416f8a8700062b841218b4a80f704b409590d8805303e401481270252033c22280f900520f145f5402980522eac06f84d3099201ec86a838080f700a45d580df0212139c0a180f900520dbc03d815117562a3c0038b0d20d22d92084c07b177e0df486d407b81f2147c014836f02122eac06f812d0256063c11f862f075e18f43728f510d2a01ec1be801b078e0c84011815100522eac06f8b5916ee0b140a590a117310f1e5d5802906a240ec5ac437d81f2147c277802906de438203dc0f900520dbc0c7823f0c7a1a5431786e5047e00a45d580df06a20bb4096812905ce0bc416f812b00362a1c81d8b7306420f540118151011604dc53e8a7b00f600aa11fc0291756037c006800700362a120c7c0f900520dbc5d5818f000e2a820c7c02917560d4431786e515ee2eac014835112f60f545ee80f907a210fc5f94109975600a41a884d309922c8c08483811502063c0038763165d063e07c851f031e0d3c07c90d71655063e01484d3099204241c084c109a616bc1cf4109878e2eaa07cc0291756132426983c706f9011e1138893004e1eda015cb0d05e619fc0844029975600a40039079154100a66078b0d05ce0b7c01488cf008e00ac0c7823f088e09a400c84230182036407c8aec888f0a7c607423f8056303c014829f181e) (ReplayFast.packedGroup 6 0x8d406f8231139a04c40ac81490bba091c52542318c36122425b41fb8046272c0fd806b804a01aa06fc1230b2a08c40e28a6d13960aac06f41c588160712118c61b095e07145364067944e21444f18a2b136a2894511840b024608ec0ec82ab0c360e8c24484590d4612dc25f87050b2a09cc1418277015a234450c806d08ee019c2a380251452084619c835e83f708d413e813103221aec35b86b90d8e07ec5368077042107ee091861b0c560aac4fc89f513ee102c22c83a309121cb20f8c21f0935075e11a887d105a210415583c683ab186c15586d4824b087c24d821f049e128c0b2801d024a094426b85b30b6243c42a6854f0aca15d42bc830d0282176c20a81fb03aa26944118977130a25b44d1861b055612140eb823704fa3e520eac24f094607ec0ea825103e226044b9881f132e25a44cd8999046e01dc0eb83a504fa186c15584b104621b5422e89890cea22bc123871d0536242c106c2b9005107c61d58459041a0a5c4d3896f12f2261c4ce861b055612240f8429788b20eac14b831712d626844ba898304fa075c11b84b0852f0bec757420d88b20bec1d58819104220544138817104a12240eb827d0c360aac18b86a5097e3894389820d07b107ee09188211046207c41282fb062e2e720eac409081a208a00ec21f0946107c14b82eb0b66153400e4165843e094426b81fb0b66153c0b24125843e0944127881d12fe048c11b8125131a15347c78fd90b5607540fb89710aca15d42bb8967132a263c13e861b05563e4a092c21f049e207425189910816048c1288459024a16cc2d890f10a9e15d42bc83ac84a309342ee424f884209442f04165849e051c0b243ad92ce263c4ca897112fe207424483a30c360aac0f8c1d7046e1272092c2dd03aa0bac0fb81f103fa07ec83085e1052e25c44b389930976100c210897f0f96207411b827d024a0eb425889950aea185a258c61b0556121425f44ad84fa04c43bd44a988b2102436887070e1912967078e17064e384224ec27d097d0a064d2814914ad087e27885b105d6178c20f821f03f607f4011427b84f60b9417585e309860a04301427b894a127413d8f710b61129614085b305ca17ea24fcc75030a311224ec49d093e178426184dd0a7a16cc2d582e50a4617f224fc49d05d614242d9449d84f6126e17585dc87f712f426583fa88fb2e1419d420f86c600aa030d06b0e722ff426f820f00c2420223ac4e1034d0226074808888e30f7c015446b8082419c0214073881601ca22fc32706061282225c49b04f1111e113825b1eb910ce2d382c688333df40a142af855e0ae4066426f84de0af40664413871a252a207c38d11dd10062658f9687d31bb43808766878f077c13e82d681970a340658a48878b17d433d83d681f30a2407c43b589220ed401543c386ee3eea1d9c2d905ca0722163c4f1058d0ec61e883cf085a0fdc01543a98936403a1d3ca51071a40421cec60f0a460a1485485a91f1d0e5e820893505d10e267de813686fb15f40464373819e09e4069436d9f4e38f2181c3f11f660c0a1a1c42317d90c667a184e71c990c1e1aa8a148603055c15d42f18636414418042ed888a427a169c44105a60f4a173c43116dd0b7e1f18fe085a71364220812707a1022e20b808a859f10fc1e842c78c1e148c2c741cf8a52073a00bc3a5002d0876136821d056205e2162c3df07a10ade157802885670ec4206823700e23f5a156c489074a1cb214fc1fb0a1e424214bc50b0cad0a062a4850884f7141c2a485b284f30acc08d40178906005a0e2c2370389025604a80aa84e30fe41e9426f85120ac4014425d800a062c1ac859b0269090e7fb84e5053a00bc0da423f832602e409f422f87b600aa0fcc52d088a099c2f7409386d6024a0bac2e505b205ec27c817483eb13b426f85a283d30edc01541e7830a294a0f0c94901c5073e219834c8397082c6b141c580ee02b20ddc2d70d0a038a0d7c2e505d608620d3c3e30031068e0818f6282b7089c0a7869f013d04f612f869281f711dc14d80fa8277148c36e401980320f3a096ca4d029504ae1db83c30509006600c8412825300640e2408180320202093c0190949047600c849c822b006422f41098032271207cc0190a8903de00c837281df00641d340e580320db2070c0190895036600c81a281a3006414040c3803241ba05cc019213902de00c909a814b006416340a3803242b204cc0192155024e00c841880f70064598404b80323ed2024c01909a900be00c8342805700641384029803209ba013c0b31f62138c0ed83130aa2145428b84ef083609342ef401989a604a4093812d0982133c013802b003201041a880c3084618bc381833f003200ac096812900523f940938be5122e2f6a00cc02b0032094c05b4019805e0d4403d80190992134c1bf8049004e18bc381802b024e04a402589170a3a2f245c48fd5067a10745f08be907060b4a025c01901710126013862f0e0600ac06c826717b61004015401980560f140248253003211145f54049805200bc1b4802b078a009c31e86b11542024c5ef8757171100be0178049009600ac19b81f8809700ac5f588cf17910126015812702520f1448b804917b600ac13c842300f6009c45240498056049c09490d2805f2b44025802f15262a3c5458a6f0056009c0148b0d0982))))) (q (q (q (ReplayFast.packedGroup 6 0x18fa108c00305e508363ad84e71d8d07f634b893c83f7062c1e641f384a6108c09d41f1a15e18520f7c21d02f50786216802a83bf0d6c59241db838223120eccc1b0306330a0ebc2dd04dd005e221801683ab13c41ce41c585d608fa070c18d01c103ee14380fa8387197471140b389d202ca023c4e5008d06ae23383b4832311a42a0418d8a4e0d82059c1ed06ee06940538233053e3e1c059418784b608120b4c1ab03e62de2059c0b309d23f340ed82950a32158428d829e82130fec0844165839a07bc82981d081171044045415f892e12642c641598772165a092c60f2115048e11380ea821707f452c40ff870e1ba207dc2a108c6078206fc08322120b8c7c640d780f60f4a065c2b1076609a2064c4990569031e233848f005502ae22d83c4815314a421f8346814b0da42728faf0369020627283691fee0b0418a8311076e020204bcfbb17ea0ccc00d806302c600ec01180218496008204ac17f003502460538011217d023e0af813e80ef139c17a80a52031009e0b18333004d01ce074803e80e3166c504406b86420caa033c2590a5210fc1a8834f07064002018c1bd14a2301c7d2401784ce0ba400b80d4803b193436f8035060a035c0474017857a41f200ac27b09ae087c12884a302ca007409281f10b6616c4878852f0a9a153c2b285750af20c340a08067002a048c11d840d002e00c403589b7137a26ec4dc83ab08b2061c11880250b2a1c8c0568159116d01ae12884a301be103411d81230a5e01ac038861b055601cc4e889d70756122403b84bf0da209fc13a8707117a270c23b87dd0a8e009410889dc80ef0aac30d844f08a611844ee88bd0a8e03ec4e180b501920e8448a8689009e432a039c61b081a048c0e286790b2a0b5c13f827500e6273c45d89bf074a08c423b854708a2274a039c07705f61164039407193aa277c17d80771a9634d40ab8d2a80d7103409184a304a2093c0368091015a19c433986770cea16547c887050de601ac4ea89db13be0ca418b90c113c101ae15581d504ea01ac03889bf13820eac22c823080e3186c297860d139e0eac22c870d0d4a009423f80cb13b101ae30689d6806314bc00b82510946037c206823b024600c4098827d094a0524035809503aa01c433a810a812b128c14082470bb901c613e81230c360aac0ea80a90cea3e640568191031a01c401281690fba23b4470828f048e0ada018c40d0476048c29784a304a2093c0188a2f148628dc1d5861b0556122404a8097046212fc2ca828304ee02ac46b8a1f01f6075c0638511147d025e227845308c2290446b85470fba287c012827702d2129a04ac06d015a40343384031881a08ec091852f0946094412780950ce219cc33b86750b2a3e4438286f30062024404b82ab03aa09dc07f860d145903fe30d83ab08b21c3411886a5004a287423f80cb1475025e51a8a3d06520c5c8608a448063025c51a870d006203fa04bc1d5050609dc07f870d145a234c50d83a5046211dc2a3845114650256206823b0246128c1288723015a01b407f8095147a28b430d83ab0952075c2428a38812b10340558123094609440e1829b03ae07640c38a31012e025450b8925048e08320ecc3a5146a291417d8483062e2e8425441d7882a0ffc1fe848f07a1061e1d2818683870e9446988db030f186c24484a881ff00943ee88d511b6234c155861b08b20bec1d5848904621a9436884bf0d7e1bc4383818706520d741c381c2802f094425180df081a08ec091801701fe27ac4f489e513ce186c1d5845909121a942548675004a00c405688c302b301b43ee40ff881a08ec09184a3026209f40358a03142228141d5861b09120564056806d00e2232c14d847701fe00940c886bb1f320ab436984530546283c2a389f082b3186c13e81310ce619e433a8f99078e1a940c882a308a6118401289f1141e032c465406b849e008c13e8131038a19cc7cc806b0321005e2068123002d037e206812303be076400bc9b1135a26bc4d489b3038a0eac22c859504610056127801503be07644144015894609441278015108a20e442688411052210c20482350c360eac17d8459091212b406f84a9054e0a8c018883b107a1fa412382f6802b128c1278023002a20b44188837105e0eac17d861b0912037c03584a8802b128c128824f002a215c42c885310aa0bec30d83ab0912005c25480df96822d7c0ab8ba4802f01ac0114015849e08d413e8131094a05240ac80df110e218443f861b0556091c00a839b0da641843878f99002e22120acc149026209f411a824f10fa21e442e861b0556091c00a81d70da6418437a8f9910f6005e00b81b70319037e204824f07560bec22c8b411c4a2d0c06f88671106091c18b90611111037e15584b1097e11e42448881082a0ffa033c16509ae087c12881f10b66153c0a0801d094615342d885790aea14bc8788125049e019c11a81fb01be20fc415887510ee21cc438827d0262116424483a302b22cf400a823682b30aac30d824f03aa12fc263840302b23fa411bc14910b507ee0ef81d91355037e091824f04a2128c033823501be299c4e38a6913ea071413e867503a9037e091824f04a2128c033823503f6071433a80df13ee29ac4e4827d03a9037e0e2859508b2102c09183a301be08c44ff40df838a19dc353840b0246) (q (ReplayFast.packedGroup 6 0x34680863d083f1ac435080a0882f00340548e96882700341e284130152340a209c00d078a02a420981b7001a10564818db688270f14208c00d1d3202a684382cf07e20f543b4897b07060d44054440b82ae06aa203c6c1003b081c00e416582ca05e2050c1b711e240ac0504239830a08e20b4c15705ad037e1b5830f1fca010c06f81690045048e12d8122880714a411e836f20060bd480c819f0bca036a188cef51d060614201402f86d640cc1a684e1005e0c42201ce830c3a33b21fec4ef09da3bea052c08101490fe626b862506d640cc017834c86eb0014346423799063a541ba8cfe80bf10fc29480a9046e161402f43ed98fe0fae0ab837505ae04da1ecc00d000a313a1e2c0ef1dc50dd60028183047109766fd80dd9b9e37d406e8dcb078a382c278837504b90f161e28e0084bb135c6f381a704b90f1e193800b0dd10f1606e84ef1c150ede7ad8890876b0f8c1e78b3907f20fdc217807b041e09da1d8c3e3079e2ce41f884231ed90eb60c2873087470e142db43a1870a0a1a1cec3851e9e0e6e5b58340867b10bc5b740dd81ba373a0d5cf511eb6183c291814d029608840d98bfd0e5e165a06ecdfb067a037470581ab1b9637cc701815704ba0f8c59c83cf07e20fe42268ff1061e0c844f782271b0106ae705833d01ba37d46e5826f1c02055c0d5825d9a521c9c6bf41ab87c62ce41e78437085e0fdc015820f061e09dc0d581d51c0e382412e8c40872b124c450438186e20c421bccfa507d21d1a19ec0dd1c1638342708df51f063dc4137833d06f2069c6ee8d29001218f434a81391c0d0de66ea8df91bee0de46f5433d84de13847c18f711b8637246e381b91b8a04d41c286ad0df60cf431c835118160c4486e874681bb0374706437f8c5e1dba150c253024504d60dc838506c1037606e8dfa81db055c14d40dd81da37d46e580dd026a0a84275429b8c7a3d9c350829a854314bc453422f83660b1a09acdf51c1603b46e580dd045e04d4307800d09b20e040ab82a106aa0dfc28090010d320e0c203437fa0d235f2150c1571bde0c9c15086950d420a6c1804135801a04d41c0837f072a0c9c15085d2872b0d546f8859b03b632ea1c0c2811bf908be6fa80dd0702183c03083f7050a0e4c16381b31c0208bc815439389b215241dc807b0bd10e066fa8e0106eb38241ba8df2845f003435086ed0dc6117c6f940dd9f062f5426e851d026a378c6ef8de11bca03746e84135801a0e041aa822f02ae0e4c0c28681026a0c9c2cd8df08727374c6ed8385200108be6eb8dff045e37b21c0cdfd06ff38146f78375870a0aa2076cdfb09ea37d46e580ed050637d41408de681db3e0c5ea837506fe0d546ee81851c1203b46f9437596023e0c5ea8de31bde38146ec800d06e90dfe6e88de51bbe0de60dc838511e20d843564375870a06e41d783618e8224da1afc4e5204503762cd838503720372137c4e51ef507d60fa88e704dd0d761aa804c86670d5c3b2422f830a03b2013c38d038204b2010c06317ea00840b18fbb0666009c04b8ff3045e0f04011434f87aa3f1a1a5c21321290d1e7a78385142508ee272823a8663070420942ad864e0ab2183c327060d083e198820e867313c4307906b0836228208ec34d21ea11ca088c38106fe0f6c294811d21d5013e027811086570f241f54083848a020c7c642a783060a9a194c227149a0532093c3d1024e0f4a06dc56101b6146218ec2e503a10a761d8843507a108de2928347072608da14cc3b91fed036e26f9072808f139428f8047053a157414c80da861b14941a5834d07260782117c46d045d0c160d781ad852206b217dcf85212e23d217bc101156d042620884708093162c1b59033069a0124084830e85e3012435e42e187be0dd216bc18515e1032629590cd019217a2107c32f005507a610783df015207a4188420f86ce083a15cc19b1f0909ee381827a822b110408a42b7800e002c61642b5800e0d6c15a41e1886a078215ad02904c10ab600381de8557082c3a142a783723d5431c40a586d2029414e83151f560fb2047c193011d0a8e4988b6b117d0a8637686e305460c7209bc1371926135c26c8ffb0cc60034624413785060a841538c4d0c7a055c34a81ff026d0a9e1508283189a18ec80e42a387e23ecc17042a19926135c26c8ffb18910a7e0e08570853707fc0a64297871a404c38b429588a61922147c3f10846225a0d1c1c1034622d2142c0610c1e0a141fb85310b4a01ea143c62f0e060d045b5876885071e042f6800d01421ddc47485b9070e18bc381876907e2115c37340a1850e16e44748709051e23ac14186e50dde1e042f6800d09b21ea417883210fb6028418b8149844e24c2050c00d0002156c0508481172d02861d7865305e619ac0a88103172e014c0a4805901360284011428f8f521e042f6800d11d206dc48187da850f0b4c37342838f0217b4006862e8503003413ec6330c5e1a6c13dc6e51f8509de1b8830e818f105c063419d833a05d201dc03b182109d614c8557221509be28d84df1f0109a6113844884a306dc49d40fd807e01040bf80fc849f0e2c0de8ac2818b0794600825308460312125c9290c5e1bbc18f804f15b5091e0c48538847f13645eb423b89c2167426589f2846f0e540154235837a0de2118c36b119d087e0ab80091eca) (ReplayFast.packedGroup 6 0x109c21281190d6104ce743825b01d6089c6d2411f8d421ac4099815c82330e1c37681190e021d4c7bc902100ae01341d58405023e2c1c1fa4133826605b2061ce991d2a13bc0614201870e06dc10042179ee227cc200823a840b096c07582271b2d080610b834102661bec7a8815c82bf13c41af85230c1e04140c6813b04ca03841fd85b32152057c1cc41dd82523e24014413b8c1e148c09d81d98bd611a430141819da239ec0b48ed2802b005468040bd82ca010a00ac1d91dc600747838387075e431405e8f5107e208040c0852b03ba13c43078bfd20d608840a781b3058e165c1dc80150732124429941dd81fe431420283af0ca618bc3a48703070e0cd478e81dd038218d460581ff0d81077678e81c1210615bc02a8427084a0d120c0c3af1d2206040ee42019e0e43141f883af1ea20e1c05e8e970a5608045fe906b0442053c0d982c70a0e3f6a100c38709de43141f8862f0e92080431a8f2a8403088411385cf1b66181414f41dd81fe431420283af0ca618bc3a483871d2a22943ba81c103b90766771801d1e0e0e1c05e820103b2148c74c83351e41076631781d90a561c0c2ff85af1e4e0d747614201a18a03fc20283af0ca618bc3a48703070e3cb40e0837f2106077602b85710756109416641d9870e3a6405ec1b715aa00bc05e841c839f148c2ff418182ae06aa09cc38d018707041b040499da2055c81582510366406473d403d880e0002012cd2d0016389200ec0ef1c7e03bc680801d004a37ec32188cf11ba111401e838306d6012475e8e6f030a06dc0b686ad0d56194c2ad8057027204044b08d48809300740128dfb018600343218383088a0122061c03d1d2d00960e781810c86233c22280250186077410281d91836001431e82010e8508160e78181004a07742228643119e030c29481b7040a31841b48c8111e21ab43558f510ab640ac09c84110e220422102c1cf030200941ba81dd888a190c46780c3199e3154737800506d23a4c0c58d95044e227431a87151d2a3dc474c41cf801a060432188cf088a00940618e971a02190c4678445018606dc481868d187d060600e80ef1bf500f646782ed007a4102087c61d071a061406fc1b90c3a00bc3178251075e239431a8181054a1d240aa8653220a0b4402a40bf89de0f92040c10f065a1bc43454053844e402a024c1b7083a2554017c1b70ca9009646782e9208209d40fc401d81de020400e83c500a63404017802500da100c2948db5044e040c05f836b20660fe4024834d070608ac0d9890f0bce16ec4508f30817f040c113800d1d763af476181570b821a8434c81190cda1b5c87c809f03ba140c27f83170b32166c810822f1d7d00be012800d0a5213d401780be80a7014c062c0091acd02fe761870b1fb5014e040801d078a009668080250c7a0ebc31986c50ca6199c33e8db5044e040c83489030136054c0d9890f018a094c1c18205017e1ba41598052810303bc1e2801d039e02d41dd8239001a0f6412d808101be336a040c0eb044e36646d7808102ae0b5c6d843d981be39ba11cc3bb04720f360768cfc847318bc1dd81cf0a520f3420582391b290f3630f8e91024636ba1ddc529005e0eec0068cdb1b32048c73743bb8a52340431e8f311fb6107c74b41cf81de073c29483bb07b2096c07583cd044e002469143cd87b20eec31e86b1079a094445681571e36090c75d43d99a7e087c74843cd8c5e187c78f43bb994e087c67e41cf8a5200bc0e7800d0799073e077863d0d421ac468081cf044e282c74b41cf87b2365206fc52906d640cc040834d039e16ec21d820f00560eec06f42399b3202046d782391b61102e31e86a10a52102c47981b7070640ac8198eba88170ebc2948e6f1d22104c74c83f90815104e667864f1d290f3600480ef1a9108de22a850282d71234801859c82133f6c643405f9fb63cc200ec05f003a04240778c84821300140848529066a03bc78f41098a5213847ed8f31087e096408483d0803b00740778ec080bf007411b805f02d6104c60e821f18260f3460d441399a6001431e86950db2342a0b5ccdd199a305436c80051ec9017e11b801d078a05ac02f81b706ea322c815869d0d5e0f6612d8acc80bf017c62b8c55087e2ce410f8c2480bf001431e86951d3a055c565841311ca017c2108f71034e087c6a0405f9d3210fc38c83d109e604241ed805e82d70f640b5825b01d6089c61c43d987b2105e0768e7088271394750416b836e00140c1863d0d6205aa208cc7f185e0f3621f8b38846f0074294823719c213847ed8c230a52007411b841119c213847ed81831a06069c27b83cc882333342708fdb19a908de11b841106ea14a42708fdb190e3eec0848bf4882300746328375046f007473a8fbb17ea14a42708fdb1d3204261b1846d06d210fc84380a1021102a662a84751849028624c90ea803b00341e28529014200740548f1f087e096460083510c5107ee313897a81530034073401d81de3cc42778b01015200340008c851e4a062c1ad801d03f502a60068d6704161b04642818b1e49028600683c5082e104420980a9001a0f1431e86950d421ac422680a1117208dc7b88f1c889b33f436c8c1a8823105c00683c5082202a4210cccf1d2208de0ab83af11ca08dc0d5c4f10355105e00683c50a52104c7ed84170152))) (q (ReplayFast.packedGroup 6 0x2043a983f11f423b02040ce6b002e3aaa02ec357133e25ec0bf83d520823f8474b40578066082c00e801504ba015c346862f0c7a317c37286950602267c15d8c7302fe127c0a881f518ee043c63540578416017431e80570d2a020473683971d690206180899f11f63a2202ec035002e31c202bc20b00ae1bfc73640578c7a1a5427a820b133e05fc0c590411d161dfc01c8e8e806700cc01ec1b7083a080c2244033803a005412e8033006a0ba40d98017120630fa01acc4f18a600d40768c56806b315413e8137058631641d08c50802f005c7d040338066007400a825d01aa00d407182e920820e5c0bf81b30c7a1a841d78653007a3ab41c390c501fe053c481805500ae1014112805d090e020201ec3570079038e00e801504ba035407184170c5e1b9400e825d06ae40ec4bd83d51fc204ac73e40e381c604f4739403580021934317873f06b2062c29d80fb006904f628e84df1fb639da071c01d002a097406a862f0dca0d5c81d897b07aa3f84071812b970e10243178703070e4314191833b08f611442148b8b1635038e00e801504ba0d5c4bd83d51fc239f206ace8d05d206cc4818da8806730cc3468032818f060c1ab898b133e00d45b9903b08a2082407184090d0e0f5a019c01d1ac6007400a803304b9016e22182c3004500ce1d7865300660e1c86283f11f4234fc295826705d206cc02b8101027a1e4c06a40338002193431e86a10c5e1b9469d8d4515ca2ba4174904106ae06cc0bf803500662dcc0a5814f0d8209fc22e805b02aa08940dd409b81d206dc1c382010846026c3ac401383da0ddc0098040813f099c174808b8eb2022c4af409b819e094c17b408b887a1432028c5230c1e233409d40398a3a3f6a011c26705d207ac8204015813600e400a801d018e027c006800502be05b467083e31672069c1d883cf09ca345401183f700f604ac187869103a9008e59c843707c60f3c0d3833d16ba0ffc18484cb00a2022c0118fe682db336460c83b519f5057e04f800d018e00e400a847519c1027e063809b0072005400e815f19f20e8431e86a102da05dc1f181a7079e13941f8809f1a2a1da43af838306420754187416d874205b404f8d151ee20604030416d84fa0be431e86a102da17046834181850a0fc42f9415f88ea33e46708159874209f40c040c7807206fc01c809b002a00740af80c7074218f41d786a102b2027c0e581ab040b055c68541cb996a1c9c684417782ee32ba0d1c63d0d2a13dc1808d0a82bf00e404d801502be0e840c0827d034613bc27b857b19c213841618f8319a106060c084ef160234420dfc0091955068e68a85230bfe338a0c0cd150b5e344a0bbc5c119b905b6657827d1965057e00e803919f1056665185c11951031e6528cb10e4e33ca04fcd0d02ae41a465b409b807233b2013d01b004e1a841f8870107a6023621190828073005401c808d067a026c00680c7013e0e1c0ac83e316720f3c211843707e211f41078bb082b30e1c6cd8103044e02b433783f1079e3b2c19c8ec882a7148c06bc60f09e20564163409f802a00e4046809b000a003419e8ead07c62ce41e78423086e0fc4107830f06a2035c0818227013e3d2c33440d79b420ed461d40c7801a11d4063838702a6040c11380ad0cde08ac1f881b3079e0f7406b800d1d9610cc764415388ea366a063c00d018d026e01c80150266005401c808d013623e41d78f5102a614ac0af85c11dd9057e19a8d9c82a739fc2e08d90813704cc04d827d018f11d4756409b818e054c277809b07f9054e27a85b91f05031e47c8eff09de2c04740408d807200540468149018e06dc12d820102e2108c35683b707a5031e01c8015011a031c0a483870012001400680b51a86054c0af8103044e19bc1f883cf07a60f6c03d8c3300d20dc4235415f801234920a9c3871a96347c0ab8103044e02b4194822b07e206cc0b6414980123572063c08d001200140068039018e0e1c0a981490a56057c0818227015a19bc11583f1036605b417f90e71ae905b66138d511a9a3e2c070415f9a4e439c68f4153801206dc2238d24829334e468e84e1015a0b0c6a040c7818e06dc2238d20818f34840568d3b1a8a0bfc6ad40ad8716068a046c039002a023409983af1ea23bb42e0821f1a410236099808d0a5613d477f8fdb21ce3ab413e828281370ebc7a888b51b7d02360998eff09de2c041884039802a007401c808d0136003400280ad1e2e031c081822702921704350866d013e0fc41e783e31d6d052675a83b518e5031e6cb83b5187902b623a8eb681370bcc335801d002a00e4046806d018e36a40818227029241a4481894501360a8c1f9815502a606fc5e982550159031e00e8ed6811b06042958da9044e0a8c0e5825302bd00e600a801d045e0cf40b6800d000a05dc1f18b39079e10dc63c820f076a0c3c13b83ff018e022c011c37d011a00e4124802282ef0814736416d803a05da024c04902d908be00e8177030300246b141779d1a09a46d44049809206020b6ce7b0d1a31aa0afc3af0d823d440bf8177029d04ce1c3828682330a147b840df8716037a00ac0151a01017e7ed8d02802b046400a8005003a04cc771805f1e0e0e1c6428f3102be36d40d18f2a80bf14ac270805e826700347604119802a00740998ee31d2e06dc12d820102e2) (q (ReplayFast.packedGroup 6 0xbc07880ef039633246c581cf87ce37320e5c00b088203bc6648d8b037f042470e8d3305421d62078ce3f037e03c400e908707e2182465f41bf888206fc5b386088107020c1e941bb83760372078cdcd01e233220e2c3f1069d06fe0778cc8827b38fc0178e2701de38ba041c3f1052d01f602287d70eb101e609c86ac805f00bc72340758d5e05c2017ce23032238fc01780dd037e0e146c48235198d00be0df83851c7e06440e983b10436073409e81b913ce362411389ed005e0e141d0807900fa01d44648a050106210a09ec21b197e04f40e5402f838a00ba0e5c1bd13cd07161f88fa11a6506fe0c88e3a83770db43b441ab8ec21ba20d1c36904b1064671f80ef1c99053e0dc814e81b70bd4801836f203208f40cf819101b5061e0f0818387ba0a720aecacd1ea605720c0c203083905de28e8e2882db386c2738e6082bf0d6c0af406580ca1c04062416984b62a8a0afc59b048d056679980571cb505262cd81da827b34dc1058e1a826b096c6fa4015800e0052096c19902ca2c42095c52d14be41ec158831d0439047e00580071855043e00e8f48821338bc0038c4a81ff389c071800b006a34ba07dc2d3022a241a078c25b0855038e3b68c5f000a389a06fcd850026363206acc6700063542063ce2b001634c2062c6a10d622482061c38b11ed017602e857281530ce41e740a58502395204fc4e905f5026e1ed81e8808f0da4023408d85b6075a045c4e50149020617281c480bf1194195404f8916013a009c12f0025017625c80f108620dca02dc2031599015e0098e3e80a71cf485240498d86061a019c4ef026900be1c281b92015008e13d8ef4802b18bc381835713163f044bd4013803a005412e802f004600240098cab006a3402017c01300460024002800d003a005412e8c1518260b7c60d40138046007400a825d005e00cc024805300ae06dc02d803501d2026c781902b00261a7478286af0c01016e0048d63001202042728d6b02d235ba02bc033003a005412e8023005e012402980570012031400b8d4280a70024002805300b60b7c63883ed0101016e0048005185630bc1f5808080a7014c16f8c8480a730b400b8c24809300cc0178023003a005412e804900a606dc0a4803501d23b74815869d0d5e18040098ede80a7007400a825d004600cc024800900a6015e01a809f1d2d014e69d80171aad0126004800518520b7c636403380460024006801d002a097401981b700a60122019c02f00460024002800d003a005412e803300ba017c13382e9002e409c0d98eb31d76352475e838702ae22544af812d1d863afc15e83f101c100be0118009003a005412e805b005e138402b80811e0e11d46b14081836e0fa408f405789c20024002808100ae022c29580171fb6027c6b4408b870e13847dd8351118201341f886fb1f42073c061408189c202a42958017021100be02d80230012003400e801504ba00bc0db80538102014c01a809b1d65014e6a38d49070e3e841f880531a3d0206002800d18c900be0048005001a017402f852b04ce0ba48208017204e160c6a4895f005e3b0a02fcd39006a39ba02ecc4f002e318202dc023003a012406381b709c200240028fbb06a2038c07d805b1ee20f0c07f812b0716079a02dcc6d08ea30a2024c02300120014006801d002a097462e8d45006a3aaa019c02300120014006801d002a09747358c5d1a8a14ac13382e92082409c4af85831d5e00be15e805103a1008e011802f040a0a6a017c02f004600cc00e801504ba012467c83af09c234642778f71026a3452024c4e119a614ac00b805e805f33b4011c033003a00540248023005e016c0db89030101016e27081b71206043c31e86b10c0236ac8738f710a3a3c3a011c0490066007400a825d00b6022c862862f07e21c0c7d0805d042e03541cb8023011a3c7206ace9111ca3a52045c08b0886005c59c8e891a7a1c9c6c9405b803a005412e80330092138402d8387218a0ebc1f88fa100ba13bc7b88f830185017674c82e90366105202dc4e1003a005412e805b09de3e0c746405b9e12016c74740498066007406a805d036e059c31e86a10d6240ac02486011dd23bbc06f84e51ee23baa071cecf034e355202ec01d01c60172095cee108ea356a07fcedf08ea356207dcee508ea357a071c61d01be061413480e280bb138402e82c3030a14d476a40e389c236841fe8f7104de3bca06fc63d0d62180406f40d58066007400a825d01aa038c00b83971db9038e73f8e7d043e110c59c8d3a81ab00cc063c01d002a09742708e830a56005c7ed8ee481173a1c1cb8f02806700cc67080d50116007400a825d006633e406380e3079a00d40d140e382b23402063cc21055618bc31e80010e061b9434a864d018d03560198cec811700cc00e801504ba334c00b8d00805f06dc1c389030892089456a802f052a078a019c03d0065020649d81571b4d017676982cb1db100ce00e801504ba0174040801d002a0974820817f002e00cc17482670d82082c0458d66810318bc3778e830ea60fc47d08e9680bb007400a825d00ba3a1c7d083f11cf6364c113824a80af015c02ec0171e0d015e69e8e87006b03a42218fa1122e112c3ac4033807a00cc105801d002a097402b86ff0069015e01980570c5e1bbc31e86950416007400a825d00ba) (ReplayFast.packedGroup 6 0xe9c67c41259d1a3a8474e8079860e334a026c12502b600cc07c84ef009a095c67c8079026901367468ea106aa334c09c804c823305440b18027804e095c785811919f1009e746802719a504960ad803301f204946378ef51dae3a0c0dc81fa824b056c01980f9024a05140a181ad03ee04ec12b814706420c9c09e8f0a828f095c0dc8f11056a31e2092c15b006603e40b1812502773a3400a8c5a824b095c0dc8f1118f2057c78540f99d5a39d412b8eb6806700cc06887e11e6207240144033806601f67988f711e5500ce77180330a52056c7988ec11d2e3f6c78f8051036a0244642405182b63b041938f2506623402019cee30066056c7608191128e3a5c7988f071e3e0c9c03e8f2b027605440a28143014e084c0d0805101f2049203ec0c5070a437a019cf310322251c74b8f070066051c79540338066063c1c286ad0df60d4445c83411bf6108c03e41918322056c137cec1190a3c1c1998f1e8323064474b815b1d8232140038269807a34020c7c18f018909460db89508197032c1284261983233d41568cf2826b2b3401a813483f7001c130864104f5035e0038357128607ec38180d684cf001c1ab83431315095e06286ed0e020e7211bc00701c107ae0cc8a5f020a07662df812880531f84531834b0051072629582650c26076208cc1190c6104962788124829b07ac529413b864e13c4307813b04422ff42e483f10ba21cdc250413b829a27bc34c83f10dae08da065c3b30276032c15880e901760e3c0e442518c1e054c2cb84010732125c45041d983b217c20a3c4e31ee101463078523178201440a341b5800e247a0adc15b002606d40d384e9004906d60da8ee283bb190452a8920812714a4049406b89d20e1406286ed0e020c6c0358fd4836b34040ad81dd002600942748f311ee23cac1c681c1036a1a843a380c5203615c474b81510c0a099c29580d1178205120dacf711e560e34376870106361d9c1908f07036a233c1b18193073e190a0f9c38315bd07760ad8013004a13a40ee852b0fc20d2c5318f310052099430985f10bd63eac068860283bb3a5c68081b71bf6111c6da4193897210ec30890ea832342dc7984171920637020adc15b1e662fc41f88b390846346c78c88971e01056e79983e302b60a747a4415b865e0d8c18741198dfa406a057c263011202bc01441118326098c014410989d2051c7d8817f02a22bc2002c0050211038e2368110804b009466340e19286092202bc25f03390096070802500ad038672080259c6e064401240dd8a4a13c426e80dd053a132c1b1830c81bb0f6c185830c81af108c19d4025805e009472584f100de393410b85231ee20fc41fb82390846110c03d889701ba035c7098d850206056a030c52b03b9009671b8e4d01de38b4726802f1c963dc4012806104a213aa030cf710a5e202a012ce4d005e392c7b88025070e018411c842315aa001c0178f710472108c44b83f1189203840828265027501861c38e4d005e392c7b88025002e183c08c806108020e4c1f88287058e230417e8a5d0cb100960128e2281bf23fc5924025839605c406f8e111c4a38d40db80e3003a38c413e8025000e310c01a8dc5088e360a071ce3901bf392c0b88e4d03e6095c7138e1b036e00f400580e31a5e00d406e844701bd095e72581711c3638b40db8e4506aa0d7446086fb07e23d445948bfc83e73dc421f823882e338dc72587390a3613c472680610c1e04641f883f707060e4c18f858f0dd606cc357817103e60074805822701bd07ce0778e1282e3225c0f981708237125408d4255851e08e2128c4f50fd508e6307823907a1093e31782498dca1bbc22f40c7818e312a123c06908d508fe31786e505060c9c181875e81430d643ba409b87be10fc84380a1013508f610587208477166483842398a6611bc11f423598f631dc7b88c7c845f0e341c38f12844b03bc7664187830e049a0e2c2cf038a421a104c57f12ba40e202ec3d300ba0f4200fc01f0085081606783a906e5080622082d3201e0b1417890ee83eb138448341eb870621bc29c41e99f4201747f041cf839e34c20f3c00907410016006800518d1079631e83ac80cf3b2477c80671e71078e1aa83a283c3001439d41dba14a1be47ea41d78dca19420eac005001230da080c10113f5073e2b281cb805e38da0dfc41b0b8d00be0178e46836314b40d8402f805e38fc72681bf002e03bc12e8cc71c3602b46c441bf81de38ea0dec3bd21e506ee220812681b7148406d41b188822f3487a9089073d04e609c86fa82b706cc0ad4177a21606c40f282dd04d904f6277851480af015c70a40c7800634ca023c04705320e7a041c52d05b20b940e89084805f04f401780831c56388471f8cc51c3206dc0bb80c7000e311c01a8dc9088e361a0bbc1b71206361a09ece490107020c71140f186ae0dfa041c1bb01e20cdc0e98e3f005e331c0bb81cd037a0e1409e808307a6281c1f8829711820d1c12b835308fe182c38f842882ef06f409e83d307e20a5c3a9834704a61bac30285f11f9e05da0ddc0f11c7e00bc1d08cc91c5a002c1c28d8b1c3a073c0df88b508460bba041c13d04b6020a09ec3370846110c127825b01b903fe00383a081e338fc01780f11b0a04f4660838d198208d406e80ff1c7904f6660838d11de06ea078c13d1c7e)))) (q (q (ReplayFast.packedGroup 6 0xde01b806701de3d22033c94100ea14a47ee804300cd01d601e80431a2d00de01b80431e6200e42948f711fba3afc78e8327022500e64a08110806f00f46778cf11ee2046477c401b804e041c00d8683006e00e403a80d518be3dc412b8c6280eb009c005811f186a3dc461880c5031e0e1437682fd063500e60138007000603547b88124806f00dc614800b18b900de00380031a89006e083803d006e00e4021862f0dca04ec11a801b192a328403a8c6706aa0b0c57b8c8c803718bc3728043004e006c09680f51ee231a2096c14d1ee232440968c88829b323c0968c96827700f409d8ce30c5e1b94381803d04ce33ea09dc043007a009c00d813b19be3dc4672413b802a098201ccce719ae33bc6788c1719d23dc40c4827b19d6190431c4037807a04ec02180370a5e1ce466f8c1f19ee345c1ab8765007104ee01e8cec820f009c0838135856e35240018c60825b0d5457b4107804e32147838ec11dc6250c1ab80430dca2bdc79581071e3d018e3478c4f0016309200dc01b060a018a092c0271a9a03bc12b8d46820f058c00d8063211e0c1410c824d020d048e31e80c500f904460218f2e820314940a140f58086318a04dc1a301360b3a05ecf711e7d02e61c281ab06fd00e67b88d0f00723422056cd151ee23462043ce091ee2382a03fc7030dde334c3b38e8c80eb18f40628c9a808718f435081b90302053a014c66500fd009e013815b1d9a02b4013815b00ea04040cc85bf00521364021813503dd010e09280e9017a04b2014c1990b7e01dc01487e1205e246c05c801102222c4402180f5010e0dec25583d08203009c7808027025e04042718319193e0ab479e410180ea009c7a48d1b1ede327c7a38007038205c203ac0271e02009c0a9813b00ea370478c8d1b0246089c0db838701d603a4080822a80eb02b4013807505a6048c09d4147891a061a091cd1b1b82048c7064075815a009c0a98075029a04ec7a48dc11c1a25040a341538276009c68d803d000e327a0a6c4410101051e4848f46828b005464f41439ed23d2209dc0271d4d04d682d800f0a9502f609480bc824b065c12f81748223098c074808d14e1032e25d848f072902f60be811102f102b60138f32810303a44b1875880eb08547d1402780ea03bc0134051872236d2013c02700ea0144056819914be06cc26c90bd04a6414c2738f310326138c26b81eb02ca074402182eb01020d94103839f1802179c8458221154d02b6013815b1d82138c27380a91dc5014603a802709c6139c74b8ee31e62056c76080a91e3e0c9c0288db51a023cac11381b703e605aa054cc851e4a0ab478f4075804e139c26c812f02b601d40548ee311fa3b5c7568ef506aa00546378105033233b40bc85bf029204a477c40a980ea009c27184e709b2135c097815b1dc623f476b8eff1d5a3bd41aa801518de032c67681491df101d601384e309ce13640ad812500ea005c05480bd033205e40d98135015a0c9c09d84d9033205e408284e70b7e04a40ae413b870a252c56f82271b7502b601384d9033205e408284e3025e1fcc2df8db91a1604a40568f38826b01d40ad802709c6139c09280a9017a13640cc8179020a04d40ec8f12826b138c785832709ce051c78840bd81f2005409b8143191502a601384e709c6049403a84d9025e056c75b8ecb1d8a083403c8c65020a06640bc80a903b23b22054c19902f206cc2b283850b363ffc1a880bc80f304bc10684e31d8a139c03c8ec9047202a421183f1112e338203cc3590292338203ac02709ce138c09d80751e2e3d0409a8f3a80eb04ec01384e709c6049426c84d7025e05140a6807900ea054c065815d9a2a0c1c79f415381963ce203ac3850372054c193831b15be1bac101807482a73cdc1aa8aa3006a096c3f94079825e197403c87a0829b3c44785814d01963c4a0a6c327028f0cc467c4145827a04dc6458c7902870c1c610413d800e00540708f0a8277009c27384e3024a0cf426c84d7025e056c73a8eb71d963b14106813918ca04ec0658ec88277056c1c2859b1202366a09cc20d1d8a06241ac81db1d9208e4054814d086e0fdc0d98153005504960ad8f251d823c1c78f8033860e3402013c03301de009a01bcea5193a3b2c68c80070079009e01389470066056c01b8ed701ff3ab400a8c6e806f009c4a3803302b600dc0268125128e3dc485b8c99046e3ce201bc027128e00cc0ad80371e2e327407f8eca806f009c3f089470066056c85b80f9070a00a413281c90c2600dc15f81c702a206cc21182ef029503e675b8c79046e3c2a013c02701f2042e77c8f711dfd03e60ad8033004e013407c810b1e2e3a947a282c31e7604d47a080a702a200d468c8e0b04b6057209ac3071a31042e019802702b6013407c8f711e263a8c09a835106aa3cfc28e81a51fb63e1c0858042826b00d468a82511c120e1c0b440f981f2049678b8015193903e67b88f13002a3262026cecb1ee23b22013c033004e3c5c77f82571d49009e0ad803301f201340138e83024a31bc0538151006a33b46f9901b1ea622e2092c007023324146cf40278066013428e8fdb02b603e408c80a702a2009a08cc13b04ae31e4785800703ba0922026c15b006603e40268ef51dae3a0c1aa806519d901360ad803301f204640a1817f009a049412b8f0b064e) (q (ReplayFast.packedGroup 6 0x4452f80270a5a414c48680230252058409f8207217a007c0d9825300a1008e0e881af011d007e29682d301de0872008c52d217a06642b5828d027e00445884017803600042968017003e3f74798401f89c6006c000852d1fba007c0cd802314be41ec07781b3056206c4136856b028205440a586a112ca327200bc01b01a200a46428ee31e3e3c9400180171d820c9c0ef40178002006c04c80a306ce0d440bf8779002e37ec0fc8f328053000407780291e02327c4a18f3d03ae3d0a014c001005200cc077800100363b3404c80a312ca3cf47a38f4306a205fc0294033800203bc0008ecd00d63d22014cc6500ea327a011c4e300c5007e00d80010a5a3f747a4852d1fba138c21f80750586096487a811d01c603241e5401780063eda000c0011e0e000477180170002007c00d80771e66251c2718f1f00663c9200fc01b1e663b042748946802f000477180170002006c7998f31216e09ba00bc0011e0e0004771800109d2321400180b900fa3cca000c01b002e00040978ed7003e3adc0058f19128e093c3f5401f803613a44a38f18802f000476b801b002e3c6478b90b701f1005e00d802700ce13a40008c790006006c78c80171bea007c1038fb102a207fc802401f80520f541898315037a0f42000c01b0002066403b801f004e010c026852b020a42f40bc858704a606cc02c80570c66016c7af80550c5e0e1c0118eac80af006c0cc800b0022366c09f82070721013602f80438136006a000c01f00f603fc03d8057004e010c097807f0002013411f820c809b0e8400a804c80030004326862f00360d641bf808704f601e476540878a56021c46f817f016d01fe013804318ca0b2413d81370742092464c82c3191501ee00d802709d201fc0498067013e024477a80b900f5024600d802706b202a46f9852b01220002054c359003614ac27480270172000404380918c9a024446f409f89d231bc05c8c9d1ee23262049c4e900363d247808f6f013d01fe0018c9f193a009c00d84e900ce324c63790b71ee2322c64c838500fe3082033c4e90125007e00d8017003e019c02fc01b00ee017c7664067803e006c00b8057828a3b3200fc01b002e009c02b801f1e01015e274891b2126015c10c401f803613a400b801f00ce027e05c8f4680cf006c00b8066803f006c00b801e8137066401384e91f0a027c849819d0431024e0cd82b9013e425c8468218812305fc04f817a80ff07041bc405d800602e200fc52709d2050a00dc01b003e01740778e9680eb13a404d405d9d4e006e00f805d0122006a038c1bb1c1901ae274894080bb009c02e8d6700ba01ac038405d80e2017400f84e3004e03bc6bc800b1e02093c79e407180ba13a4760805d09d2089400f405d803e01740138d67004e01960778d7880bb017400f806501de002c091406580ba007c0058f491282247c7a3405d803e006c02e8f0101263ab202ec065003e006c02e80931d81019600f80ef00bb006c00f8ecd02023d0c1b586bd1e8e0c847dd8d1b06623cf2018c44100b9007e0188e8d00623a5c01880271a86007c0188e7519a63a0c0058132803f00c474680311d06006c00f84e900623a9c7508cd31d4a0e1c1f48f710e8e3a8c0e080971f4a3a72018c0650062009c6b18eb719f2002c01e40658036019400fc0a7034a0ddc00f81ec80cb009c00d8031012e13a478c8f171dae3c4467c8f0b1ee204240db8f13039a074c11781af0b5a01c2018c03100ca139c274812f1d823b8c6808f25060e1d12032c031004e359c77180651d8201ae005826880cb3ccc035807c8063006c01884e709d2009c03281e900fe3ab46f98d5d00ea33b203fc4e309ce13a4013805b007a06dc03f800b1ade0c1c6b5407f9bce111c6cd405b9a22338402d8caa8063006c01880a7034a08cc013816104320a4c01f4075801623e2018c01b0062009c032807502163ab46ae800b023101d600d803100ca009c0f48257009a02b4043803d036e0e1c12d800b15460d546b74065804e3b346bc805f9e86016e005827c8063025c02f805b1dea042c7768ced071600c202dc06b015a0fa435086b100b6282a02fc0971e923c04035805f1e8d00fe008803e806301940188fcf0e6a248a02fc4f105c2006403a83db00bd01ee05e8f4080eb032c138402980520842031c5251f51017e1078381005500e602f81bf07dd00de170843700f6083c1c0401b804e04bc00d803709d2138c0e18e9700c63a9c73a8c5b1d060c9c0e2813c806f006c01380371a86000c62d4037803600dc01c807501363a0c317807e80eb006c74b40398036316c00d80371d2e3a0c73a8ea51ee23a8c07780f11d1900de753801b804e04bc00d84e909ce138c01b80390087010c632800b1865010e00380031a9d00e601c804318ca31bc1278c8a808700e401e8ced008603bc09e8eb71d963b2409c842f047100e677180a90e9500de3418ecd1e66327c78080e11e79006e013801b006e00e403a809b1ace000c6424075804e35e4033c003193d00e601b801b0072026c08080748073010c03e80391e6900de00d8037018a03540018067193d035606a80271ac635dc0358f711ae503560138d78818b009c63780031ab9019e64e8c791ee201ac64c4037807a006c01b8ced19f201ac0564037807a346a00dc027003600dc34180ef0269) (ReplayFast.packedGroup 6 0xf417c801300da04bc1058727044e01e412583f107e60f4c22081171e923cf41e98441085a108c753821b1c1a036c2598103018216242ec892f0e6624b2014c065001200cc0148133007a015a014c013001204cc6d1862f0052048480c403380260024773862f00660e1c01e8f351e520f1c74d80bf1e4500ce381835d1a0900a63728703003f3f0c77b400f800600040e5802d001e000c00e801f006600d40148ecc806b00b4007801f0066000c00e808b1d9900ce004852d0006007405f80331e01007e00f8002801f003c018c003005f007478040218a5a000c00e800102ee07ba007c02100060004017802d006a00c40108003000214b400e8f491e66049c2778fdb085a10d40f88039001e0a74041812b02ee039412340358012000c296801d1d9a00ce0738052806302d4001852d003a00aa010c02d0006000401780090a5a0cd4001801d066e059c0108052805b000c00081cf002635e2007c42d09ae132c0c1800e805701c47994023809204c483440219d4e3d240238f188033004c6e0400f80720a72003c00b02b2008c003400b8002000a003c00b07ba0f840748035000e0104034802a800f002c00783dd003200d401d802d000e00d4010828b12f90086074875900fa10e416c82dd01ee06a2003c00b006a0064007803b005a08b41f183e10066001c074819f06f612f41b98279079205f426d8020805b0f74074895f019e0a2c21c804b01ee00c40ca80af010a00b2019c03312be0a2c158817304d500ce28682bd097a02ec0cf837a801f00d400583dd07c2003c015c02b087209c47a4401980160f840748019008a003c01f84188033000472c803500160f741f080e902fe066400c8423087200ac03480410d220efc01b895f0a1a00ca01bc25301fa3a9a018c28b11b209aa010c5cf1e91003e03983c10089002e005800f207203a40cc8b11042a01dc022806b05ce158a007c57f00423f8481c8291010210c421c842302fe15fc074800f0162010401583510d2203dc1df803105ba02340d480011cb20cfc38186410066257c129816f1d4d00ce0208351199608b42c98ea7021a3992018c26b00f9006600c80808043003c039401981e60b8c16c80d9042a00fc09f400b841203a481c82d9051201f2003c0e9055e08a412282410111000e72d8003000e398c00c8e688007395c0108e550006386c2718e5f02da13640038e63046e3134127800b1a6e332c1838e59091a061c73340219cd2000c70d84e9000e398c00ccf711ccd000e0038e630006146c297812f1cce13c40378e55001a395c0ac823f1ed1000e7338e5b1cc2001c73180031b9e39a422180508007000c72781850006393c31681e11cd200240068c4d1a6e0ed472a40078042395c0018e4f0032001c70d80311caa00346c7840f199500c672b80071c36021c0218e588033396c00c8e59000e386c0198e55001a0e8472b40198066373c00c8e5b004600c2019c0191b9e00cc72c82311cd100ce72b8007009a386a010c00702b100660018e4f000e386c0f08c4c800f39a400380911cb1001e72b8ccb0716006472a8e69025e001c626802106a20d54730816d127e029c0d28e5f02a208ec7c340219996006472a80031c9e285408683270041001e665838b003239540018e4f000e0d5c800810d0043025472f40199cae13a47348565003202cc6268e5b00ea069c72c805d1a6d00667308e5b09d239a40018e4f0042025c72f859b00320f6c01b83d319960fc430340218006393c73480751cb23134010818906b2076c72f40039cae332c0478e5900c2398c1c58e691cce396c29580331c363f7472f80031caa035c1838c4d00ee3982001c0611cb639a40198e1b1cc6023c72c8ccb076213a469b894700ce313473080030141018629380611ed2399a030cccb011e396472d8e57070e39a4733828700c2395410b84e504a90186003800d0016313470d8d37033216fc030409181de396a047ce5b010f03bc734407f800608f203ec0d302360332030c105031a018203dc1850c5901960328d1a80f30554111838880d713a4849891b034e0862032c06319950076000801c80c7004c02fc0010049016e0008e2500263ac202cc0011c66004c77840578002387c0098e8480ab037c37440538002390c0098f3c80a308e47b8403380663964734812f01de0562023c4ef03e900ce7318e671cd200cc72b8047009b04bc0218158808f0e1405f8e5f05523952019ce57025e056401980438762079c69b4033825e05641c2852b0066010c72982a91cb9010e02181e31ca9010e728800d06aa0dfa019c4f51fb6029414140299fee0b040d18046804f24ac1ad818b0e7a14ea011c0e90882081200fc001021d006e2928146802f07540634011870e1bbc381839b0ea500060008027002e357400d81990002009c011852d20f62434008801f1acd008e00d80770002009c6b78001004e008c27484e31ac6353c6b583071955008e00d80271236424c10c82890339005e00080271ace000401380650002009c6b18c331aba005c27484e31a9e0ccc6b540178002009c6ae8d63002e009c000801b1a9e30cc6bc852b066635dc7ee8d6a802f00040138d67004e00046b1801b004235ac00b80671add005e000802718660d640008027003635e47c18d7709e235cc0a48caa8003005c00d81990002))) (q (q (ReplayFast.packedGroup 4 0x4c1138001120a2424153800904ba327c0038d78803f0004012801300a6007c076815b001a3b3200fc0131af2087c02940198006006402f401b800a001c6a94015802601ec6de80118c5a089c011400f802a000c0ad800f00ca007c001801b002635e416a8010803f006c00180131e010056001801b0026003c19b8ecd002a007c64f401b80be000a007c003000200940018031003a3d2400d803100060074766815b01ba003a00dc01b005a000c018852d001a039c00e8f491e7a327c07d8fdb017e0a0c02a80210d6a009c03f832504e602aa00dc031005a000c006852d003a3d24015802900ca37046bc864f00363d1a018c0030062004c78c40318006000471d402d8062000c0008e3100263b6a00fc0030002009403180370072003400f802d1959007e0018001004a0034031800704ba007c65c8da3026636b200fc003000200940318065001a000c31783af0e061b9432980330a4e0cd401a85af1e32004400f40398006018c7664037800600040128063001200a401b8ce4805b000c000802500c600dc0168d611aca354c293827d002235ec6b881fd017e35b201bc00300020094031802900b604cc75c40359e1a004402c4033820618bc019801101863bf2019cedb0c9e3c52014c0131e66004c78080190052004c78c80650012) (ReplayFast.packedGroup 3 0x3403d4011802200042208025016a007411383d107a60f541f880130c5e240c8348769013a1d7c49486e502ae0e0c1d2840d009e0d2434583510de22dcc1964013801a002400d4011801e0004012801d04023a9c0f08c9e800b000c0038019001e000400280250a3e0dbc81b8243003a089c008800d1cf2175c0758ce4800b0074000800502b6005c0094005800200740028013804a004600e80130c7a1a8428f852f044e407414184dd022a007c0088cbc803f003c74f8fdb1d51004e481800f036e3a9a003c003000e003c0318ea6800f0064001801f00be004c0038f470b5e3d0c0f2800d00123b340ad8d78800f)) (q (ReplayFast.packedGroup 1 0xc017800300be000c000815b0032001c0028011003a003c7538e0d1af2002400a40018032001c0018005002200740008e4d001e3a9c7668e0d1e86) (ReplayFast.packedGroup 0 0x58159000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24447 : (runProg 6 (evenMask 217) (s24447,get4 s24447 0) p24447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h25 h50 h57 h67 h68 h89 h122
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u57 (R u49 (R u25 Z2902 25) 49) 57)
  have u59 := (R u57 (R u49 (R u25 Z2908 25) 49) 57)
  have u61 := (R u57 (R u49 (R u25 Z2911 25) 49) 57)
  have u41 := (R u57 (R u49 (R u25 Z2913 25) 49) 57)
  have good : Claims4 f s24447 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4926,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u57 (R u25 Z1261 25) 57),Z5551,(R u57 (R u25 Z1261 25) 57),(R u57 (R u25 Z1261 25) 57)⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R Z6692 u58 58) u122 122),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3208,(R (R Z7476 u58 58) u122 122),Z3208,Z3208⟩⟩,⟨⟨Z497,Z5030,Z497,Z497⟩,⟨(R u32 Z1532 32),Z6042,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),(R Z7017 u41 41),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3452,(R Z7655 u99 99),Z3452,Z3452⟩⟩,⟨⟨Z724,Z5183,Z724,Z724⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6260 u75 75) u99 99),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R (R Z7155 u41 41) u58 58) u71 71) u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3668,(R (R (R (R Z7795 u58 58) u61 61) u99 99) u122 122),Z3668,Z3668⟩⟩,⟨⟨Z1100,Z5343,Z1100,Z1100⟩,⟨Z1976,(R Z6458 u99 99),Z1976,Z1976⟩,⟨Z2827,(R (R Z7306 u61 61) u75 75),Z2827,Z2827⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4944,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1360,Z5603,Z1360,Z1360⟩,⟨(R u112 Z2287 112),(R (R (R Z6898 u58 58) u71 71) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7508,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z565,Z5068,Z565,Z565⟩,⟨(R u32 Z1575 32),(R (R Z6090 u58 58) u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2437 112),(R (R Z7036 u59 59) u61 61),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3505,(R (R Z7679 u58 58) u122 122),Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5231,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6309,Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R (R Z7179 u75 75) u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3741,(R (R Z7821 u41 41) u59 59),Z3741,Z3741⟩⟩,⟨⟨Z1133,Z5396,Z1133,Z1133⟩,⟨(R (R Z2029 u71 71) u99 99),(R Z6535 u99 99),(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,⟨Z2866,(R (R (R Z7368 u59 59) u75 75) u99 99),Z2866,Z2866⟩,Z4757⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4970,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1440 96),Z5633,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2339,(R (R Z6943 u58 58) u122 122),Z2339,Z2339⟩,⟨Z3328,(R (R Z7551 u41 41) u61 61),Z3328,Z3328⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5100,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),(R (R Z6134 u71 71) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2476 112),(R Z7087 u71 71),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3555,(R (R (R Z7751 u41 41) u58 58) u122 122),Z3555,Z3555⟩⟩,⟨⟨(R Z931 u81 81),Z5263,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6361,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2764,Z7234,Z2764,Z2764⟩,⟨Z3820,(R (R (R Z7846 u58 58) u59 59) u122 122),Z3820,Z3820⟩⟩,⟨⟨Z1167,Z5456,Z1167,Z1167⟩,⟨(R u112 Z2071 112),(R (R Z6596 u59 59) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3043,(R (R (R (R Z7396 u58 58) u61 61) u75 75) u122 122),Z3043,Z3043⟩,Z4777⟩⟩,⟨⟨⟨Z377,Z4995,Z377,Z377⟩,⟨Z1501,Z5744,Z1501,Z1501⟩,⟨(R u48 Z2363 48),(R Z6994 u41 41),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3397,(R (R (R Z7624 u58 58) u83 83) u122 122),Z3397,Z3397⟩⟩,⟨⟨Z680,Z5131,Z680,Z680⟩,⟨(R u96 Z1647 96),Z6178,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2551 113),(R (R (R Z7134 u58 58) u71 71) u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3635,(R (R Z7778 u41 41) u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u68 Z1029 68),Z5304,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1950,(R Z6410 u83 83),Z1950,Z1950⟩,⟨Z2785,(R (R Z7264 u61 61) u99 99),Z2785,Z2785⟩,Z3861⟩,⟨⟨(R u32 Z1215 32),Z5498,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2169,(R Z6638 u41 41),Z2169,Z2169⟩,⟨Z3103,Z7447,Z3103,Z3103⟩,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4931,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u25 Z1312 25),Z5562,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u48 Z2253 48),(R (R (R Z6702 u58 58) u59 59) u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3233 u59 59) u61 61),(R (R Z7483 u58 58) u122 122),(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5046,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1546 96),(R Z6050 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2409 48),Z7023,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3460,Z7661,Z3460,Z3460⟩⟩,⟨⟨Z738,Z5197,Z738,Z738⟩,⟨Z1750,(R Z6272 u75 75),Z1750,Z1750⟩,⟨Z2668,(R Z7159 u71 71),Z2668,Z2668⟩,⟨Z3677,(R (R Z7801 u41 41) u59 59),Z3677,Z3677⟩⟩,⟨⟨Z1105,Z5354,Z1105,Z1105⟩,⟨Z1992,(R Z6466 u41 41),Z1992,Z1992⟩,⟨Z2832,(R (R (R Z7317 u58 58) u75 75) u122 122),Z2832,Z2832⟩,Z4736⟩⟩,⟨⟨⟨Z261,Z4952,Z261,Z261⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5612,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z6908 u99 99),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7526,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z588,Z5072,Z588,Z588⟩,⟨(R u32 Z1580 32),(R Z6098 u61 61),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2460 48),(R Z7047 u71 71),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3515,(R (R Z7687 u59 59) u61 61),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5240,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1840 u4 4),Z6320,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2724 113),(R (R Z7199 u58 58) u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3760,(R (R Z7826 u41 41) u61 61),Z3760,Z3760⟩⟩,⟨⟨Z1143,Z5418,Z1143,Z1143⟩,⟨(R u48 Z2039 48),(R (R Z6557 u58 58) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2876,(R (R (R Z7374 u58 58) u75 75) u122 122),Z2876,Z2876⟩,Z4763⟩⟩,⟨⟨⟨Z308,Z4974,Z308,Z308⟩,⟨(R u96 Z1450 96),Z5664,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2343,(R (R Z6956 u58 58) u122 122),Z2343,Z2343⟩,⟨Z3339,(R Z7563 u61 61),Z3339,Z3339⟩⟩,⟨⟨Z648,Z5107,Z648,Z648⟩,⟨(R u32 Z1630 32),(R (R Z6142 u41 41) u71 71),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2480 112),(R (R Z7094 u61 61) u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3569,(R (R Z7763 u58 58) u122 122),Z3569,Z3569⟩⟩,⟨⟨Z941,Z5267,Z941,Z941⟩,⟨(R (R Z1919 u69 69) u97 97),Z6370,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2771,(R Z7250 u41 41),Z2771,Z2771⟩,⟨Z3825,(R (R (R (R Z7852 u58 58) u59 59) u61 61) u122 122),Z3825,Z3825⟩⟩,⟨⟨(R (R Z1195 u71 71) u83 83),Z5465,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z2110,(R Z6602 u41 41),Z2110,Z2110⟩,⟨(R Z3047 u121 121),Z7407,(R Z3047 u121 121),(R Z3047 u121 121)⟩,Z4782⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5002,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R Z1513 u89 89),Z5760,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2377 112),(R Z7000 u61 61),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3425,(R (R (R (R Z7631 u58 58) u61 61) u83 83) u122 122),Z3425,Z3425⟩⟩,⟨⟨Z702,Z5139,Z702,Z702⟩,⟨(R u96 Z1651 96),(R Z6199 u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2558 113),(R (R Z7140 u71 71) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3644,(R Z7782 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z1044,Z5318,Z1044,Z1044⟩,⟨Z1956,(R Z6418 u83 83),Z1956,Z1956⟩,⟨Z2796,(R (R Z7276 u41 41) u59 59),Z2796,Z2796⟩,Z3868⟩,⟨⟨(R u32 Z1221 32),Z5514,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2183 u122 122),(R (R Z6646 u41 41) u59 59),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3152 u121 121),(R Z7452 u61 61),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4907⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),Z4935,(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,⟨(R Z1333 u58 58),Z5571,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2269 112),(R (R Z6712 u59 59) u61 61),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3249,(R (R Z7492 u83 83) u99 99),Z3249,Z3249⟩⟩,⟨⟨(R Z511 u66 66),Z5060,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1556 96),Z6070,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2429 112),Z7027,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3488,(R Z7667 u41 41),Z3488,Z3488⟩⟩,⟨⟨Z748,Z5213,Z748,Z748⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6288 u59 59) u75 75),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2674,(R (R (R Z7164 u58 58) u71 71) u122 122),Z2674,Z2674⟩,⟨Z3708,(R (R Z7809 u58 58) u122 122),Z3708,Z3708⟩⟩,⟨⟨Z1121,Z5375,Z1121,Z1121⟩,⟨Z2002,Z6480,Z2002,Z2002⟩,⟨Z2836,(R (R Z7334 u75 75) u99 99),Z2836,Z2836⟩,Z4743⟩⟩,⟨⟨⟨Z267,Z4959,Z267,Z267⟩,⟨(R u32 Z1414 32),Z5619,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2328,Z6913,Z2328,Z2328⟩,⟨Z3320,(R Z7531 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u68 Z606 68),Z5080,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1600 96),(R Z6113 u71 71),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2467 48),(R (R Z7060 u71 71) u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3524,(R (R Z7740 u61 61) u99 99),Z3524,Z3524⟩⟩,⟨⟨Z894,Z5247,Z894,Z894⟩,⟨(R u68 Z1859 68),Z6328,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2748,Z7211,Z2748,Z2748⟩,⟨Z3764,(R (R (R (R Z7830 u41 41) u58 58) u59 59) u122 122),Z3764,Z3764⟩⟩,⟨⟨Z1147,Z5424,Z1147,Z1147⟩,⟨(R u48 Z2048 48),(R Z6572 u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2891,(R (R Z7378 u41 41) u75 75),Z2891,Z2891⟩,Z4769⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4981,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),Z5683,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2349 48),(R Z6973 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3380,(R Z7591 u83 83),Z3380,Z3380⟩⟩,⟨⟨(R Z668 u69 69),Z5117,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1636 32),(R (R (R Z6158 u58 58) u71 71) u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2484 112),(R Z7114 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3614,(R Z7770 u99 99),Z3614,Z3614⟩⟩,⟨⟨Z989,Z5280,Z989,Z989⟩,⟨Z1924,Z6385,Z1924,Z1924⟩,⟨Z2776,(R Z7255 u59 59),Z2776,Z2776⟩,Z3829⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5474,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6618 u58 58) u122 122),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3052,Z7424,Z3052,Z3052⟩,Z4814⟩⟩,⟨⟨⟨Z471,Z5012,Z471,Z471⟩,⟨(R Z1518 u89 89),(R Z5883 u71 71),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2387 112),(R Z7009 u41 41),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3432,Z7646,Z3432,Z3432⟩⟩,⟨⟨Z706,Z5143,Z706,Z706⟩,⟨(R u96 Z1655 96),Z6216,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2612 113),(R (R (R Z7144 u61 61) u71 71) u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3654,(R (R Z7786 u61 61) u99 99),Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5330,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1963,(R Z6434 u83 83),Z1963,Z1963⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7286 u61 61),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3876⟩,⟨⟨(R u96 Z1236 96),Z5535,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,(R (R Z6664 u58 58) u122 122),Z2189,Z2189⟩,⟨(R Z3157 u121 121),(R Z7457 u99 99),(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),Z4939,(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,⟨(R (R Z1356 u89 89) u122 122),Z5598,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u112 Z2279 112),(R Z6893 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3262,(R Z7497 u83 83),Z3262,Z3262⟩⟩,⟨⟨Z531,Z5064,Z531,Z531⟩,⟨(R u96 Z1560 96),Z6082,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2433 112),(R (R Z7031 u58 58) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3498,(R (R Z7671 u41 41) u59 59),Z3498,Z3498⟩⟩,⟨⟨(R Z774 u71 71),Z5223,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6294,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2680,(R (R (R (R Z7170 u58 58) u59 59) u71 71) u122 122),Z2680,Z2680⟩,⟨Z3719,(R (R (R Z7816 u58 58) u61 61) u122 122),Z3719,Z3719⟩⟩,⟨⟨Z1127,Z5384,Z1127,Z1127⟩,⟨(R (R Z2025 u71 71) u99 99),(R Z6486 u59 59),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2840,(R (R Z7355 u41 41) u75 75),Z2840,Z2840⟩,Z4751⟩⟩,⟨⟨⟨Z288,Z4966,Z288,Z288⟩,⟨(R u32 Z1426 32),Z5626,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2334,(R Z6922 u75 75),Z2334,Z2334⟩,⟨Z3324,(R (R Z7538 u61 61) u99 99),Z3324,Z3324⟩⟩,⟨⟨Z622,Z5091,Z622,Z622⟩,⟨(R u96 Z1604 96),(R Z6122 u71 71),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7067 u61 61) u71 71) u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3531,(R Z7747 u61 61),Z3531,Z3531⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5259,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1873,(R (R Z6340 u58 58) u122 122),Z1873,Z1873⟩,⟨(R (R Z2757 u50 50) u53 53),Z7228,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3810,(R (R Z7837 u58 58) u122 122),Z3810,Z3810⟩⟩,⟨⟨Z1161,Z5435,Z1161,Z1161⟩,⟨(R u112 Z2064 112),(R Z6588 u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3032,(R (R (R Z7385 u58 58) u75 75) u122 122),Z3032,Z3032⟩,Z4773⟩⟩,⟨⟨⟨Z353,Z4990,Z353,Z353⟩,⟨Z1480,Z5712,Z1480,Z1480⟩,⟨(R u48 Z2359 48),Z6978,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3392,(R (R (R Z7609 u58 58) u83 83) u122 122),Z3392,Z3392⟩⟩,⟨⟨Z676,Z5122,Z676,Z676⟩,⟨(R u96 Z1643 96),(R (R Z6166 u61 61) u71 71),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2507 113),(R Z7129 u71 71),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3618,(R (R Z7774 u59 59) u99 99),Z3618,Z3618⟩⟩,⟨⟨(R Z1010 u4 4),Z5289,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1934,(R Z6394 u59 59),Z1934,Z1934⟩,⟨Z2781,(R Z7260 u99 99),Z2781,Z2781⟩,Z3854⟩,⟨⟨(R u32 Z1206 32),Z5483,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2162 u58 58),(R Z6625 u61 61),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3086,Z7429,Z3086,Z3086⟩,Z4843⟩⟩,⟨⟨⟨Z476,Z5021,Z476,Z476⟩,⟨(R u32 Z1522 32),(R Z6029 u71 71),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2401,(R (R Z7013 u58 58) u122 122),Z2401,Z2401⟩,⟨Z3437,(R Z7651 u61 61),Z3437,Z3437⟩⟩,⟨⟨Z719,Z5147,Z719,Z719⟩,⟨Z1712,(R Z6226 u59 59),Z1712,Z1712⟩,⟨Z2646,(R (R (R Z7149 u58 58) u71 71) u122 122),Z2646,Z2646⟩,⟨Z3661,(R (R (R Z7791 u58 58) u99 99) u122 122),Z3661,Z3661⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5334,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1970,(R (R Z6444 u59 59) u83 83),Z1970,Z1970⟩,⟨Z2820,(R (R (R Z7291 u58 58) u61 61) u122 122),Z2820,Z2820⟩,Z3880⟩,⟨⟨(R u96 Z1244 96),Z5544,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2227,Z6676,Z2227,Z2227⟩,⟨(R Z3184 u58 58),(R Z7470 u41 41),(R Z3184 u58 58),(R Z3184 u58 58)⟩,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z40 1),Z4927,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 (R u25 Z1267 25) 57),Z5552,(R u57 (R u25 Z1267 25) 57),(R u57 (R u25 Z1267 25) 57)⟩,⟨Z2242,(R Z6697 u61 61),Z2242,Z2242⟩,⟨(R Z3210 u122 122),(R Z7478 u61 61),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z498,Z5035,Z498,Z498⟩,⟨(R u32 Z1533 32),Z6045,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2406 48),(R Z7018 u41 41),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3455,(R (R (R Z7657 u58 58) u99 99) u122 122),Z3455,Z3455⟩⟩,⟨⟨Z735,Z5184,Z735,Z735⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6262 u75 75),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7156 u41 41) u59 59) u71 71),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3670,(R Z7797 u41 41),Z3670,Z3670⟩⟩,⟨⟨Z1101,Z5344,Z1101,Z1101⟩,⟨Z1977,Z6462,Z1977,Z1977⟩,⟨Z2828,(R (R Z7311 u75 75) u99 99),Z2828,Z2828⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4945,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1368,Z5608,Z1368,Z1368⟩,⟨Z2295,(R (R Z6899 u59 59) u71 71),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7509 u58 58) u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z568,Z5069,Z568,Z568⟩,⟨(R u32 Z1576 32),(R (R Z6092 u58 58) u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2456 48),(R (R Z7037 u71 71) u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3506,(R (R Z7682 u58 58) u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5234,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1819,(R Z6314 u99 99),Z1819,Z1819⟩,⟨(R u113 Z2718 113),(R (R Z7181 u41 41) u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3756,(R (R Z7822 u41 41) u61 61),Z3756,Z3756⟩⟩,⟨⟨Z1138,Z5397,Z1138,Z1138⟩,⟨(R u48 Z2032 48),Z6538,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2867,(R (R (R Z7369 u61 61) u75 75) u99 99),Z2867,Z2867⟩,Z4758⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4971,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1444 96),Z5637,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2340,(R Z6950 u99 99),Z2340,Z2340⟩,⟨Z3333,(R (R Z7554 u58 58) u122 122),Z3333,Z3333⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5102,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1627 32),(R (R Z6136 u71 71) u99 99),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2477 112),(R (R Z7088 u41 41) u71 71),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3559,(R (R Z7752 u41 41) u59 59),Z3559,Z3559⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5264,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1899,Z6363,Z1899,Z1899⟩,⟨Z2768,(R (R Z7235 u58 58) u122 122),Z2768,Z2768⟩,⟨Z3821,(R (R (R Z7847 u58 58) u61 61) u122 122),Z3821,Z3821⟩⟩,⟨⟨Z1172,Z5457,Z1172,Z1172⟩,⟨(R u112 Z2073 112),(R (R Z6597 u61 61) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3044,Z7399,Z3044,Z3044⟩,Z4778⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4996,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1506,Z5745,Z1506,Z1506⟩,⟨(R u48 Z2364 48),Z6997,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3399,(R (R (R Z7627 u58 58) u83 83) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z694,Z5132,Z694,Z694⟩,⟨(R u96 Z1648 96),(R Z6182 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2552 113),(R (R Z7135 u59 59) u71 71),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,(R (R (R (R Z7779 u41 41) u58 58) u99 99) u122 122),Z3639,Z3639⟩⟩,⟨⟨(R u68 Z1031 68),Z5305,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1951,(R (R Z6413 u83 83) u99 99),Z1951,Z1951⟩,⟨Z2786,(R (R Z7269 u58 58) u122 122),Z2786,Z2786⟩,Z3863⟩,⟨⟨(R u32 Z1216 32),Z5511,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2171,(R (R (R Z6641 u41 41) u58 58) u122 122),Z2171,Z2171⟩,⟨(R Z3104 u122 122),Z7448,(R Z3104 u122 122),(R Z3104 u122 122)⟩,Z4880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4932,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u25 Z1315 25),Z5563,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u48 Z2255 48),(R (R (R Z6704 u58 58) u59 59) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3234 u59 59) u61 61),(R (R (R Z7486 u58 58) u59 59) u122 122),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5057,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1547 96),Z6054,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2410 48),(R (R Z7024 u58 58) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3463,Z7662,Z3463,Z3463⟩⟩,⟨⟨Z739,Z5199,Z739,Z739⟩,⟨Z1755,(R (R (R Z6281 u58 58) u75 75) u122 122),Z1755,Z1755⟩,⟨Z2671,(R (R (R Z7160 u58 58) u71 71) u122 122),Z2671,Z2671⟩,⟨Z3679,(R (R Z7805 u58 58) u122 122),Z3679,Z3679⟩⟩,⟨⟨Z1114,Z5368,Z1114,Z1114⟩,⟨Z1993,(R Z6467 u41 41),Z1993,Z1993⟩,⟨Z2833,(R (R Z7319 u61 61) u75 75),Z2833,Z2833⟩,Z4737⟩⟩,⟨⟨⟨Z262,Z4956,Z262,Z262⟩,⟨(R (R Z1408 u83 83) u89 89),Z5616,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R Z2319 u61 61),Z6909,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3317,Z7527,Z3317,Z3317⟩⟩,⟨⟨(R Z590 u4 4),Z5074,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1581 32),(R Z6102 u71 71),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2462 48),(R (R (R Z7050 u58 58) u71 71) u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3517,(R (R Z7734 u41 41) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5242,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1843 u4 4),(R Z6322 u41 41),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2725 113),Z7205,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3761,(R (R (R Z7827 u41 41) u58 58) u122 122),Z3761,Z3761⟩⟩,⟨⟨Z1144,Z5421,Z1144,Z1144⟩,⟨(R u48 Z2041 48),(R (R Z6558 u58 58) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2887,(R (R Z7375 u59 59) u75 75),Z2887,Z2887⟩,Z4764⟩⟩,⟨⟨⟨Z309,Z4975,Z309,Z309⟩,⟨(R u96 Z1451 96),Z5671,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2344,(R Z6958 u61 61),Z2344,Z2344⟩,⟨Z3341,(R (R (R Z7564 u58 58) u59 59) u122 122),Z3341,Z3341⟩⟩,⟨⟨Z654,Z5108,Z654,Z654⟩,⟨(R u32 Z1632 32),(R (R Z6144 u41 41) u71 71),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2481 112),(R (R (R (R Z7104 u58 58) u71 71) u83 83) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3594,(R (R (R Z7766 u58 58) u59 59) u122 122),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5269,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6374 u41 41),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2773,Z7251,Z2773,Z2773⟩,Z3826⟩,⟨⟨(R Z1196 u83 83),Z5466,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6614,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z3048 u121 121),(R (R Z7408 u58 58) u122 122),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z4789⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5004,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R Z1514 u89 89),Z5767,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2378 112),(R Z7001 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3427,(R Z7643 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z703,Z5140,Z703,Z703⟩,⟨(R u96 Z1652 96),Z6202,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2574 u122 122),(R (R Z7141 u71 71) u99 99),(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3645,(R Z7783 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5319,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1957,(R Z6420 u83 83),Z1957,Z1957⟩,⟨Z2797,(R (R Z7280 u58 58) u122 122),Z2797,Z2797⟩,Z3873⟩,⟨⟨(R u96 Z1229 96),Z5520,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2184,(R (R Z6650 u41 41) u61 61),Z2184,Z2184⟩,⟨(R Z3153 u121 121),(R (R Z7454 u41 41) u99 99),(R Z3153 u121 121),(R Z3153 u121 121)⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z4936,(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,⟨Z1347,Z5581,Z1347,Z1347⟩,⟨(R u112 Z2273 112),(R Z6884 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3250,(R Z7493 u83 83),Z3250,Z3250⟩⟩,⟨⟨Z518,Z5061,Z518,Z518⟩,⟨(R u96 Z1557 96),(R Z6074 u41 41),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2430 112),(R (R Z7028 u58 58) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3491,(R Z7668 u41 41),Z3491,Z3491⟩⟩,⟨⟨Z749,Z5214,Z749,Z749⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6290 u61 61) u75 75),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2676,(R (R Z7165 u59 59) u71 71),Z2676,Z2676⟩,⟨Z3710,(R (R Z7812 u58 58) u122 122),Z3710,Z3710⟩⟩,⟨⟨Z1122,Z5376,Z1122,Z1122⟩,⟨Z2006,(R (R Z6481 u58 58) u122 122),Z2006,Z2006⟩,⟨Z2837,(R Z7335 u75 75),Z2837,Z2837⟩,Z4745⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4960,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1419 32),Z5620,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2329,(R (R Z6914 u58 58) u122 122),Z2329,Z2329⟩,⟨Z3321,(R Z7533 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R Z614 u75 75),Z5082,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1601 96),(R Z6114 u71 71),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2468 48),(R (R Z7063 u71 71) u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3525,(R Z7741 u41 41),Z3525,Z3525⟩⟩,⟨⟨Z895,Z5250,Z895,Z895⟩,⟨(R u68 Z1860 68),Z6332,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2749,(R Z7214 u61 61),Z2749,Z2749⟩,⟨Z3793,(R (R (R (R Z7831 u41 41) u58 58) u61 61) u122 122),Z3793,Z3793⟩⟩,⟨⟨Z1148,Z5430,Z1148,Z1148⟩,⟨(R u48 Z2050 48),(R (R Z6574 u41 41) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2892,(R (R Z7379 u41 41) u75 75),Z2892,Z2892⟩,Z4770⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4982,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1466,Z5684,Z1466,Z1466⟩,⟨(R u48 Z2350 48),Z6974,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3384,(R Z7592 u83 83),Z3384,Z3384⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5118,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1637 32),(R (R Z6162 u59 59) u71 71),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2485 112),(R (R (R Z7115 u58 58) u71 71) u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3615,(R Z7771 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z990,Z5286,Z990,Z990⟩,⟨Z1929,(R (R Z6389 u58 58) u122 122),Z1929,Z1929⟩,⟨Z2777,(R Z7256 u61 61),Z2777,Z2777⟩,Z3830⟩,⟨⟨(R (R Z1200 u71 71) u83 83),Z5476,(R (R Z1200 u71 71) u83 83),(R (R Z1200 u71 71) u83 83)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6619 u58 58) u122 122),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7425 u99 99),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩,Z4817⟩⟩,⟨⟨⟨Z472,Z5013,Z472,Z472⟩,⟨Z1519,(R Z5903 u83 83),Z1519,Z1519⟩,⟨(R u112 Z2388 112),Z7010,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3433,Z7647,Z3433,Z3433⟩⟩,⟨⟨Z714,Z5144,Z714,Z714⟩,⟨(R u96 Z1656 96),Z6218,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2626 u83 83) u99 99),(R Z7146 u71 71),(R (R Z2626 u83 83) u99 99),(R (R Z2626 u83 83) u99 99)⟩,⟨Z3656,(R Z7787 u99 99),Z3656,Z3656⟩⟩,⟨⟨Z1070,Z5331,Z1070,Z1070⟩,⟨Z1966,(R Z6436 u83 83),Z1966,Z1966⟩,⟨Z2817,(R (R Z7287 u58 58) u122 122),Z2817,Z2817⟩,Z3877⟩,⟨⟨(R u96 Z1238 96),Z5537,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2198,(R Z6670 u61 61),Z2198,Z2198⟩,⟨Z3158,(R (R (R Z7458 u58 58) u99 99) u122 122),Z3158,Z3158⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4941,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R Z1357 u89 89) u122 122),Z5599,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R u112 Z2280 112),(R (R Z6894 u41 41) u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7498 u58 58) u83 83) u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5065,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z6085,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2434 112),(R Z7032 u59 59),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3500,(R (R Z7672 u41 41) u61 61),Z3500,Z3500⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5224,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6296,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7171 u58 58) u61 61) u71 71) u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3733,(R Z7818 u41 41),Z3733,Z3733⟩⟩,⟨⟨Z1128,Z5389,Z1128,Z1128⟩,⟨(R (R Z2026 u71 71) u99 99),(R Z6490 u61 61),(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,⟨Z2841,(R (R (R Z7359 u58 58) u75 75) u122 122),Z2841,Z2841⟩,Z4752⟩⟩,⟨⟨⟨Z289,Z4967,Z289,Z289⟩,⟨(R u32 Z1430 32),Z5627,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2335,(R (R Z6923 u75 75) u99 99),Z2335,Z2335⟩,⟨Z3325,(R (R Z7543 u58 58) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z628,Z5093,Z628,Z628⟩,⟨(R u96 Z1605 96),(R Z6129 u71 71),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2473 112),(R (R Z7073 u71 71) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3533,(R Z7748 u41 41),Z3533,Z3533⟩⟩,⟨⟨Z920,Z5260,Z920,Z920⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6346 u61 61),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7229 u99 99),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3813,(R (R (R Z7840 u58 58) u59 59) u122 122),Z3813,Z3813⟩⟩,⟨⟨Z1162,Z5436,Z1162,Z1162⟩,⟨(R u112 Z2065 112),(R (R (R Z6590 u58 58) u99 99) u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3034,(R (R (R Z7389 u58 58) u75 75) u122 122),Z3034,Z3034⟩,Z4774⟩⟩,⟨⟨⟨Z356,Z4992,Z356,Z356⟩,⟨(R u25 Z1483 25),Z5720,(R u25 Z1483 25),(R u25 Z1483 25)⟩,⟨(R u48 Z2360 48),(R (R Z6979 u58 58) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3393,(R (R (R (R Z7615 u41 41) u58 58) u83 83) u122 122),Z3393,Z3393⟩⟩,⟨⟨Z677,Z5126,Z677,Z677⟩,⟨(R u96 Z1644 96),(R (R Z6168 u61 61) u71 71),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2511 113),(R (R Z7130 u41 41) u71 71),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,(R (R Z7775 u61 61) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R Z1014 u4 4),Z5290,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1943,(R Z6402 u83 83),Z1943,Z1943⟩,⟨Z2782,(R Z7261 u99 99),Z2782,Z2782⟩,Z3858⟩,⟨⟨(R u32 Z1209 32),Z5487,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2164,(R Z6626 u61 61),Z2164,Z2164⟩,⟨(R Z3099 u122 122),Z7430,(R Z3099 u122 122),(R Z3099 u122 122)⟩,Z4854⟩⟩,⟨⟨⟨Z478,Z5023,Z478,Z478⟩,⟨(R u32 Z1523 32),(R Z6030 u71 71),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),(R Z7014 u59 59),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3439,(R Z7652 u99 99),Z3439,Z3439⟩⟩,⟨⟨Z720,Z5160,Z720,Z720⟩,⟨Z1723,(R Z6230 u61 61),Z1723,Z1723⟩,⟨Z2647,(R (R Z7150 u59 59) u71 71),Z2647,Z2647⟩,⟨Z3663,(R (R Z7792 u59 59) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5336,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1971,(R (R Z6446 u61 61) u83 83),Z1971,Z1971⟩,⟨Z2821,(R (R Z7292 u59 59) u61 61),Z2821,Z2821⟩,Z3881⟩,⟨⟨(R u96 Z1245 96),Z5547,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2237 u75 75) u99 99),(R (R Z6677 u58 58) u122 122),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R Z3205 u122 122),(R (R (R Z7471 u41 41) u58 58) u122 122),(R Z3205 u122 122),(R Z3205 u122 122)⟩,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z4928,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5559,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u48 Z2247 48),(R Z6698 u61 61),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,Z7479,Z3211,Z3211⟩⟩,⟨⟨Z501,Z5036,Z501,Z501⟩,⟨(R u32 Z1534 32),Z6046,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z7019 u41 41) u58 58) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3456,(R (R Z7659 u61 61) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z736,Z5185,Z736,Z736⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6264 u75 75),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2661,(R (R (R Z7157 u41 41) u61 61) u71 71),Z2661,Z2661⟩,⟨Z3672,(R Z7798 u41 41),Z3672,Z3672⟩⟩,⟨⟨Z1102,Z5345,Z1102,Z1102⟩,⟨Z1989,Z6464,Z1989,Z1989⟩,⟨Z2830,(R Z7312 u75 75),Z2830,Z2830⟩,Z4733⟩⟩,⟨⟨⟨Z247,Z4946,Z247,Z247⟩,⟨(R u25 Z1371 25),Z5609,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2304,Z6905,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7522 u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z569,Z5070,Z569,Z569⟩,⟨(R u32 Z1578 32),(R Z6094 u59 59),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),(R Z7045 u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3510,(R (R (R Z7685 u58 58) u59 59) u122 122),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5238,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1820,(R Z6316 u99 99),Z1820,Z1820⟩,⟨(R u113 Z2719 113),(R (R (R Z7185 u58 58) u75 75) u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3758,(R (R (R Z7824 u41 41) u58 58) u122 122),Z3758,Z3758⟩⟩,⟨⟨Z1140,Z5402,Z1140,Z1140⟩,⟨(R u48 Z2035 48),Z6545,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2869,(R (R Z7370 u41 41) u75 75),Z2869,Z2869⟩,Z4760⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4972,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1445 96),Z5642,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2341,Z6951,Z2341,Z2341⟩,⟨Z3335,(R (R Z7558 u58 58) u122 122),Z3335,Z3335⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5104,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),(R Z6138 u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2478 112),(R Z7091 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3560,(R (R Z7756 u58 58) u122 122),Z3560,Z3560⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5265,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1900,(R Z6365 u99 99),Z1900,Z1900⟩,⟨Z2769,(R Z7248 u99 99),Z2769,Z2769⟩,⟨Z3823,(R (R (R Z7849 u58 58) u59 59) u122 122),Z3823,Z3823⟩⟩,⟨⟨Z1178,Z5459,Z1178,Z1178⟩,⟨(R u112 Z2074 112),(R (R Z6598 u61 61) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3045,(R Z7402 u99 99),Z3045,Z3045⟩,Z4779⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4998,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1507,Z5746,Z1507,Z1507⟩,⟨(R u112 Z2375 112),(R (R Z6998 u58 58) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3417,(R (R Z7629 u61 61) u83 83),Z3417,Z3417⟩⟩,⟨⟨Z695,Z5133,Z695,Z695⟩,⟨(R u96 Z1649 96),(R Z6197 u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2554 113),(R (R Z7136 u61 61) u71 71),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,(R (R (R Z7780 u41 41) u59 59) u99 99),Z3641,Z3641⟩⟩,⟨⟨(R Z1037 u83 83),Z5306,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1954,(R (R Z6414 u83 83) u99 99),Z1954,Z1954⟩,⟨Z2787,(R Z7271 u61 61),Z2787,Z2787⟩,Z3864⟩,⟨⟨(R u32 Z1218 32),Z5512,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2177,(R (R (R Z6642 u41 41) u58 58) u122 122),Z2177,Z2177⟩,⟨Z3141,Z7449,Z3141,Z3141⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4933,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1321,Z5564,Z1321,Z1321⟩,⟨(R u48 Z2260 48),(R (R (R Z6705 u58 58) u61 61) u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3236 u59 59),(R (R (R Z7487 u58 58) u61 61) u122 122),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5058,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1548 96),(R Z6065 u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2411 48),(R Z7025 u59 59),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3465,(R (R Z7664 u58 58) u122 122),Z3465,Z3465⟩⟩,⟨⟨Z740,Z5203,Z740,Z740⟩,⟨(R Z1759 u97 97),(R (R (R Z6282 u58 58) u75 75) u122 122),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2672,(R (R Z7161 u59 59) u71 71),Z2672,Z2672⟩,⟨Z3686,(R Z7807 u61 61),Z3686,Z3686⟩⟩,⟨⟨Z1117,Z5373,Z1117,Z1117⟩,⟨Z1996,Z6476,Z1996,Z1996⟩,⟨Z2834,(R (R Z7324 u75 75) u83 83),Z2834,Z2834⟩,Z4740⟩⟩,⟨⟨⟨Z263,Z4957,Z263,Z263⟩,⟨(R (R Z1409 u75 75) u89 89),Z5617,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2326,(R Z6910 u41 41),Z2326,Z2326⟩,⟨Z3318,(R (R Z7528 u58 58) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R Z591 u4 4),Z5077,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1582 32),(R (R Z6106 u71 71) u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2464 48),(R (R Z7052 u61 61) u71 71),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3519,(R (R (R Z7738 u58 58) u99 99) u122 122),Z3519,Z3519⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5244,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1844 u4 4),(R Z6324 u41 41),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2726 113),(R Z7206 u99 99),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3762,(R (R Z7828 u41 41) u59 59),Z3762,Z3762⟩⟩,⟨⟨Z1145,Z5422,Z1145,Z1145⟩,⟨(R u48 Z2045 48),(R Z6569 u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2888,(R (R Z7376 u61 61) u75 75),Z2888,Z2888⟩,Z4765⟩⟩,⟨⟨⟨Z310,Z4978,Z310,Z310⟩,⟨(R u96 Z1452 96),Z5680,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2345,(R (R (R Z6968 u58 58) u83 83) u122 122),Z2345,Z2345⟩,⟨Z3372,(R (R (R Z7565 u58 58) u61 61) u122 122),Z3372,Z3372⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5110,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1633 32),(R Z6152 u71 71),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2482 112),(R Z7108 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3596,(R (R (R Z7767 u58 58) u61 61) u122 122),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5272,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6381,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2774,Z7253,Z2774,Z2774⟩,Z3827⟩,⟨⟨(R (R Z1197 u71 71) u83 83),Z5472,(R (R Z1197 u71 71) u83 83),(R (R Z1197 u71 71) u83 83)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6616,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3049 u121 121),(R Z7410 u61 61),(R Z3049 u121 121),(R Z3049 u121 121)⟩,Z4799⟩⟩,⟨⟨⟨Z459,Z5006,Z459,Z459⟩,⟨(R Z1515 u89 89),Z5773,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2385 112),(R (R Z7002 u41 41) u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3428,Z7644,Z3428,Z3428⟩⟩,⟨⟨Z704,Z5141,Z704,Z704⟩,⟨(R u96 Z1653 96),(R Z6206 u41 41),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7142 u58 58) u71 71) u99 99) u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3649,(R (R (R Z7784 u58 58) u99 99) u122 122),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5320,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1959,(R (R Z6422 u41 41) u83 83),Z1959,Z1959⟩,⟨Z2807,(R Z7282 u61 61),Z2807,Z2807⟩,Z3874⟩,⟨⟨(R u96 Z1232 96),Z5524,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2185 u122 122),Z6660,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3154 u121 121),(R Z7455 u99 99),(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),Z4937,(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,⟨Z1350,Z5582,Z1350,Z1350⟩,⟨(R u112 Z2274 112),(R Z6891 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3260,(R (R Z7494 u41 41) u83 83),Z3260,Z3260⟩⟩,⟨⟨Z519,Z5062,Z519,Z519⟩,⟨(R u96 Z1558 96),(R Z6076 u41 41),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2431 112),(R Z7029 u59 59),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3495,(R Z7669 u41 41),Z3495,Z3495⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5215,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6292 u61 61) u75 75),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2677,(R (R (R Z7167 u58 58) u71 71) u122 122),Z2677,Z2677⟩,⟨Z3713,(R Z7814 u61 61),Z3713,Z3713⟩⟩,⟨⟨Z1124,Z5381,Z1124,Z1124⟩,⟨Z2017,(R (R Z6482 u58 58) u122 122),Z2017,Z2017⟩,⟨Z2838,(R (R Z7336 u41 41) u75 75),Z2838,Z2838⟩,Z4746⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4961,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1424 32),Z5624,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2332,(R Z6915 u59 59),Z2332,Z2332⟩,⟨Z3322,(R Z7534 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z618,Z5083,Z618,Z618⟩,⟨(R u96 Z1602 96),(R (R Z6118 u71 71) u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2469 48),(R (R Z7064 u71 71) u75 75),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3528,Z7742,Z3528,Z3528⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5253,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1865 u99 99),Z6334,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2750,(R Z7217 u83 83),Z2750,Z2750⟩,⟨Z3795,(R (R (R Z7832 u41 41) u59 59) u61 61),Z3795,Z3795⟩⟩,⟨⟨Z1151,Z5433,Z1151,Z1151⟩,⟨(R u112 Z2058 112),(R Z6584 u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3030,(R (R (R (R Z7380 u41 41) u58 58) u75 75) u122 122),Z3030,Z3030⟩,Z4771⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4983,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u25 Z1472 25),Z5689,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u48 Z2351 48),(R Z6975 u41 41),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3385,(R (R (R Z7594 u58 58) u83 83) u122 122),Z3385,Z3385⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5119,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1639 32),(R (R Z6164 u59 59) u71 71),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2487 112),(R (R Z7116 u59 59) u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3616,(R Z7772 u99 99),Z3616,Z3616⟩⟩,⟨⟨Z991,Z5287,Z991,Z991⟩,⟨Z1930,(R (R Z6390 u58 58) u122 122),Z1930,Z1930⟩,⟨Z2778,(R Z7257 u99 99),Z2778,Z2778⟩,Z3831⟩,⟨⟨Z1201,Z5480,Z1201,Z1201⟩,⟨Z2136,(R (R Z6620 u58 58) u122 122),Z2136,Z2136⟩,⟨(R Z3077 u59 59),(R Z7427 u41 41),(R Z3077 u59 59),(R Z3077 u59 59)⟩,Z4818⟩⟩,⟨⟨⟨Z473,Z5014,Z473,Z473⟩,⟨(R u32 Z1520 32),(R (R Z5943 u58 58) u122 122),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2389 112),Z7011,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3434,(R (R Z7649 u58 58) u122 122),Z3434,Z3434⟩⟩,⟨⟨Z715,Z5145,Z715,Z715⟩,⟨(R u96 Z1657 96),(R (R Z6222 u58 58) u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2628,(R Z7147 u71 71),Z2628,Z2628⟩,⟨Z3658,(R (R (R Z7788 u58 58) u99 99) u122 122),Z3658,Z3658⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5332,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1968,(R (R (R Z6440 u58 58) u83 83) u122 122),Z1968,Z1968⟩,⟨Z2818,(R Z7288 u59 59),Z2818,Z2818⟩,Z3878⟩,⟨⟨(R u96 Z1241 96),Z5542,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z6672 u61 61),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R (R Z3181 u58 58) u61 61),(R (R Z7465 u58 58) u122 122),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩,Z4917⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4942,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R (R Z1358 u89 89) u122 122),Z5600,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u112 Z2281 112),(R Z6895 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7500 u61 61) u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5066,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z6086,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7034 u58 58) u59 59) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3501,(R (R Z7675 u58 58) u122 122),Z3501,Z3501⟩⟩,⟨⟨Z777,Z5227,Z777,Z777⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6298 u83 83),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2712 113),(R Z7176 u75 75),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3735,(R Z7819 u41 41),Z3735,Z3735⟩⟩,⟨⟨Z1129,Z5391,Z1129,Z1129⟩,⟨(R Z2027 u71 71),(R Z6533 u99 99),(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2864,(R (R Z7364 u75 75) u99 99),Z2864,Z2864⟩,Z4753⟩⟩,⟨⟨⟨Z293,Z4968,Z293,Z293⟩,⟨(R u32 Z1431 32),Z5631,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2337,(R Z6924 u75 75),Z2337,Z2337⟩,⟨Z3326,(R Z7545 u61 61),Z3326,Z3326⟩⟩,⟨⟨Z634,Z5095,Z634,Z634⟩,⟨(R u96 Z1606 96),(R Z6130 u71 71),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2474 112),(R (R Z7081 u61 61) u71 71),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3534,(R Z7749 u41 41),Z3534,Z3534⟩⟩,⟨⟨Z922,Z5261,Z922,Z922⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6349 u83 83),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2762,Z7230,Z2762,Z2762⟩,⟨Z3816,(R (R (R Z7841 u58 58) u61 61) u122 122),Z3816,Z3816⟩⟩,⟨⟨Z1164,Z5442,Z1164,Z1164⟩,⟨(R u112 Z2067 112),(R (R (R Z6592 u58 58) u99 99) u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,(R (R Z7391 u61 61) u75 75),Z3035,Z3035⟩,Z4775⟩⟩,⟨⟨⟨Z357,Z4993,Z357,Z357⟩,⟨(R Z1490 u61 61),Z5727,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u48 Z2361 48),(R Z6992 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3394,(R Z7618 u83 83),Z3394,Z3394⟩⟩,⟨⟨Z678,Z5127,Z678,Z678⟩,⟨(R u96 Z1645 96),Z6174,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z7131 u71 71),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3620,(R (R Z7776 u41 41) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R Z1015 u4 4),Z5298,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1945,(R Z6404 u83 83),Z1945,Z1945⟩,⟨Z2783,(R (R (R Z7262 u58 58) u99 99) u122 122),Z2783,Z2783⟩,Z3859⟩,⟨⟨(R u32 Z1210 32),Z5489,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2166,(R Z6630 u41 41),Z2166,Z2166⟩,⟨(R Z3100 u122 122),(R (R Z7431 u58 58) u122 122),(R Z3100 u122 122),(R Z3100 u122 122)⟩,Z4860⟩⟩,⟨⟨⟨Z479,Z5028,Z479,Z479⟩,⟨(R u32 Z1530 32),Z6034,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),(R Z7015 u61 61),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3445,(R (R Z7653 u41 41) u99 99),Z3445,Z3445⟩⟩,⟨⟨Z721,Z5167,Z721,Z721⟩,⟨Z1725,(R Z6237 u75 75),Z1725,Z1725⟩,⟨Z2648,(R (R Z7152 u41 41) u71 71),Z2648,Z2648⟩,⟨Z3665,(R (R Z7793 u61 61) u99 99),Z3665,Z3665⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5337,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1972,(R (R Z6448 u61 61) u83 83),Z1972,Z1972⟩,⟨Z2822,(R (R Z7298 u75 75) u99 99),Z2822,Z2822⟩,Z3882⟩,⟨⟨(R u96 Z1247 96),Z5548,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2239 u75 75) u99 99),(R (R Z6680 u58 58) u122 122),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨(R Z3206 u122 122),Z7474,(R Z3206 u122 122),(R Z3206 u122 122)⟩,Z4923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z4929,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,Z5561,Z1307,Z1307⟩,⟨(R u48 Z2249 48),(R Z6700 u61 61),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3232 u59 59) u61 61),(R (R Z7480 u58 58) u122 122),(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨Z504,Z5041,Z504,Z504⟩,⟨(R u32 Z1535 32),Z6048,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2408 48),(R (R Z7020 u41 41) u59 59),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3458,(R Z7660 u41 41),Z3458,Z3458⟩⟩,⟨⟨Z737,Z5186,Z737,Z737⟩,⟨Z1749,(R (R Z6267 u41 41) u75 75),Z1749,Z1749⟩,⟨Z2665,(R Z7158 u71 71),Z2665,Z2665⟩,⟨Z3675,(R (R (R Z7800 u41 41) u58 58) u122 122),Z3675,Z3675⟩⟩,⟨⟨Z1103,Z5346,Z1103,Z1103⟩,⟨Z1990,(R Z6465 u41 41),Z1990,Z1990⟩,⟨Z2831,(R Z7316 u75 75),Z2831,Z2831⟩,Z4734⟩⟩,⟨⟨⟨Z258,Z4951,Z258,Z258⟩,⟨(R u25 Z1374 25),Z5610,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2310,Z6907,Z2310,Z2310⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7523,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z586 u4 4),Z5071,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u32 Z1579 32),(R Z6096 u59 59),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2458 48),(R (R Z7046 u41 41) u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3512,(R (R (R Z7686 u58 58) u61 61) u122 122),Z3512,Z3512⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5239,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1821,Z6318,Z1821,Z1821⟩,⟨(R u113 Z2720 113),(R (R Z7186 u59 59) u75 75),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3759,(R (R Z7825 u41 41) u59 59),Z3759,Z3759⟩⟩,⟨⟨Z1142,Z5407,Z1142,Z1142⟩,⟨(R u48 Z2038 48),Z6556,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2872,(R Z7371 u75 75),Z2872,Z2872⟩,Z4762⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4973,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1446 96),Z5658,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2342,Z6955,Z2342,Z2342⟩,⟨Z3337,(R (R Z7561 u58 58) u122 122),Z3337,Z3337⟩⟩,⟨⟨Z647,Z5106,Z647,Z647⟩,⟨(R u32 Z1629 32),(R Z6140 u71 71),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2479 112),(R (R (R Z7092 u58 58) u71 71) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3566,(R (R Z7760 u58 58) u122 122),Z3566,Z3566⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5266,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1918 u97 97),(R Z6366 u99 99),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2770,Z7249,Z2770,Z2770⟩,⟨Z3824,(R (R (R Z7850 u58 58) u61 61) u122 122),Z3824,Z3824⟩⟩,⟨⟨Z1189,Z5464,Z1189,Z1189⟩,⟨(R u112 Z2076 112),(R (R Z6600 u61 61) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3046 u121 121),Z7406,(R Z3046 u121 121),(R Z3046 u121 121)⟩,Z4780⟩⟩,⟨⟨⟨(R u68 Z391 68),Z5001,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1512,Z5754,Z1512,Z1512⟩,⟨(R u112 Z2376 112),(R Z6999 u59 59),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3424,(R (R (R (R Z7630 u58 58) u59 59) u83 83) u122 122),Z3424,Z3424⟩⟩,⟨⟨Z697,Z5138,Z697,Z697⟩,⟨(R u96 Z1650 96),(R Z6198 u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2555 113),(R (R Z7137 u71 71) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3642,(R (R (R Z7781 u41 41) u61 61) u99 99),Z3642,Z3642⟩⟩,⟨⟨Z1042,Z5317,Z1042,Z1042⟩,⟨Z1955,(R (R Z6416 u83 83) u99 99),Z1955,Z1955⟩,⟨Z2795,(R (R (R Z7275 u41 41) u58 58) u122 122),Z2795,Z2795⟩,Z3866⟩,⟨⟨(R u32 Z1219 32),Z5513,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2180,(R (R (R Z6644 u41 41) u58 58) u122 122),Z2180,Z2180⟩,⟨Z3147,(R (R Z7450 u58 58) u122 122),Z3147,Z3147⟩,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z4934,(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,⟨Z1324,Z5567,Z1324,Z1324⟩,⟨(R u48 Z2261 48),(R (R (R Z6706 u58 58) u61 61) u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3248,(R Z7491 u83 83),Z3248,Z3248⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5059,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1549 96),(R Z6066 u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2428 112),(R Z7026 u61 61),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3467,(R Z7665 u59 59),Z3467,Z3467⟩⟩,⟨⟨Z747,Z5211,Z747,Z747⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z6284 u58 58) u75 75) u122 122),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2673,(R Z7163 u71 71),Z2673,Z2673⟩,⟨Z3688,Z7808,Z3688,Z3688⟩⟩,⟨⟨Z1119,Z5374,Z1119,Z1119⟩,⟨Z1997,Z6478,Z1997,Z1997⟩,⟨Z2835,(R (R (R (R Z7329 u58 58) u75 75) u83 83) u122 122),Z2835,Z2835⟩,Z4742⟩⟩,⟨⟨⟨Z265,Z4958,Z265,Z265⟩,⟨(R (R Z1411 u75 75) u83 83),Z5618,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2327,Z6911,Z2327,Z2327⟩,⟨Z3319,(R Z7530 u61 61),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z605 68),Z5079,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1599 96),(R Z6110 u71 71),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2466 48),(R (R Z7058 u71 71) u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3521,(R (R Z7739 u59 59) u99 99),Z3521,Z3521⟩⟩,⟨⟨Z883,Z5245,Z883,Z883⟩,⟨(R u68 Z1857 68),Z6326,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2734,Z7207,Z2734,Z2734⟩,⟨Z3763,(R (R Z7829 u41 41) u61 61),Z3763,Z3763⟩⟩,⟨⟨Z1146,Z5423,Z1146,Z1146⟩,⟨(R u48 Z2047 48),(R Z6570 u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2890,(R (R Z7377 u41 41) u75 75),Z2890,Z2890⟩,Z4768⟩⟩,⟨⟨⟨Z320,Z4980,Z320,Z320⟩,⟨(R u96 Z1457 96),Z5681,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2348,Z6972,Z2348,Z2348⟩,⟨Z3375,(R (R (R Z7575 u58 58) u83 83) u122 122),Z3375,Z3375⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5116,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1634 32),(R Z6154 u71 71),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2483 112),(R (R Z7111 u41 41) u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3613,(R (R Z7769 u41 41) u99 99),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5277,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6384,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2775,(R (R Z7254 u58 58) u122 122),Z2775,Z2775⟩,Z3828⟩,⟨⟨(R Z1198 u71 71),Z5473,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6617 u58 58) u122 122),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z3051 u121 121),(R (R (R Z7420 u58 58) u83 83) u122 122),(R Z3051 u121 121),(R Z3051 u121 121)⟩,Z4805⟩⟩,⟨⟨⟨Z470,Z5007,Z470,Z470⟩,⟨(R Z1517 u89 89),Z5879,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2386 112),(R (R (R Z7006 u58 58) u99 99) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3430,(R Z7645 u41 41),Z3430,Z3430⟩⟩,⟨⟨Z705,Z5142,Z705,Z705⟩,⟨(R u96 Z1654 96),Z6214,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2603 113),(R (R (R Z7143 u59 59) u71 71) u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3651,(R (R Z7785 u59 59) u99 99),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5321,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1960,(R Z6428 u83 83),Z1960,Z1960⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7284 u58 58) u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3875⟩,⟨⟨(R u96 Z1235 96),Z5525,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2188 u122 122),(R (R Z6662 u58 58) u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3156 u121 121),(R Z7456 u99 99),(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z4913⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),Z4938,(R u68 (R u67 Z176 67) 68),(R u68 (R u67 Z176 67) 68)⟩,⟨(R (R Z1355 u89 89) u122 122),Z5589,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u112 Z2275 112),(R (R Z6892 u71 71) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3261,(R Z7495 u83 83),Z3261,Z3261⟩⟩,⟨⟨Z522,Z5063,Z522,Z522⟩,⟨(R u96 Z1559 96),Z6078,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2432 112),(R Z7030 u61 61),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3496,(R (R (R Z7670 u41 41) u58 58) u122 122),Z3496,Z3496⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5217,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨Z1770,Z6293,Z1770,Z1770⟩,⟨Z2679,(R (R Z7169 u61 61) u71 71),Z2679,Z2679⟩,⟨Z3715,(R (R (R Z7815 u58 58) u59 59) u122 122),Z3715,Z3715⟩⟩,⟨⟨Z1126,Z5382,Z1126,Z1126⟩,⟨(R Z2024 u99 99),(R (R Z6484 u58 58) u122 122),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2839,(R Z7354 u75 75),Z2839,Z2839⟩,Z4750⟩⟩,⟨⟨⟨Z287,Z4965,Z287,Z287⟩,⟨(R u32 Z1425 32),Z5625,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2333,(R Z6916 u61 61),Z2333,Z2333⟩,⟨Z3323,(R (R (R Z7536 u58 58) u99 99) u122 122),Z3323,Z3323⟩⟩,⟨⟨Z621,Z5089,Z621,Z621⟩,⟨(R u96 Z1603 96),(R (R Z6120 u71 71) u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2471 48),(R (R (R (R Z7065 u58 58) u71 71) u75 75) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3530,(R (R Z7745 u58 58) u122 122),Z3530,Z3530⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5258,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1871,(R (R Z6338 u58 58) u122 122),Z1871,Z1871⟩,⟨Z2754,(R (R (R Z7224 u58 58) u83 83) u122 122),Z2754,Z2754⟩,⟨Z3799,(R (R Z7834 u58 58) u122 122),Z3799,Z3799⟩⟩,⟨⟨Z1160,Z5434,Z1160,Z1160⟩,⟨(R u112 Z2061 112),(R Z6586 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3031,(R (R (R Z7381 u41 41) u59 59) u75 75),Z3031,Z3031⟩,Z4772⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4984,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u25 Z1477 25),Z5692,(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨(R u48 Z2352 48),Z6976,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3388,(R (R (R (R Z7602 u58 58) u83 83) u99 99) u122 122),Z3388,Z3388⟩⟩,⟨⟨Z671,Z5120,Z671,Z671⟩,⟨(R u32 Z1642 32),(R (R Z6165 u61 61) u71 71),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2506 113),(R (R Z7128 u71 71) u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3617,(R (R (R Z7773 u58 58) u99 99) u122 122),Z3617,Z3617⟩⟩,⟨⟨Z993,Z5288,Z993,Z993⟩,⟨Z1931,(R (R Z6392 u58 58) u122 122),Z1931,Z1931⟩,⟨Z2780,(R (R Z7258 u41 41) u99 99),Z2780,Z2780⟩,Z3832⟩,⟨⟨(R u32 Z1203 32),Z5481,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2159 u41 41) u58 58),(R Z6624 u59 59),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R Z3078 u58 58),Z7428,(R Z3078 u58 58),(R Z3078 u58 58)⟩,Z4822⟩⟩,⟨⟨⟨Z475,Z5020,Z475,Z475⟩,⟨(R u32 Z1521 32),(R Z5951 u61 61),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2390 112),Z7012,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3436,(R Z7650 u59 59),Z3436,Z3436⟩⟩,⟨⟨Z718,Z5146,Z718,Z718⟩,⟨(R u96 Z1658 96),(R (R Z6224 u58 58) u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2645,(R Z7148 u71 71),Z2645,Z2645⟩,⟨Z3660,(R (R Z7790 u61 61) u99 99),Z3660,Z3660⟩⟩,⟨⟨(R Z1090 u81 81),Z5333,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1969,(R (R Z6442 u59 59) u83 83),Z1969,Z1969⟩,⟨Z2819,(R (R (R Z7290 u58 58) u59 59) u122 122),Z2819,Z2819⟩,Z3879⟩,⟨⟨(R u96 Z1242 96),Z5543,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2218,Z6673,Z2218,Z2218⟩,⟨(R Z3182 u61 61),(R Z7469 u41 41),(R Z3182 u61 61),(R Z3182 u61 61)⟩,Z4920⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4943,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R Z1359 u122 122),Z5601,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u112 Z2285 112),(R Z6897 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7503 u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5067,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),(R (R Z6089 u58 58) u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z7035 u58 58) u61 61) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3503,(R Z7677 u61 61),Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5230,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6302,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2713 113),(R Z7178 u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3739,(R (R (R Z7820 u41 41) u58 58) u122 122),Z3739,Z3739⟩⟩,⟨⟨Z1131,Z5393,Z1131,Z1131⟩,⟨(R (R Z2028 u71 71) u99 99),(R Z6534 u99 99),(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨Z2865,(R (R (R (R Z7367 u58 58) u75 75) u99 99) u122 122),Z2865,Z2865⟩,Z4754⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4969,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1432 32),Z5632,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2338,(R (R Z6925 u41 41) u75 75),Z2338,Z2338⟩,⟨Z3327,(R (R (R Z7549 u41 41) u58 58) u122 122),Z3327,Z3327⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5097,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z6133 u71 71) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2475 112),(R (R Z7082 u71 71) u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3543,(R Z7750 u41 41),Z3543,Z3543⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5262,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6350 u83 83),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2763,(R Z7231 u41 41),Z2763,Z2763⟩,⟨Z3817,(R (R Z7843 u58 58) u122 122),Z3817,Z3817⟩⟩,⟨⟨Z1165,Z5455,Z1165,Z1165⟩,⟨(R u112 Z2070 112),(R (R Z6594 u59 59) u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3042,(R (R (R (R Z7395 u58 58) u59 59) u75 75) u122 122),Z3042,Z3042⟩,Z4776⟩⟩,⟨⟨⟨(R Z374 u4 4),Z4994,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1500,Z5743,Z1500,Z1500⟩,⟨(R u48 Z2362 48),Z6993,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3395,(R (R (R Z7620 u58 58) u83 83) u122 122),Z3395,Z3395⟩⟩,⟨⟨Z679,Z5129,Z679,Z679⟩,⟨(R u96 Z1646 96),Z6176,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2549 113),(R Z7133 u71 71),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3632,(R (R Z7777 u41 41) u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u68 Z1027 68),Z5303,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1948,(R Z6409 u83 83),Z1948,Z1948⟩,⟨Z2784,(R (R Z7263 u59 59) u99 99),Z2784,Z2784⟩,Z3860⟩,⟨⟨(R u32 Z1212 32),Z5493,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2167,(R Z6634 u41 41),Z2167,Z2167⟩,⟨(R Z3101 u122 122),(R Z7444 u99 99),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4868⟩⟩,⟨⟨⟨(R Z484 u9 9),Z5029,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1531 32),Z6041,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),(R Z7016 u41 41),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3446,(R Z7654 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z723,Z5178,Z723,Z723⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6246 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7154 u41 41) u71 71),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3666,(R (R (R (R Z7794 u58 58) u59 59) u99 99) u122 122),Z3666,Z3666⟩⟩,⟨⟨Z1095,Z5342,Z1095,Z1095⟩,⟨Z1974,Z6454,Z1974,Z1974⟩,⟨Z2823,(R (R (R Z7304 u58 58) u75 75) u122 122),Z2823,Z2823⟩,Z3884⟩,⟨⟨(R u57 (R u25 Z1258 25) 57),Z5550,(R u57 (R u25 Z1258 25) 57),(R u57 (R u25 Z1258 25) 57)⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z6686 u61 61),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨(R Z3207 u122 122),Z7475,(R Z3207 u122 122),(R Z3207 u122 122)⟩,Z4924⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24447 ok24447)
