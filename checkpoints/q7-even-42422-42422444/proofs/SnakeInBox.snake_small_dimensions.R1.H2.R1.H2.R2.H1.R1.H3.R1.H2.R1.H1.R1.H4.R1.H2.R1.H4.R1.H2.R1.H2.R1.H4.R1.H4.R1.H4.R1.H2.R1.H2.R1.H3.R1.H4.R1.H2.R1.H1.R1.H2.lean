import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s29012 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 1157540562082611208) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 9224263826554996965388) (lf 7583965257) (lf 7583965257)) (node (lf 7986896979) (lf 137452107808836) (lf 7986896979) (lf 7986896979))) (node (node (lf 82209907429036952849072140) (lf 7527055294175667142684) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 891802896977936420) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 9002956941965119864846) (lf 14430134471) (lf 14430134471)) (lf 69827243696219)) (node (node (lf 10478020867438799962124) (lf 8855364989270316662824) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564833) (lf 17248878696) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 9076843004048964386842) (lf 16980353237) (lf 16980353237)) (lf 3424537)) (node (node (lf 97318121824393) (lf 9298239979323086733370) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455598217) (lf 111059801817096) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 7748542329347709157414) (lf 15503777959) (lf 15503777959)) (lf 3195211))) (node (node (node (lf 1171597) (lf 5829873768000938803216) (lf 1171597) (lf 1171597)) (node (lf 1523892) (lf 1157532865769537548) (lf 1523892) (lf 1523892)) (node (lf 5839167571) (lf 9076897039547911536652) (lf 5839167571) (lf 5839167571)) (node (lf 136905641074869) (lf 9076843028238220197958) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295670937) (lf 7379454321087469649950) (lf 14295670937) (lf 14295670937)) (node (lf 16845889723) (lf 1157559255793827878) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 7453223280784909303834) (lf 14564384981) (lf 14564384981)) (lf 1144052309766652090)) (node (node (lf 1318945) (lf 8043708252224643252268) (lf 1318945) (lf 1318945)) (node (lf 178125984563269) (lf 8559919828922833928200) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967038159) (lf 7748398213060121411620) (lf 14967038159) (lf 14967038159)) (lf 3162407)) (node (node (lf 1400875) (lf 9372026963314640552008) (lf 1400875) (lf 1400875)) (node (lf 12175328519692063703115) (lf 9002650696090946486284) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136905372803273) (lf 107763548586026) (lf 136905372803273) (lf 136905372803273)) (lf 3359063))) (node (node (node (lf 1206988891270283277) (lf 8043564121643404345360) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12416622757) (lf 747686058359308302) (lf 12416622757) (lf 12416622757)) (node (lf 64327135158341) (lf 91268994875406) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672183) (lf 137452510462026) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1253401) (lf 8043699237328807100446) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 1157562554597195818) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 9224119719063502241818) (lf 50033349713947) (lf 50033349713947)) (lf 1056895)) (node (node (lf 125906229469349) (lf 9150539919346505515054) (lf 125906229469349) (lf 125906229469349)) (node (lf 179226167328839) (lf 7231817306008113594376) (lf 179226167328839) (lf 179226167328839)) (node (lf 1826977) (lf 9002920925262728740900) (lf 1826977) (lf 1826977)) (lf 3506477)) (node (node (lf 24741897609229) (lf 8855419056655101018196) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432139) (lf 6272631652368769122316) (lf 14027432139) (lf 14027432139)) (node (lf 16846250187) (lf 9076743933653255077930) (lf 16846250187) (lf 16846250187)) (lf 3342691))) (node (node (node (lf 43433863553039) (lf 8043492068447412797464) (lf 43433863553039) (lf 43433863553039)) (node (lf 2023607) (lf 747686059164614682) (lf 2023607) (lf 2023607)) (node (lf 9003002018649834406084) (lf 9224254820455253835790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445950812216) (lf 9224471042715391262824) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107160603) (lf 7379517376979811090472) (lf 6107160603) (lf 6107160603)) (node (lf 12819325103) (lf 1157560357452955718) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 7453376403172240179226) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 126455515512999) (lf 8043681238323460374586) (lf 126455515512999) (lf 126455515512999)) (node (lf 57730333745221) (lf 7305676339897124077576) (lf 57730333745221) (lf 57730333745221)) (node (lf 15705358564) (lf 93469628776486) (lf 15705358564) (lf 15705358564)) (lf 3178821)) (node (node (lf 25841409253391) (lf 9372063014101892137072) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232104534031) (lf 9002776796880513089548) (lf 52232104534031) (lf 52232104534031)) (node (lf 1135039063197843628) (lf 9076689904751377694788) (lf 1135039063197843628) (lf 1135039063197843628)) (lf 3342709)))) (node (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702673) (lf 17248092168) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 9224281840953506480140) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 7748542346939895201862) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 97316511015049) (lf 7600896313666168111132) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622809) (lf 17248321572) (lf 16711622809) (lf 16711622809)) (node (lf 16577650887) (lf 9003056021156922195982) (lf 16577650887) (lf 16577650887)) (lf 69827243499579)) (node (node (lf 10537361549) (lf 8855401018067335692328) (lf 10537361549) (lf 10537361549)) (node (lf 1548449) (lf 17248977012) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 137449289236506) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 128104447402121) (lf 9372080998813587701818) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035209) (lf 9076743914961557405704) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 9224317884044176670758) (lf 66528037642281) (lf 66528037642281)) (lf 3342667))) (node (node (node (lf 1269903) (lf 6198817656675055681552) (lf 1269903) (lf 1269903)) (node (lf 64325524299813) (lf 945832896219463692) (lf 64325524299813) (lf 64325524299813)) (node (lf 6107619411) (lf 6125012664882062114830) (lf 6107619411) (lf 6107619411)) (node (lf 1135043461982748852) (lf 137452242026566) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 116560313417880) (lf 8043555122140730982430) (lf 116560313417880) (lf 116560313417880)) (node (lf 16845856923) (lf 1157533967294447658) (lf 16845856923) (lf 16845856923)) (node (lf 14564368585) (lf 9002749782979330211866) (lf 14564368585) (lf 14564368585)) (lf 14020102025498824769596)) (node (node (lf 270353) (lf 9372080991117006307372) (lf 270353) (lf 270353)) (node (lf 125907840344261) (lf 5682236760618164142088) (lf 125907840344261) (lf 125907840344261)) (node (lf 14966972575) (lf 7305793448880598712356) (lf 14966972575) (lf 14966972575)) (lf 3309863)) (node (node (lf 1342130966965354539) (lf 9371873843126332932172) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 120410416455883) (lf 6125012663782550487052) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579048063176) (lf 7453376411968333201450) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3318163))) (node (node (node (lf 11611021453) (lf 7896107262643771342864) (lf 11611021453) (lf 11611021453)) (node (lf 65424767508519) (lf 909815644944941070) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771155) (lf 7453250295785603809294) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310192311) (lf 127557442535506) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330573028833030774792) (lf 8043744273325080887326) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12684992669) (lf 1157536168062566468) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 8560054946807259938842) (lf 138003542139091) (lf 138003542139091)) (lf 2105597)) (node (node (lf 125355869667493) (lf 9371864822732938641460) (lf 125355869667493) (lf 125355869667493)) (node (lf 1035945575865450695) (lf 84671522357256) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1810593) (lf 9224317882944665042980) (lf 1810593) (lf 1810593)) (lf 3506485)) (node (node (lf 103915460059301) (lf 9298276022413756923988) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832738507) (lf 7305658327697637818380) (lf 14832738507) (lf 14832738507)) (node (lf 15772262573) (lf 9076843012845057409066) (lf 15772262573) (lf 15772262573)) (lf 3309929))) (node (node (node (lf 1216014783430770703) (lf 8043618169236979400728) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825655833) (lf 945840589646340122) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 108861181181966) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 137455463252086) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008792731) (lf 8855274917277769089064) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292319) (lf 1157552661139882058) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 9002902905366661087258) (lf 1810525) (lf 1810525)) (lf 3326217)) (node (node (lf 26940786663461) (lf 9371846811632964010042) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 93467615510536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 7305793449980110340134) (lf 15638241445) (lf 15638241445)) (lf 3342661)) (node (node (lf 96218744414351) (lf 141296773898254) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439695047) (lf 7748515293456293724172) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657395039200477232) (lf 9002920942854914785348) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3309943)))) (node (node (node (node (lf 110511187435657) (lf 3506559) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686381) (lf 1157503178955145228) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 9076743917160580661260) (lf 16174948557) (lf 16174948557)) (node (lf 13724936103172250681428) (lf 9076707920249398837318) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7674566190327676371080) (lf 9371864809538799108124) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67623924883483) (lf 882796797234806822) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901719) (lf 137448483930126) (lf 8120901719) (lf 8120901719)) (lf 139105067032763)) (node (node (lf 34636696870927) (lf 9298239969427482083368) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105529) (lf 1157562559563251828) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 7231871364596804927524) (lf 8523604055) (lf 8523604055)) (lf 3408159)) (node (node (lf 128104984289417) (lf 9371873840927309676616) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 135249057988616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621357445551554600) (lf 137450094542886) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3227987))) (node (node (node (lf 1663131) (lf 8043492064049366286352) (lf 1663131) (lf 1663131)) (node (lf 1515701) (lf 1098955282677243916) (lf 1515701) (lf 1515701)) (node (lf 120410953392339) (lf 8559982882616152113166) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511223) (lf 8560235117180634153034) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429708441) (lf 8043600158137004769310) (lf 14429708441) (lf 14429708441)) (node (lf 4094074925) (lf 945849391041364010) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 7231871359099246788634) (lf 14564270233) (lf 14564270233)) (lf 16980549853)) (node (node (lf 1319057) (lf 9371783754641110941742) (lf 1319057) (lf 1319057)) (node (lf 116561924391109) (lf 7748272096877392019464) (lf 116561924391109) (lf 116561924391109)) (node (lf 761937) (lf 7748524313849688014884) (lf 761937) (lf 761937)) (lf 3506473)) (node (node (lf 12550774955) (lf 9372062994310682837068) (lf 12550774955) (lf 12550774955)) (node (lf 1053962173398221003) (lf 7453178237092054122508) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9150666052578913616040) (lf 7748542331546732412970) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490145))) (node (node (node (lf 13758734477) (lf 8043708236831480463376) (lf 13758734477) (lf 13758734477)) (node (lf 1515703) (lf 1157552657113350158) (lf 1515703) (lf 1515703)) (node (lf 14832804051) (lf 9002776797980024717326) (lf 14832804051) (lf 14832804051)) (node (lf 1117028512710705334) (lf 134154512400466) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1269787) (lf 9371927861033094037534) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 1157559257807093828) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 9224137733462011756570) (lf 138003676356819) (lf 138003676356819)) (lf 3219847)) (node (node (lf 30239724216359) (lf 9371846809433940754486) (lf 30239724216359) (lf 30239724216359)) (node (lf 126458200178887) (lf 6272631650169745866760) (lf 126458200178887) (lf 126458200178887)) (node (lf 2105553) (lf 137449960325156) (lf 2105553) (lf 2105553)) (lf 3350935)) (node (node (lf 11879686309) (lf 9372026971011221946454) (lf 11879686309) (lf 11879686309)) (node (lf 14832738501) (lf 9002758782482003574796) (lf 14832738501) (lf 14832738501)) (node (lf 16174915757) (lf 137450362978346) (lf 16174915757) (lf 16174915757)) (lf 3441009))) (node (node (node (lf 11745353871) (lf 6346391615862070296604) (lf 11745353871) (lf 11745353871)) (node (lf 3825541145) (lf 17248239642) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415315) (lf 7748542316153569624078) (lf 135804250415315) (lf 135804250415315)) (lf 69827377979507)) (node (node (lf 12550660251) (lf 7896107275837910876200) (lf 12550660251) (lf 12550660251)) (node (lf 516157) (lf 1157560357721391178) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 9002920919765170602010) (lf 8389369933) (lf 8389369933)) (lf 3244303)) (node (node (lf 57727112241161) (lf 8043708259921224646714) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 7453367386077380771848) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 9076680881059448520742) (lf 16443547845) (lf 16443547845)) (lf 3260743)) (node (node (lf 855780697969082510) (lf 1157502079175065608) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 999913480378728590) (lf 9076680866765797359628) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16175145137) (lf 9002956971651933814852) (lf 16175145137) (lf 16175145137)) (lf 3449251)))) (node (node (node (node (lf 109961364504713) (lf 6420151563962208682000) (lf 109961364504713) (lf 109961364504713)) (node (lf 8855234388183685070992) (lf 747686058225090572) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948497) (lf 9076842996352382992396) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 9002956972751445442630) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 679963) (lf 9298140883638609985564) (lf 679963) (lf 679963)) (node (lf 16845873339) (lf 945847192018108454) (lf 16845873339) (lf 16845873339)) (node (lf 5973385241) (lf 6125057707475405668378) (lf 5973385241) (lf 5973385241)) (lf 1144052860663447770)) (node (node (lf 14966579355) (lf 9372080988917983051816) (lf 14966579355) (lf 14966579355)) (node (lf 9445588753034933305504) (lf 6272523563778688778248) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 9224119724561060380708) (lf 14967070935) (lf 14967070935)) (lf 3227941)) (node (node (lf 8560081976655523119240) (lf 9298122893429356281928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 7305550241306580729868) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 7305793452179133595690) (lf 128108608430249) (lf 128108608430249)) (lf 3391829))) (node (node (node (lf 24740957921293) (lf 7600833256674315042832) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443220149) (lf 1157562552583929868) (lf 16443220149) (lf 16443220149)) (node (lf 14631485651) (lf 9224065669270903930894) (lf 14631485651) (lf 14631485651)) (node (lf 13798732086666477846614) (lf 9224317903835385970762) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14362591384) (lf 7600959365160463040542) (lf 14362591384) (lf 14362591384)) (node (lf 8389107741) (lf 17248370730) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195859) (lf 8560036932408750424090) (lf 67626341195859) (lf 67626341195859)) (lf 14093889002893577273406)) (node (node (lf 160531650773029) (lf 8855364992568851546158) (lf 160531650773029) (lf 160531650773029)) (node (lf 1630279) (lf 9076437670186895654920) (lf 1630279) (lf 1630279)) (node (lf 1827037) (lf 9076689887159191650340) (lf 1827037) (lf 1827037)) (lf 3244331)) (node (node (lf 1053944579064430763) (lf 9150666037728258162766) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 42336231399437) (lf 9002704739286475030540) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 9224281857446180896810) (lf 7181262891) (lf 7181262891)) (lf 3195235))) (node (node (node (lf 918828892453732493) (lf 8043483061248158040088) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564855) (lf 1107974028549603342) (lf 1564855) (lf 1564855)) (node (lf 14564368581) (lf 8560172033800502018062) (lf 14564368581) (lf 14564368581)) (node (lf 66528440393817) (lf 9224471030620763357266) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3959660571) (lf 7379481348182792060968) (lf 3959660571) (lf 3959660571)) (node (lf 4228309023) (lf 1044943976006484038) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 107762474844186) (lf 120410684874907) (lf 120410684874907)) (lf 3416479)) (node (node (lf 100617059377319) (lf 9371927874227233570870) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 7305658325498614562824) (lf 57729259987013) (lf 57729259987013)) (node (lf 23757471850) (lf 7305676356389798494246) (lf 23757471850) (lf 23757471850)) (lf 3473729)) (node (node (lf 12684992653) (lf 9298276025712291807322) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 7453250294686092181516) (lf 1695823) (lf 1695823)) (node (lf 16980222125) (lf 7453376426261984362564) (lf 16980222125) (lf 16980222125)) (lf 3539313))) (node (node (node (lf 26939175854093) (lf 9371657643955939688476) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639145) (lf 1157560354500165658) (lf 12416639145) (lf 12416639145)) (node (lf 16577667287) (lf 9076707889463073259534) (lf 16577667287) (lf 16577667287)) (lf 68727732068443)) (node (node (lf 981886983952629915) (lf 9298059825442386935848) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 1157559258746617938) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 9076743924857162055706) (lf 14832853197) (lf 14832853197)) (lf 3490065)) (node (node (lf 97318121824421) (lf 9150566947541339553850) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614601) (lf 8560181037701221892104) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 8560181054193896308774) (lf 15638257863) (lf 15638257863)) (lf 3457353)) (node (node (lf 3288719405) (lf 765686712101060616) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 8560181039900245147660) (lf 7583965263) (lf 7583965263)) (node (lf 7986913395) (lf 9003056050843736145988) (lf 7986913395) (lf 7986913395)) (lf 3219847))))) (node (node (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703057) (lf 1044923633363648520) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 7748542315054057996300) (lf 5436416017) (lf 5436416017)) (node (lf 8255332435) (lf 9076897070334237114436) (lf 8255332435) (lf 8255332435))) (node (node (lf 82209907429036952849072136) (lf 7600842270470639566876) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 1157536165915082788) (lf 16711622837) (lf 16711622837)) (node (lf 16577650899) (lf 9076743918260092289038) (lf 16577650899) (lf 16577650899)) (lf 69827243696187)) (node (node (lf 10478164998020239958042) (lf 9150512894450206359592) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105535) (lf 1157559260223012968) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 9224416956638909235226) (lf 14832803997) (lf 14832803997)) (lf 3473689)) (node (node (lf 128104984289447) (lf 9372026955618059157562) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906181) (lf 8560235080896750436360) (lf 128107668906181) (lf 128107668906181)) (node (lf 1108013067185733798) (lf 111061815083046) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3244363))) (node (node (node (lf 1269901) (lf 6198808649475800924176) (lf 1269901) (lf 1269901)) (node (lf 1523894) (lf 891801246301208588) (lf 1523894) (lf 1523894)) (node (lf 63228026200147) (lf 9224470992137856385036) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664461493) (lf 9224416980828165046342) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295670941) (lf 8043537107742221467678) (lf 14295670941) (lf 14295670941)) (node (lf 138001528610987) (lf 1107976778603741222) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384969) (lf 7748371185964799000602) (lf 14564384969) (lf 14564384969)) (lf 2072701)) (node (node (lf 270367) (lf 9298086849239174463532) (lf 270367) (lf 270367)) (node (lf 178126521434181) (lf 76974940848136) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587351) (lf 8560054952304818077732) (lf 17114587351) (lf 17114587351)) (lf 3211559)) (node (node (lf 58827026571307) (lf 9298276015816687157320) (lf 58827026571307) (lf 58827026571307)) (node (lf 1486246156383649867) (lf 9076437672385918910476) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136905372803241) (lf 9002893906963499352106) (lf 136905372803241) (lf 136905372803241)) (lf 3424599))) (node (node (node (lf 1207006484530069517) (lf 9371765723749927010320) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12685058213) (lf 882794047180668942) (lf 12685058213) (lf 12685058213)) (node (lf 12544200349672429731908) (lf 9002758783581515202574) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775440055) (lf 9076897073632771997770) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1261038684137005064) (lf 9371864810638310735902) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12685058221) (lf 1157533969039278148) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 7231889373497756303386) (lf 67626072694811) (lf 67626072694811)) (lf 1056893)) (node (node (lf 125906229502117) (lf 9371927869829187059758) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 7305604282303086018568) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 9076707901557701165092) (lf 1810649) (lf 1810649)) (lf 3391797)) (node (node (lf 11068316686594672508940) (lf 9150566961834990714964) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 121509793849541) (lf 90169349013516) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250155) (lf 9224317886243199926314) (lf 16846250155) (lf 16846250155)) (lf 3178857))) (node (node (node (lf 43433863667727) (lf 7379454317788934766616) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292327) (lf 891797393312587802) (lf 12819292327) (lf 12819292327)) (node (lf 1761367) (lf 7453376396575170412558) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 9224480049914646020200) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50031738740763) (lf 9371765736944066543656) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 1157562556476244038) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 7748524308352129875994) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178761)) (node (node (lf 126456052383911) (lf 8855337977568157040698) (lf 126456052383911) (lf 126456052383911)) (node (lf 48933166948361) (lf 7453250292487068925960) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908965) (lf 9002776811174164250662) (lf 1908965) (lf 1908965)) (lf 3195205)) (node (node (lf 97318524510375) (lf 9372081028500401651824) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104501263) (lf 9224137725765430362124) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135035764260307116) (lf 9224263857341322543172) (lf 1135035764260307116) (lf 1135035764260307116)) (lf 3211639)))) (node (node (node (node (lf 1188972293469110281) (lf 3539325) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686383) (lf 1157559253780561928) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 8560235083095773691916) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 8560199086184591867974) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 97316510998665) (lf 8043618171436002656284) (lf 97316510998665) (lf 97316510998665)) (node (lf 1531963) (lf 1157559255659610148) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 9224416950041839468558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 67627146502203)) (node (node (lf 12684861581) (lf 9150548923247225389096) (lf 12684861581) (lf 12684861581)) (node (lf 2105533) (lf 17248993398) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 9076897047244492931098) (lf 6376087639) (lf 6376087639)) (lf 3440925)) (node (node (lf 97318121808009) (lf 9371864833728054919240) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668906121) (lf 9224317867551502254088) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 127554489745446) (lf 62129453998121) (lf 62129453998121)) (lf 3457357))) (node (node (node (lf 1400975) (lf 6346391609265000529936) (lf 1400975) (lf 1400975)) (node (lf 1387172460931514421) (lf 1157540562351046668) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 7718232147) (lf 6272586617472006963214) (lf 7718232147) (lf 7718232147)) (node (lf 1117027413064843444) (lf 9076897071433748742214) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 14228553880) (lf 7379481342685233922078) (lf 14228553880) (lf 14228553880)) (node (lf 9224227824150619963546) (lf 909820594022334506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885013) (lf 9076536759274302636058) (lf 16711885013) (lf 16711885013)) (lf 16980599029)) (node (node (lf 1319071) (lf 9371765740242601426990) (lf 1319071) (lf 1319071)) (node (lf 125908377215173) (lf 6272532570977943535624) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587295) (lf 7453367401470543560740) (lf 17114587295) (lf 17114587295)) (lf 3326247)) (node (node (lf 1342130966965370923) (lf 9371900864724097204300) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 13893214411) (lf 6272586616372495335436) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063144) (lf 7748524317148222898218) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408225))) (node (node (node (lf 13758505101) (lf 8043681215233716191248) (lf 13758505101) (lf 13758505101)) (node (lf 1396149973103861798) (lf 945844441963970574) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 14564368595) (lf 7748398200965493506062) (lf 14564368595) (lf 14564368595)) (node (lf 1144050661371723990) (lf 9003056058540317540434) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1253513) (lf 8855419026968287068190) (lf 1253513) (lf 1253513)) (node (lf 16980091053) (lf 1157552660737228868) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 93468823470106) (lf 121510733439131) (lf 121510733439131)) (lf 2105593)) (node (node (lf 125356406538405) (lf 9372026952319524274228) (lf 125356406538405) (lf 125356406538405)) (node (lf 117661570236615) (lf 9002704737087451774984) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777873) (lf 127554355527716) (lf 1777873) (lf 1777873)) (lf 3359031)) (node (node (lf 11611234469) (lf 9372062998708729348180) (lf 11611234469) (lf 11611234469)) (node (lf 13758980237) (lf 7748380185467472363532) (lf 13758980237) (lf 13758980237)) (node (lf 16980517093) (lf 9224416965435002257450) (lf 16980517093) (lf 16980517093)) (lf 3342697))) (node (node (node (lf 10671497359) (lf 9371864807339775852568) (lf 10671497359) (lf 10671497359)) (node (lf 8120639543) (lf 945840592800858138) (lf 8120639543) (lf 8120639543)) (node (lf 12617996333166656897094) (lf 9002902898769591320590) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9445854497302006923448) (lf 9224480056511715786868) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12550643867) (lf 9150422822457658785832) (lf 12550643867) (lf 12550643867)) (node (lf 17114325175) (lf 17248632906) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 9076689881661633511450) (lf 6241869853) (lf 6241869853)) (lf 3178765)) (node (node (lf 31338833174565) (lf 8043699252721969889338) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 9002776794681489833992) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2007269) (lf 7453367402570055188518) (lf 2007269) (lf 2007269)) (lf 3162439)) (node (node (lf 7010555477762724118670) (lf 141302814277665) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 999913480378728646) (lf 8560172032700990390284) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 13577380161131920359472) (lf 9076707919149887209540) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3342711)))) (node (node (node (node (lf 110512261177481) (lf 3539327) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653521) (lf 725164211797442572) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 9224317869750525509644) (lf 14027432081) (lf 14027432081)) (node (lf 13724936103172250681396) (lf 9224281872839343685702) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7674638256168252850316) (lf 8043708243428550230044) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751533025091610) (lf 891803996489564198) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401625) (lf 9076897040647423164430) (lf 5973401625) (lf 5973401625)) (lf 140204578791643)) (node (node (lf 10551960982613844549658) (lf 9372026945722454507560) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1450145) (lf 5239505895649074839560) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 7305658340891777351716) (lf 6376054815) (lf 6376054815)) (lf 3490079)) (node (node (lf 128105521160329) (lf 8043744296414825070664) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262138234951729288) (lf 137448081276936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361843598065704) (lf 9076897053841562697766) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3277139))) (node (node (node (lf 1663147) (lf 7379454313390888255504) (lf 1663147) (lf 1663147)) (node (lf 16443187381) (lf 1157559254048997388) (lf 16443187381) (lf 16443187381)) (node (lf 119861130461395) (lf 84671925010446) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528440148023) (lf 115462277578826) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14429905049) (lf 7600896314765679738910) (lf 14429905049) (lf 14429905049)) (node (lf 4094074909) (lf 1157540564364312618) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 7305658335394219212826) (lf 16711884953) (lf 16711884953)) (lf 9445872513900345000124)) (node (node (lf 1351717) (lf 7600959373956556062766) (lf 1351717) (lf 1351717)) (node (lf 125358017413317) (lf 8559928836122088685576) (lf 125358017413317) (lf 125358017413317)) (node (lf 729169) (lf 8560181053094384680996) (lf 729169) (lf 729169)) (lf 3522857)) (node (node (lf 12550791339) (lf 9372081008709192351820) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 7748326142271943819276) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 8560199070791429079082) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 9372026932528314974224) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577405111) (lf 10805690382) (lf 16577405111) (lf 16577405111)) (node (lf 134704470319301) (lf 9076563774274997141518) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050110474928310) (lf 135254024044626) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 2080612379) (lf 9372026940224896368670) (lf 2080612379) (lf 2080612379)) (node (lf 4228341791) (lf 1157560357318737988) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 7305793443383040573466) (lf 122610245066907) (lf 122610245066907)) (lf 3252619)) (node (node (lf 161631296618535) (lf 9371864823832450269238) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646665) (lf 7305649318299359805448) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 9076897052742051069988) (lf 1712289) (lf 1712289)) (lf 3375425)) (node (node (lf 11879686285) (lf 9372081014206750490710) (lf 11879686285) (lf 11879686285)) (node (lf 13758931085) (lf 9076545758776975998988) (lf 13758931085) (lf 13758931085)) (node (lf 16980418765) (lf 9076897056040585953322) (lf 16980418765) (lf 16980418765)) (lf 3457393))) (node (node (node (lf 13892837519) (lf 6862900449926877265948) (lf 13892837519) (lf 13892837519)) (node (lf 8120639529) (lf 1157559254988521498) (lf 8120639529) (lf 8120639529)) (node (lf 14564384979) (lf 8560199055398266290190) (lf 14564384979) (lf 14564384979)) (lf 69827377979499)) (node (node (lf 14698143899) (lf 8043681228427855724584) (lf 14698143899) (lf 14698143899)) (node (lf 516153) (lf 1157562556744679498) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 8560235090792355086362) (lf 6241755165) (lf 6241755165)) (lf 3293455)) (node (node (lf 57727112224777) (lf 9298086856935755857978) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 107761266884616) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 9224254833649393369126) (lf 16443547813) (lf 16443547813)) (lf 3293511)) (node (node (lf 855780697969049742) (lf 725157614459142152) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378695822) (lf 9224254819355742208012) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16174948529) (lf 9076743947946906239044) (lf 16174948529) (lf 16174948529)) (lf 3473785)))) (node (node (node (node (lf 109962438246537) (lf 6862873421732043227152) (lf 109962438246537) (lf 109962438246537)) (node (lf 12550856885) (lf 765700456734605324) (lf 12550856885) (lf 12550856885)) (node (lf 8855378520966094717072) (lf 134149814779916) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104933028021) (lf 9076743949046417866822) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 18388500506) (lf 9371927859933582409756) (lf 18388500506) (lf 18388500506)) (node (lf 138001394393259) (lf 1157552658723962918) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901705) (lf 6272631660065350516762) (lf 8120901705) (lf 8120901705)) (lf 1144052860663447738)) (node (node (lf 12819095695) (lf 7527055302971760164908) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 7231754255613330292744) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 7231889378995314442276) (lf 14967070927) (lf 14967070927)) (lf 3260709)) (node (node (lf 8560118005452542083208) (lf 9371909869724328706120) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 50033081294923) (lf 7748272099076415275020) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 7453367404769078444074) (lf 136904835899593) (lf 136904835899593)) (lf 3473749))) (node (node (node (lf 42333143965709) (lf 7379481334988652527632) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482917) (lf 725164211931660302) (lf 1482917) (lf 1482917)) (node (lf 1744981) (lf 7748371179367729233934) (lf 1744981) (lf 1744981)) (node (lf 13798732086666477846582) (lf 127556905664586) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 117659959279768) (lf 7896107270340352737310) (lf 117659959279768) (lf 117659959279768)) (node (lf 12685107381) (lf 1157559256062263338) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 91269800181786) (lf 52232909840411) (lf 52232909840411)) (lf 1153061709118423230)) (node (node (lf 160532187643941) (lf 9150512897748741242926) (lf 160532187643941) (lf 160532187643941)) (node (lf 47834058006599) (lf 9224011622776840503304) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827033) (lf 7748542328248197529636) (lf 1827033) (lf 1827033)) (lf 3309867)) (node (node (lf 1417261) (lf 9372026966613175435342) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458444) (lf 9076491715581447454732) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2056427) (lf 8560235099588448108586) (lf 2056427) (lf 2056427)) (lf 3228003))) (node (node (node (lf 1171471) (lf 6198817661073102192664) (lf 1171471) (lf 1171471)) (node (lf 16577454263) (lf 1157560353694859278) (lf 16577454263) (lf 16577454263)) (node (lf 16443449557) (lf 107761669537806) (lf 16443449557) (lf 16443449557)) (node (lf 66528440393785) (lf 9224480037820018114642) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6107144219) (lf 7600842277067709333544) (lf 6107144219) (lf 6107144219)) (node (lf 8523341879) (lf 1157552660871446598) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 9002893898167406329882) (lf 138003407855771) (lf 138003407855771)) (lf 3449251)) (node (node (lf 127005875314855) (lf 9372026953419035902006) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 91268592222216) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 7453250308979743342630) (lf 1892581) (lf 1892581)) (lf 3506497)) (node (node (lf 6936768500368374268044) (lf 9372063002007264231514) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523139655) (lf 7748398199865981878284) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135039063198040268) (lf 7748524331441874059332) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3178869))) (node (node (node (lf 44531361898509) (lf 7379454319987958022172) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639129) (lf 1157562553523453978) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 9224281842053018107918) (lf 122609976631495) (lf 122609976631495)) (lf 68727732002907)) (node (node (lf 1286173) (lf 9371846801737359360040) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 1157560358258262098) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 9224317877447106904090) (lf 16980353243) (lf 16980353243)) (lf 3358995)) (node (node (lf 101716168335525) (lf 9298140900131284402234) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906183) (lf 108860778528776) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 108862791794726) (lf 15638257831) (lf 15638257831)) (lf 3490121)) (node (node (lf 7583703087) (lf 1157532865501102088) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 108861046964236) (lf 5436448841) (lf 5436448841)) (node (lf 8255348851) (lf 9076843027138708570180) (lf 8255348851) (lf 8255348851)) (lf 3244411))))) (node (node (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702701) (lf 1157552656710696968) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 8560199054298754662412) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 9224471022924181962820) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849055752) (lf 9371729701549977747484) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 945846092506480676) (lf 12416524441) (lf 12416524441)) (node (lf 14967038151) (lf 9224317870850037137422) (lf 14967038151) (lf 14967038151)) (lf 69827243630683)) (node (node (lf 85837127663781805736280076) (lf 9150539916047970631720) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 1157560359734657128) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 134150754304026) (lf 16980353229) (lf 16980353229)) (lf 3490073)) (node (node (lf 101716168335497) (lf 9298276008120105762874) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 115457848393736) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 9224281855247157641254) (lf 1908841) (lf 1908841)) (lf 3260747))) (node (node (node (lf 1400973) (lf 6420169578360718196752) (lf 1400973) (lf 1400973)) (node (lf 1482805) (lf 1157536164304470028) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 9224479999337111142412) (lf 6107603027) (lf 6107603027)) (node (lf 139104664330421) (lf 134153707094086) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12080873624) (lf 9150341752166807830558) (lf 12080873624) (lf 12080873624)) (node (lf 12550758555) (lf 882798996258062378) (lf 12550758555) (lf 12550758555)) (node (lf 16711885015) (lf 8560027925209495666714) (lf 16711885015) (lf 16711885015)) (lf 114852675792889672658288700)) (node (node (lf 270365) (lf 9371873825534146887724) (lf 270365) (lf 270365)) (node (lf 178126521466949) (lf 9002641686692668473352) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038111) (lf 93469494558756) (lf 14967038111) (lf 14967038111)) (lf 3227943)) (node (node (lf 1342104577880981547) (lf 9372062992111659581512) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486246157188956235) (lf 9224011624975863758860) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132506789159081) (lf 9076680883258471776298) (lf 132506789159081) (lf 132506789159081)) (lf 3490135))) (node (node (node (lf 1207006484530167821) (lf 8043618164838932889616) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16443154597) (lf 1157532865903755278) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230546) (lf 7231889366900686536718) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775308983) (lf 9224471026222716846154) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1261056277933719577) (lf 8043708244528061857822) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685058205) (lf 909834887673495620) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 7305676349792728727578) (lf 67626072629275) (lf 67626072629275)) (lf 1056881)) (node (node (lf 98967590600869) (lf 9372080992216517935150) (lf 98967590600869) (lf 98967590600869)) (node (lf 127007486189767) (lf 7748326140072920563720) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810641) (lf 9224281854147646013476) (lf 1810641) (lf 1810641)) (lf 3424565)) (node (node (lf 97318390292645) (lf 9298239993616737894484) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980293) (lf 6272640659568023879692) (lf 13758980293) (lf 13758980293)) (node (lf 15772246187) (lf 127554758180906) (lf 15772246187) (lf 15772246187)) (lf 3211625))) (node (node (node (lf 1215997190170869775) (lf 7600842268271616311320) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16577388711) (lf 891797397272313882) (lf 16577388711) (lf 16577388711)) (node (lf 65426915254355) (lf 7748524301755060109326) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554793) (lf 135256305746036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107389979) (lf 7379535391378320605224) (lf 6107389979) (lf 6107389979)) (node (lf 17114325179) (lf 945866983227408458) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 8560181047596826542106) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211529)) (node (node (lf 126456052433063) (lf 9150485882748046737466) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259970569) (lf 7748398197666958622728) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 9076563787469136674854) (lf 16443580645) (lf 16443580645)) (lf 3227973)) (node (node (lf 97318524477583) (lf 9372081032898448162936) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 7305793435686459179020) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135039062795190444) (lf 8560199085085080240196) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 3252619)))) (node (node (node (node (lf 1188989886728896521) (lf 3359103) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686313) (lf 1157560353292206088) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 115458116829196) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 111063962566726) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114910844559501) (lf 9371783744745506291740) (lf 114910844559501) (lf 114910844559501)) (node (lf 34638576050203) (lf 1157560355171254308) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401685) (lf 134149948997646) (lf 5973401685) (lf 5973401685)) (lf 114248065300118170422165562)) (node (node (lf 8117414157133615939724) (lf 9150566937645734903848) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 17249026170) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 9224470999834437779482) (lf 6376087583) (lf 6376087583)) (lf 3473693)) (node (node (lf 101716168319113) (lf 8855365006862502707272) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769540) (lf 127552476479496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 134151559610406) (lf 66527500509225) (lf 66527500509225)) (lf 3490125))) (node (node (node (lf 1663119) (lf 7379409277394614468624) (lf 1663119) (lf 1663119)) (node (lf 11363716799950966136868) (lf 1157552656979132428) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7718264915) (lf 7231817309306648477710) (lf 7718264915) (lf 7718264915)) (node (lf 1135041811574325428) (lf 9224471024023693590598) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14228553884) (lf 8043564129339985739806) (lf 14228553884) (lf 14228553884)) (node (lf 4094124077) (lf 909820591874850858) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 9224110711864247484442) (lf 14564368537) (lf 14564368537)) (lf 16980599005)) (node (node (lf 1319069) (lf 8043618181331607306286) (lf 1319069) (lf 1319069)) (node (lf 125908377247941) (lf 7231763262812585050120) (lf 125908377247941) (lf 125908377247941)) (node (lf 778329) (lf 107763145932836) (lf 778329) (lf 778329)) (lf 3424553)) (node (node (lf 102816082665643) (lf 9371927886321861476428) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698520779) (lf 7231817308207136849932) (lf 14698520779) (lf 14698520779)) (node (lf 8855486620552901755048) (lf 108863060230186) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440993))) (node (node (node (lf 11611119757) (lf 7600977371862391160848) (lf 11611119757) (lf 11611119757)) (node (lf 1396180759832100919) (lf 1157540562485264398) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 121510330785989) (lf 8560054940210190172174) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371723958) (lf 9076843034835289964626) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12416393353) (lf 9150566932148176764958) (lf 12416393353) (lf 12416393353)) (node (lf 16980091037) (lf 13154656324) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139083) (lf 9002776804577094483994) (lf 138003542139083) (lf 138003542139083)) (lf 2105585)) (node (node (lf 125356406571173) (lf 9372080995515052818484) (lf 125356406571173) (lf 125356406571173)) (node (lf 126457663258823) (lf 9076491713382424199176) (lf 126457663258823) (lf 126457663258823)) (node (lf 2105561) (lf 134151425392676) (lf 2105561) (lf 2105561)) (lf 3522871)) (node (node (lf 12684992683) (lf 9372081013107238862932) (lf 12684992683) (lf 12684992683)) (node (lf 14027432133) (lf 8560036924712169029644) (lf 14027432133) (lf 14027432133)) (node (lf 16980517069) (lf 134151828045866) (lf 16980517069) (lf 16980517069)) (lf 3285391))) (node (node (node (lf 13892722831) (lf 9372026936926361485336) (lf 13892722831) (lf 13892722831)) (node (lf 3825639449) (lf 1157552657918656538) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856315822162) (lf 9076689875064563744782) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 9445854496202495295672)) (node (node (lf 14698127515) (lf 9297996775047603634216) (lf 14698127515) (lf 14698127515)) (node (lf 12819226783) (lf 1157559258209747018) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 9224263834251578359834) (lf 6241820749) (lf 6241820749)) (lf 3293453)) (node (node (lf 22542605918217) (lf 9298077849736501100602) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 9076563770976462258184) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876165) (lf 7748515307749944885286) (lf 1876165) (lf 1876165)) (lf 3211591)) (node (node (lf 855780697969082534) (lf 141303619682337) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8191291231262545068174) (lf 107761535320076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161131920359472) (lf 9224281871739832057924) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3408249)))) (node (node (node (node (lf 110512261243017) (lf 5756068777307456864272) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686377) (lf 738678858970333196) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 127552744914956) (lf 16174948553) (lf 16174948553)) (node (lf 13724918087124272185396) (lf 8560235114981610897478) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 7674638256168252850312) (lf 8855419025868775440412) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107371) (lf 909818394999078950) (lf 12685107371) (lf 12685107371)) (node (lf 5973385289) (lf 9224470993237368012814) (lf 5973385289) (lf 5973385289)) (lf 140204578791611)) (node (node (lf 10551960982613844549646) (lf 9298275998224501112872) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105521) (lf 5682227753418909384712) (lf 2105521) (lf 2105521)) (node (lf 8523604047) (lf 7748380198661611896868) (lf 8523604047) (lf 8523604047)) (lf 3178789)) (node (node (lf 6789194545579406164104) (lf 8855401035659521736776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 9224470989938833129480) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 9224471006431507546150) (lf 132506789404873) (lf 132506789404873)) (lf 3293523))) (node (node (node (lf 909820593553129612) (lf 9150341744470226436112) (lf 909820593553129612) (lf 909820593553129612)) (node (lf 12685058213) (lf 1107974028415385612) (lf 12685058213) (lf 12685058213)) (node (lf 14363033811) (lf 9002704740385986658318) (lf 14363033811) (lf 14363033811)) (node (lf 65428660084791) (lf 9002956974950468698186) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14429905055) (lf 8043618172535514284062) (lf 14429905055) (lf 14429905055)) (node (lf 8389107765) (lf 1157552658992398378) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 7453232287984164061210) (lf 1794139) (lf 1794139)) (lf 2089087)) (node (node (lf 29140078370853) (lf 9371864819434403758126) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554284229) (lf 78074452492296) (lf 125358554284229) (lf 125358554284229)) (node (lf 663585) (lf 108862657576996) (lf 663585) (lf 663585)) (lf 3162411)) (node (node (lf 15772016811) (lf 9298140911126400680014) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 8559982881516640485388) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255266891) (lf 111062083518506) (lf 8255266891) (lf 8255266891)) (lf 3539297))) (node (node (node (lf 112710479126669) (lf 9372080975723843518480) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639143) (lf 17248141326) (lf 12416639143) (lf 12416639143)) (node (lf 14295916741) (lf 9224137726864941989902) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 137453047332946) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 9372080983420424912926) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 1157562556342026308) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 7748515301152875118618) (lf 138003676356763) (lf 138003676356763)) (lf 3318163)) (node (node (lf 161631833489447) (lf 9371900852629469298742) (lf 161631833489447) (lf 161631833489447)) (node (lf 44535120453701) (lf 90169080578056) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445732885817342951584) (lf 9224471005331995918372) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408193)) (node (node (lf 12684992677) (lf 9298239996915272777818) (lf 12684992677) (lf 12684992677)) (node (lf 14832738445) (lf 7231889365801174908940) (lf 14832738445) (lf 14832738445)) (node (lf 16980418733) (lf 9224471008630530801706) (lf 16980418733) (lf 16980418733)) (lf 3482023))) (node (node (node (lf 13892968591) (lf 7600770212876601507868) (lf 13892968591) (lf 13892968591)) (node (lf 8120639513) (lf 1107970178647597082) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 111060204470286) (lf 135804250415303) (lf 135804250415303)) (lf 69827377979483)) (node (node (lf 120409073901723) (lf 8855337967672552390696) (lf 120409073901723) (lf 120409073901723)) (node (lf 516145) (lf 1157552661676752978) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 115459056353306) (lf 8389369885) (lf 8389369885)) (lf 3440913)) (node (node (lf 89464347826477860678582280) (lf 9371873833230728282170) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 110514274869385) (lf 7453376393276635529224) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 7453376409769309945894) (lf 15369543845) (lf 15369543845)) (lf 3342663)) (node (node (lf 855780147877691534) (lf 1157516372826439688) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999912930287337614) (lf 7453376395475658784780) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132506789224625) (lf 9224317900536851087428) (lf 132506789224625) (lf 132506789224625)) (lf 3506553)))) (node (node (node (node (lf 109962438312073) (lf 7600743184681767469072) (lf 109962438312073) (lf 109962438312073)) (node (lf 12483739828) (lf 882782497342234636) (lf 12483739828) (lf 12483739828)) (node (lf 1728595) (lf 135249326424076) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 9224317901636362715206) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12147990681) (lf 9372026939125384740892) (lf 12147990681) (lf 12147990681)) (node (lf 12819325099) (lf 11141390374) (lf 12819325099) (lf 12819325099)) (node (lf 5973286937) (lf 7231862351899992031258) (lf 5973286937) (lf 5973286937)) (lf 9372081034554964132026)) (node (node (lf 14966579343) (lf 9371765739143089799212) (lf 14966579343) (lf 14966579343)) (node (lf 46734412161093) (lf 7305541231908302716936) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 7305676355290286866468) (lf 17114587355) (lf 17114587355)) (lf 3309861)) (node (node (lf 8560118009301034123400) (lf 9150566955237920948296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 58829174317131) (lf 8559928838321111941132) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835899561) (lf 7748515309948968140842) (lf 136904835899561) (lf 136904835899561)) (lf 3490133))) (node (node (node (lf 42334217707533) (lf 7527055287578597376016) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443154597) (lf 1157509776159227918) (lf 16443154597) (lf 16443154597)) (node (lf 64327403610195) (lf 90169483231246) (lf 64327403610195) (lf 64327403610195)) (node (lf 13798705064518622036022) (lf 9076843030437243453514) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 14362787992) (lf 8043681222930297585694) (lf 14362787992) (lf 14362787992)) (node (lf 12685107373) (lf 1107978977626996778) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 9002758790178584969242) (lf 67626341195803) (lf 67626341195803)) (lf 1153061708849987774)) (node (node (lf 160532187676709) (lf 9298086850338686091310) (lf 160532187676709) (lf 160532187676709)) (node (lf 179225630408775) (lf 6125012661583527231496) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827025) (lf 8560199067492894195748) (lf 1827025) (lf 1827025)) (lf 3326251)) (node (node (lf 26941055131685) (lf 9372062995410194464846) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052440094493409292) (lf 9224065668171392303116) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1925323) (lf 115460130095146) (lf 1925323) (lf 1925323)) (lf 3260771))) (node (node (node (lf 25840603766799) (lf 6420178589958019465240) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499303) (lf 1157562552718147598) (lf 1499303) (lf 1499303)) (node (lf 14832804037) (lf 9002893891570336563214) (lf 14832804037) (lf 14832804037)) (node (lf 66528440295513) (lf 135255500439656) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 50031738724379) (lf 7379508369780556333096) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 13288874054) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 9076680874462378754074) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3482023)) (node (node (lf 127005875364007) (lf 9372062982216054931510) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 9076545756577952743432) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 7748398214159633039398) (lf 1925349) (lf 1925349)) (lf 3522881)) (node (node (lf 1433647) (lf 9372081016405773746266) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 8560054939110678544396) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135039063198040236) (lf 8560181070686570725444) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3277173))) (node (node (node (lf 26939175854089) (lf 8043537106642709839900) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622839) (lf 765702107411333156) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 8560235084195285319694) (lf 14967038163) (lf 14967038163)) (lf 68727732002875)) (node (node (lf 33537051025421) (lf 9150503887250951602216) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 1126015364221583442) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 127553684439066) (lf 14832853149) (lf 14832853149)) (lf 3375385)) (node (node (lf 92919941079177) (lf 9371927876426256826426) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 7748542312855034740744) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 9076689888258703278118) (lf 16577781959) (lf 16577781959)) (lf 3539273)) (node (node (lf 3288702993) (lf 891801246032773128) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 9002902897670079692812) (lf 7583965261) (lf 7583965261)) (node (lf 7852679251) (lf 134153572876356) (lf 7852679251) (lf 7852679251)) (lf 3277179))))) (node (node (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702697) (lf 10805641224) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 111060070252556) (lf 14027448525) (lf 14027448525)) (node (lf 64329148440629) (lf 9224480030123436720196) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 79724190736521) (lf 9371765730346996776988) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 1157552658589745188) (lf 16711622825) (lf 16711622825)) (node (lf 16577716439) (lf 127552879132686) (lf 16577716439) (lf 16577716439)) (lf 69827243630651)) (node (node (lf 10478164998020239958028) (lf 8043744278822639026216) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548465) (lf 1157562558757945448) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 135250265948186) (lf 14832738461) (lf 14832738461)) (lf 3522841)) (node (node (lf 128105521160359) (lf 9372062984415078187066) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 9002956938666584981512) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 115459861659686) (lf 66528037642313) (lf 66528037642313)) (lf 3293515))) (node (node (node (lf 1663117) (lf 7600761199080276983824) (lf 1663117) (lf 1663117)) (node (lf 64325255864357) (lf 945844441829752844) (lf 64325255864357) (lf 64325255864357)) (node (lf 7718215763) (lf 6051225688587089690638) (lf 7718215763) (lf 7718215763)) (node (lf 1135043461982748884) (lf 135253218738246) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14228357272) (lf 6862963501421172195358) (lf 14228357272) (lf 14228357272)) (node (lf 16845856939) (lf 1157532867782803498) (lf 16845856939) (lf 16845856939)) (node (lf 14564384921) (lf 90170288537626) (lf 14564384921) (lf 14564384921)) (lf 14020102025499227422780)) (node (node (lf 270361) (lf 9372026947921477763116) (lf 270361) (lf 270361)) (node (lf 117111747322053) (lf 9076428662987640897544) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 9002776810074652622884) (lf 17114587343) (lf 17114587343)) (lf 3260711)) (node (node (lf 1342130966160048171) (lf 9372081006510169096264) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1486246157188972619) (lf 6051225687487578062860) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136904835670185) (lf 9224254835848416624682) (lf 136904835670185) (lf 136904835670185)) (lf 3539287))) (node (node (node (lf 10537279629) (lf 7600959357463881646096) (lf 10537279629) (lf 10537279629)) (node (lf 1499191) (lf 891801246435426318) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 7305676343195658960910) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310323383) (lf 9224480033421971603530) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10330573028833030774792) (lf 8043735266125826129950) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091061) (lf 909834885526011972) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 7748398207562563272730) (lf 121510733439179) (lf 121510733439179)) (lf 2105599)) (node (node (lf 1026919682631073957) (lf 9371765743541136310324) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127008023060679) (lf 8559982879317617229832) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105565) (lf 115459727441956) (lf 2105565) (lf 2105565)) (lf 3473717)) (node (node (lf 11879686315) (lf 9372026969911710318676) (lf 11879686315) (lf 11879686315)) (node (lf 112713566560397) (lf 7231871351402665394188) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175161517) (lf 9003056036550084984874) (lf 16175161517) (lf 16175161517)) (lf 3260777))) (node (node (node (lf 1216014783430656015) (lf 9371765728147973521432) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825655861) (lf 1157536165243994138) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907539) (lf 8560181040999756775438) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854497302812360920) (lf 137455329034356) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10671595675) (lf 8043618178033072422952) (lf 10671595675) (lf 10671595675)) (node (lf 12819292335) (lf 1157540566511796298) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 108861986488346) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293449)) (node (node (lf 1384489) (lf 9298059835337991585850) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 8560054936911655288840) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 9224137740059081523238) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 105015105904807) (lf 88520082333708) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858267791) (lf 7453367388276404027404) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 111063828348996) (lf 1974385) (lf 1974385)) (lf 3277175)))) (node (node (node (node (lf 1188989886728962057) (lf 3383707) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686289) (lf 725157614727577612) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 9002956940865608237068) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 9002920943954426413126) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114910844559497) (lf 8043699236229295472668) (lf 114910844559497) (lf 114910844559497)) (node (lf 67624193450011) (lf 765703206922960934) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401673) (lf 135249460641806) (lf 5973401673) (lf 5973401673)) (lf 114248139087094465260372026)) (node (node (lf 1302559) (lf 9298140890235679752232) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 1157560360539963508) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 9224480007033692536858) (lf 6376054863) (lf 6376054863)) (lf 3490077)) (node (node (lf 128104447385737) (lf 9150512912042392404040) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 134149546344456) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621361844068098088) (lf 135251071254566) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3195219))) (node (node (node (lf 1400987) (lf 7526983229984559317008) (lf 1400987) (lf 1400987)) (node (lf 12416622757) (lf 17248124940) (lf 12416622757) (lf 12416622757)) (node (lf 12470512453668972429395) (lf 7748326143371455447054) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 2023543) (lf 9224480031222948347974) (lf 2023543) (lf 2023543))) (node (node (lf 12282224793) (lf 8043591150937750011934) (lf 12282224793) (lf 12282224793)) (node (lf 4094124061) (lf 1157536166317735978) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 6272640667264605274138) (lf 16711885001) (lf 16711885001)) (lf 16980598973)) (node (node (lf 1319065) (lf 9297996778346138517550) (lf 1319065) (lf 1319065)) (node (lf 1026937276964864197) (lf 7453124191697502322696) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 761945) (lf 7453376408669798318116) (lf 761945) (lf 761945)) (lf 3457321)) (node (node (lf 11745468587) (lf 9372026965513663807564) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 7305604284502109274124) (lf 14698537163) (lf 14698537163)) (node (lf 9150666052579047833768) (lf 9224263843047671382058) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473761))) (node (node (node (lf 13758603405) (lf 9371864802941729341456) (lf 13758603405) (lf 13758603405)) (node (lf 12416639143) (lf 1044923633766301710) (lf 12416639143) (lf 12416639143)) (node (lf 134705007206611) (lf 93468018163726) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371592886) (lf 9224416987425234813010) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12416393353) (lf 9298140884738121613342) (lf 12416393353) (lf 12416393353)) (node (lf 4228341815) (lf 17248583748) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 9076563780872066908186) (lf 122610245066955) (lf 122610245066955)) (lf 3187075)) (node (node (lf 1368103) (lf 9371783759039157452854) (lf 1368103) (lf 1368103)) (node (lf 126458200129735) (lf 9224065665972369047560) (lf 126458200129735) (lf 126458200129735)) (node (lf 1777825) (lf 135250937036836) (lf 1777825) (lf 1777825)) (lf 3506491)) (node (node (lf 11611234445) (lf 9150666042126304673878) (lf 11611234445) (lf 11611234445)) (node (lf 14027432077) (lf 91268860657676) (lf 14027432077) (lf 14027432077)) (node (lf 16980517037) (lf 135251339690026) (lf 16980517037) (lf 16980517037)) (lf 3408241))) (node (node (node (lf 96217938927759) (lf 9372080980121890029592) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639541) (lf 10805788698) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 9224263827654508593166) (lf 119311441748167) (lf 119311441748167)) (lf 2056315)) (node (node (lf 120409073885339) (lf 7600959370658021179432) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325151) (lf 1107996569813041226) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 111061009776666) (lf 8389369941) (lf 8389369941)) (lf 3211535)) (node (node (lf 57727112241189) (lf 9371864826031473524794) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 7305793433487435923464) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876133) (lf 107763280150566) (lf 1876133) (lf 1876133)) (lf 3227975)) (node (node (lf 792729753094504590) (lf 630578723279699976) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 936862535504150670) (lf 9002893890470824935436) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175145169) (lf 115461874925636) (lf 16175145169) (lf 16175145169)) (lf 3424633)))) (node (node (node (node (lf 92369178460297) (lf 5829855753602429288464) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686353) (lf 1157515273583230988) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 9003056020057410568204) (lf 14027399313) (lf 14027399313)) (node (lf 13724936101522781667380) (lf 115462009143366) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7674638256168252833928) (lf 9150566931048665137180) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107355) (lf 1157536166049300518) (lf 12685107355) (lf 12685107355)) (node (lf 8120901717) (lf 9224480000436622770190) (lf 8120901717) (lf 8120901717)) (lf 140204578660539)) (node (node (lf 10671579279) (lf 9372062974519473537064) (lf 10671579279) (lf 10671579279)) (node (lf 2105505) (lf 6124949611188743929864) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 91270471270436) (lf 6375989279) (lf 6375989279)) (lf 3195173)) (node (node (lf 8560118009301034123428) (lf 9150548940839411433544) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 7231763265011608305676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404841) (lf 9224480013630762303526) (lf 132506789404841) (lf 132506789404841)) (lf 3342675))) (node (node (node (lf 1155085) (lf 6420241635954756255760) (lf 1155085) (lf 1155085)) (node (lf 1548469) (lf 1157560353560641548) (lf 1548469) (lf 1548469)) (node (lf 14631469267) (lf 9076491716680959082510) (lf 14631469267) (lf 14631469267)) (node (lf 69826975031351) (lf 9076743951245441122378) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12215107736) (lf 9371783745845017919518) (lf 12215107736) (lf 12215107736)) (node (lf 4094009373) (lf 11408850977) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 7748380193164053757978) (lf 52232909905995) (lf 52232909905995)) (lf 115457138711704186634616894)) (node (node (lf 1315079681447624741) (lf 8043708253324154880046) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125358554316997) (lf 9002650693891923230728) (lf 125358554316997) (lf 125358554316997)) (node (lf 106390194915959185433296928) (lf 9002902910864219226148) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195179)) (node (node (lf 15772115115) (lf 9371927887421373104206) (lf 15772115115) (lf 15772115115)) (node (lf 51132458688581) (lf 84671790792716) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255266859) (lf 9002920928561263624234) (lf 8255266859) (lf 8255266859)) (lf 3162467))) (node (node (node (lf 112711552868493) (lf 6198808653873847435288) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292327) (lf 1157559254183215118) (lf 12819292327) (lf 12819292327)) (node (lf 16443416787) (lf 7453367389375915655182) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393833) (lf 9076897078030818508882) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029859676187) (lf 9150359772062875484200) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 1157536168196784198) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 8560172040397571784730) (lf 138003407855819) (lf 138003407855819)) (lf 3350935)) (node (node (lf 161631833538599) (lf 9371909859828724056118) (lf 161631833538599) (lf 161631833538599)) (node (lf 48933166964805) (lf 6272640657369000624136) (lf 48933166964805) (lf 48933166964805)) (node (lf 942187) (lf 7231889380094826070054) (lf 942187) (lf 942187)) (lf 3440961)) (node (node (lf 11611185293) (lf 9372026973210245202010) (lf 11611185293) (lf 11611185293)) (node (lf 8117504253868195217548) (lf 7305676342096147333132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15369609389) (lf 9224480015829785559082) (lf 15369609389) (lf 15369609389)) (lf 3506545))) (node (node (node (lf 9346855575561) (lf 8043492070646436053020) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 1107970179386490906) (lf 12416639157) (lf 12416639157)) (node (lf 14564384967) (lf 9002920913168100835342) (lf 14564384967) (lf 14564384967)) (lf 69827377979451)) (node (node (lf 14698373275) (lf 9150485872852442087464) (lf 14698373275) (lf 14698373275)) (node (lf 466993) (lf 17248698450) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 9002956948562189631514) (lf 14832853205) (lf 14832853205)) (lf 3457297)) (node (node (lf 89464347826477860678565896) (lf 8855419042361449857082) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035271) (lf 7748524298456525225992) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 7748524314949199642662) (lf 16577798375) (lf 16577798375)) (lf 3424585)) (node (node (lf 1450033) (lf 765700456466169864) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 7748524300655548481548) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011328954544) (lf 127556503011396) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3187075)))) (node (node (node (node (lf 900812294652559497) (lf 8043465042451602014224) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1491124) (lf 882782501436162060) (lf 1491124) (lf 1491124)) (node (lf 63227757764691) (lf 137448349712396) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641205941) (lf 127556637229126) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14295474329) (lf 9372080982320913285148) (lf 14295474329) (lf 14295474329)) (node (lf 12819325083) (lf 17248337958) (lf 12819325083) (lf 12819325083)) (node (lf 8120901657) (lf 7305649328194964455450) (lf 8120901657) (lf 8120901657)) (lf 1135045110511911098)) (node (node (lf 8191210140627843104910) (lf 8043618180232095678508) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1459212463857270853) (lf 7748263089678137262088) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 7453250307880231714852) (lf 14967070879) (lf 14967070879)) (lf 3326245)) (node (node (lf 8560118009301034107016) (lf 9298239987019668127816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 58829979623499) (lf 78074720927756) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108474212521) (lf 8560172049193664806954) (lf 128108474212521) (lf 128108474212521)) (lf 3539285))) (node (node (node (lf 42334217805837) (lf 7600842263873569800208) (lf 42334217805837) (lf 42334217805837)) (node (lf 2007221) (lf 738678859104550926) (lf 2007221) (lf 2007221)) (node (lf 64327672045651) (lf 7231871352502177021966) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204444672215) (lf 135253487173706) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14362787998) (lf 7600977379558972555294) (lf 14362787998) (lf 14362787998)) (node (lf 12685107357) (lf 1157560355573907498) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 9076545766473557393434) (lf 67626072694859) (lf 67626072694859)) (lf 2105473)) (node (node (lf 99517413531813) (lf 9371873826633658515502) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167279687) (lf 6272586614173472079880) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105567) (lf 111061680865316) (lf 2105567) (lf 2105567)) (lf 3391789)) (node (node (lf 33538124898341) (lf 9372081009808703979598) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082885) (lf 6125057699778824273932) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925291) (lf 9002956957358282653738) (lf 1925291) (lf 1925291)) (lf 3309923))) (node (node (node (lf 43432789811215) (lf 7600770210677578252312) (lf 43432789811215) (lf 43432789811215)) (node (lf 16577388711) (lf 738678859909857306) (lf 16577388711) (lf 16577388711)) (node (lf 16443416773) (lf 9076680867865308987406) (lf 16443416773) (lf 16443416773)) (node (lf 66528440295481) (lf 137454523727976) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3959676955) (lf 9150395800859894513704) (lf 3959676955) (lf 3959676955)) (node (lf 12819325111) (lf 17248600134) (lf 12819325111) (lf 12819325111)) (node (lf 8191345281055680184474) (lf 9224254827052323602458) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3514795)) (node (node (lf 100067236446375) (lf 9372080996614564446262) (lf 100067236446375) (lf 100067236446375)) (node (lf 57729796874309) (lf 7231889363602151653384) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 8560054953404329705510) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 34637770743847) (lf 9298276037806919712880) (lf 34637770743847) (lf 34637770743847)) (node (lf 43435743043599) (lf 93467883945996) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080992568731861164) (lf 108864805060676) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 3309941))) (node (node (node (lf 44531361898505) (lf 9150341751067296202780) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622761) (lf 882795697723179044) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 115458251046926) (lf 135804116164807) (lf 135804116164807)) (lf 68727731871803)) (node (node (lf 51129237069837) (lf 9371864816135868874792) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564849) (lf 15570575464) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 9003056027753991962650) (lf 14832804045) (lf 14832804045)) (lf 3408153)) (node (node (lf 128104447402149) (lf 9150666026733141884986) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 8560199052099731406856) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 9224263840848648126502) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 3288670225) (lf 1157533965012746248) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 9076689873965052117004) (lf 5436448785) (lf 5436448785)) (node (lf 8255365235) (lf 135253084520516) (lf 8255365235) (lf 8255365235)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p29012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c365895d0d92257c7a4c60b1611253e278894f1ceb16642b0494f8d8e13c436686c90bba176c4a78f450d9625744af8b030c16251c73a8222929f1b2c36485510a9a189c2b083270b32253a7a2c6c70d9a256c365895d0b0e25442c488e30b0a13c42a8854d062a0c441818223043e39d42ad856d0ade0e5c0cb8001002600540b2884310ce04a41018405036609d424f80c90e021b6c37a808300b607c273ac6cd0d9217742ed81b100a23c3a4a9c6e10e0d253e1c686cb0d920c5418885610c52160409f8196923b16f42af855d0d9a1b2c36485510b5616a409f8e750bc913c62ae86c70d962574364895f0d7e2474099894f128e053430582b504de172411689530e8a13c436d88050d51253e11d891d8d8e1b2c4ae86c912be1afc48e894f128e182c15a826f1e8a17244a984f10d52201436d874504553d1636386cb12ba1b244af891d129e251c305855d0c52157c32685bb0b7e16cc366895b0bca3d141d983d31606161c7a4491d8b7a16fc2ae86cd0d961b242a88547062a0c2c0ed85e507ae247422f8626923b16fc7a6891c929f157436586c9129e189c7a68b08929f16ec2de85bf0d921b1c4af85470a7e0c2c18180a3110e008c15584e3129e256453dc0dd0cfe29ea7a6c5bb0b7e157436386cb12ba1b244af8551062e0c54188830b060618243058955128e0284051822310ce221c155812704ea127c27a82b901a2040c38486d90dfe032400080231e82025c0cf88430006238a7a5c397033e254400488e29e8b3d0436486cd0bba16ec7a24f49961e2b4458885ff06421d862ac87611e8f1fdc3db4f4586160c0c1118f4380460aaa7a0c6c70d962574364895f0d9a15442a383150616076c2ee85e50abe16f42d483d7064e189c4aa8609123924ae0d6892a923b2aec51986c7062a0c2c54581db0382247279fc2a904453cf62b98eae9e7709843264f3982a63cde00687210dc71fdc37148dd8d921b1c46e86989dbf1cac76f833e9e6b12041a84f33854e1a6a798c6cd0d9216fc2ed4f2f8d8e149c2aa40ed89fa03b40864f2d85c603c408f4f2b89d6142c6a44f29841a04fc0ca4f23881e3c8a6a4cd49020d3c9e5ea81e1178d3c96181853f023d2176030805f10b93c8e193838e9e4312a419b4e75864e13fc1eb486589ee13e419b485f90be017443249338eaa0be245cc5591cea069a455c8b900c2017c45548b9917201744994f1f832a067c78ec57b02c93c6e09f819e9e331b843da4d498a6e1c2440187aa8e7f200c39f479990061e623d8c6df0f6214da3c6c7b30f192036407880c9a8b35242608d449e2f159c19a4f158b76178a789c2a11e23095c11145a78b4e19b250bc5bb0bbd285610682c3027e285c50a83189e1f0834161813f03b53c36083822d0e161fc43a24f0b8b861582784c57b0ac13c1e2b185609e0b0b0c10683189e0709040bd814a9e0308ec0524ea99d5206a277fc2e105553b6676c87229d87156476181529dfb1bc43b74ef585723bd277dc0690e4a1bc63f286f09df315e46a54ef78afa373a77ac6c309ea0be4083875511d7200c38448e98d8a23962f582f90fa61f543ac468b88aa10da343c7e50ff519f675483a48cf71b24363867b0cfa1a1c34589dc8d0b1b3436588eb11ca161c474467b8d921b1c342897d0cf62622342c6850ce625ea741c7a90ee51b4e3698e829de707740d54ef183c206aa777c1531ddb04ec775ceb70e41273e06580a68e7b1b3436589ce8daf1b5c39e4ee98dae1da236ac6d5074d3b9e1d38ea903553b9674e833c9dc71b5c3954ee18e560d0476fc6d70ee91bbe3fc86ee9dbb120405f4edb8d9a1b2c2d485ab06a6059c19e81530ee61ea439449cf8b1616344e74ed98ff21e3a756cead0ab13b5e3f287829da31b2436385bb1da21a6276ac6d70e3d3b4e2dd85609da32374765cecb15ed3b0636686c91d813b3e09e8ecd9d6e1cd2765c09914e13b1e36686c91d8d1e563d487949d9315643de87938f9a1e4a763c1cb0bb93b162ac8ec38e461fe43dc4ec1878a176a75fc16f027523762dd86c90d8e135c34d82a711b93af62ad86cd0d9615442a68579071e16c275dc1b102993ae622986269d6f1fdc38a46eb8fee1baa75acea5074939ce73987829d671b2c36484570c4d237614584b50d9a1b2446e855b1572176c57585b90ab61b3436483b3074a1b563c386d50e7606a4758c1bb0bb93abe36586c9047a18a2756c7bf1d4e0e9a755c7bb1d111b3e3bf87830d9e1b4c38a87610f7604ec19286070ab13a6674c83209d531cec753c7a90f0d3a963c385590daa1efa751ca8b02de2c0a46ec561096a053c36686c9062a0c4455c8aeb0b7215ac2b6856f0ac62c245448197160205bc46e8e95161617e42ac87b70f761b3c36987150f0604e41d281bb0766178246ecb01159e1b2c36486c70aa2153456f838d06b223dc47c86570c162c2c46e821b0c993a3e74782229d430e9c74fc3411d3b3a143c04e9b874a0c9474cc77f1d2f1fdc3b04e958d961b1c23f864a9d273a245854e91848e088a747c24702ad1b4639b86d10e46054a746c6cb0d923a2e11f86289d1317e42ac4e878f723a163fc876c9d071ce40d44e818ab239d40d54e7f8fca1ce273ec6d31cf71eec2ac4e79890210e273bc5591ceb1ce4739c7e50f7539c639b8e6f8ff21c8a736c3430719) (ReplayFast.packedGroup 6 0x1b34365857b031216aa4aac02b012525460b68a9a9293000c50249479d0e156249ac02103e123fe0928f0c91c7127c06448c38ae609140a648918ad21b34365857b02fe16aa427c5c302871b243638f32827f156473983a280a71b343648315061616c4029813f0ad63cc479e81da827f224411280530d921b342d881bb0d8e1b2c4d889b3135e15442a68547062a0c2c4278609135604fc0ed8f310ab6158c2b684610286195c2c3898b071a3a545698ee91519050e543894f159504fe36386cb13621b244d986091356224402986cd0b6226bc09f814311fe176c2c4891d1601213e44880530d921b342d886c70d9626c44d7884f027e050c47f85db0b12157c2d58b0291231b2436386cb136226cc4a481111e91213e36486cd0b6206ec18a830b03b62a2c79885630ada2c0c56885870b12200e19085e18ece04e2088c6cb0d9215ac3144053806e1b2436685b10bc2000440181cf0d8e26bc35f81110ad6176c2dd85bd11c62244029884f0252080c20280850df221ae36f87d70bd1044601b86c90d9a16c42f08001100624d436386cb136226cc4d78317160627b42c38589131623fc0098015109e21ac0118021009a080c13a8f2514e6295c4488ef50222230a401c6cb0d8e26c436489b30c1618244a489ab01460284448886b024a13d415c8107093e09d406485e58e12200c37f45e18d961b1c4d886c91366178430585e51291178636486cd0b62073c0eb86cb0d8e26c44d78315062224d40cf88ff0b122c0c2b585db0b7616f42f08b06926b1b2436685b1039e00dc36389af0d7e154429f8315060616142b185db0b7616f4471889100a6213c0948203080a17b43eb86df0df2020402d81f107e224d403089a891c71b1c36489b30d7e151c29f830b0606049427a82b90d52202436f870f020a034415584e312de03744d648878dba1f4a2f2c6c90d9a16c401b86c70d9626c44d986091356028c050889110d6049427a82b9020e127c13a87090db21bfc06485e511fe000c024884e8bcb1b1c36489b30d9626c430489ab06221b342d881d70146224415c84f50d7e049401b81070e1e1b7c40486a7039e0c540cf85630bb616f42f0c0230cde1b1c36489b30a8e14fc18583030556138c4b7867f135916c62f2855d0bc116be2d8855b0b5d219e4ff89fb06b22812421c7d50ef11fd62b883368fe700c408647ef810a1f4637a86db0e02031a32dc33f09e30c8c15ace970ed504de36386cb12ba1b244af86cd0d7e15442a3830b060613c47a281370ab615b42b1856b0c9a27ac5828b030cb61824305865912aa251c05180a1110e088c43384f505720ad406486ff0db21c24400810702061a9c01b80d10cde0aac0d8803307ae178215ac6c70d92257c365895d026e158c7a2856b160618244aa860b128e15b42a680a110ce15bc2a88315062200047a541379e8a13c436386cb12ba1b344ad86c912be1afc2a685470bba176c09b82b50a5e14cc24b849b093e25544a88867064e1184302809f110e0ae4354880101961b6475e87cf10861e6610185ec856b04dc36686c909e2176c36386cb12ba257c35f854d0a8e14fc15a86050c12182c4aa894708c2028405183c510ce221c09384f505721e6436c87091002040c35380d109be256426184c515cd1e6636386cb12ba09d409386ff01890ad67a286c70d962574366895b0d92257c35f8551062e0c5415a8887024a13d415c87990d520bdc13982751002202447188670db21b7c3e7870f0bda041c2008405006e25444218015012d0ad636686c909e2176c2ee8f450d8e1b2c4ae895b0d7e1fcc33187ed0fde1fd436c86db0dbe20043e88705056a219c09380c900023af44218957840610142f642b58d921b1c4af86bf013e02744aa894709de0ad435447f384ea09bc433809d128d1e6615c84f50cc61aa43f6872d9006200229ace77035104de36386cb12ba04dc4718273083a1b3436484f10bb617747a2895f0d7e1e644aa8f290fe6255c331860b128e14d43968ebd1086000c05088669d7b154418b83151e811cb636686cb140a115475e85aa8a6b1b1c366895b04021b2c4ae82731e8a1afc00081770e5a1cbc36d86dd0fa21c0c2f685350802101406489511086004443349578d7e1b24363895f0d9625747a2841d026e238c13987991e522554366895b040213c42ed85510a9a14cc248849b0bda255c4a887d1064e1b6c2b0872d068e05dc000838e8fe71b1c366895b04021b2c4ae82730d9213c42ed85dd1e8a1afc2a88317062a1fbc3f986db0dba1f4439785ed02ee101400088431e83015c04b47998c12125c2778663088a1e643f64f29826e1b3436484f10bb60ecc2ee81bb1e8a1b1c365895d12be2554794845708aa2c0c565860b129f253c1924f298d8e2554365895d07661b244af86cd0b620d4c1938f29044a182c3148b089e532b3c774c31f129f1da476a813c826f3acc09b492b9dd605523b3c71d0e3f1ea43b341378d8e1b2c4ae894f12a2126c366895b0802059c36484f10bb60ecc2ee81bb1e8a257c7a68947027e15841118b090c12255422a80a10146219c443892b150e2b2c09b871f1dd20c92495c6c90d8e257c15c84f50d96257413a812709e21b342ee813f1e8a256c35f83110af63ca400080c90dfe1c0436c86db0e121f4408385ed006e07ec4958f409e9b)) (q (ReplayFast.packedGroup 6 0x1ed42a8853f14a20db429b83e307e626fa1b6c0790d921b1c4d3840100021b2c4f2849b024e09d406387070ebe1df41b680c1062e154418a80190126012c01389b3076e2ba2446c0190aa20c5418b809300923d2a442c3f303e621e636486c7137e3d7c4a2486d8fae214e3d986f89003080c20280808fdb049c06347558d961b1c2bb864a8e9b21544a489188e8b00e4494474395d2137c536871189822772387c27304ea2464384c01510dd1b6e2b286d98aee1582354c05f11a91a7603c86c90d8e15442a683150622067c1ca891913da269a331c481017119861ba83328c1715c475c46098876189a2f2c7b30e1d144e2bc839685eb1b3436585790b55038e17a889b111a038c43c42f585ea22dc06b897c897b08fc110422d8d921b1c11644978d921b1c2a3853f09c616ec34d44038d9a1b24196c56b0bb90bd606e80d511a106c636381b1110909be14881a883631b243638945128629ec498407982220c2c2f28547062e1b1c3668079113a06c408686c913c603ac076898313ae19fc588822d8b761a720d8c6c70d9a01e444e86c913c61b2c4f086090c163aca08ac1db0bb901fe36686c90b6101e636486c70d9a278c15c84f5024a179435f8315061601e436c8709100201fc353810301a2045449381db0cde1b2436386cd13c6151c29f8033036208b208ac6c90d8e1b344f184f5024a01e436c87090d7e1b2c4f0880105721aa44d68609138e09bc2f28551062e0c540dd803910a6024c08a832d137509be029807f00f21b6438486c90d8e1b344f184f5024a17942a88317062a0c2c2d881db135a00ec4aa8852845b260c2718f62826f15d419a41158d921b1c36689e3057213d435f85470a7e0c2c181802b005200b42ee86a70b76138c1558f6480ff04cc03c86d90e861b2436386cd13c60ae436589e100fe08ec4a5407f8c1609bc116407d857213d403dc125020d01e636386cd024a1b2c4f086ff00f221b424f8275018901e62f286c70d9a154418b831500f2214c065809680f31b1c36586cd13c20bd44e884910f561c4436489e309ea04942f286bf00f20bcc1358137015e032c46985130a6e045403f807b13e101e63f686c70d9a01e44a586cb13c20bd44e8849100fa1d5436489e30572049435f82f90e9a19843198137015e234c169821b130501f636686c705ee07fc0fe8913124e1b1c36586cd13c21afc3a680cb00fa198a17ac6c70d9a01e44a587ed0eaa1b244f182b9024a179436589e10d7e154418b8315016202cc469813704d60b6417c874d0196028404b89c710a6125c0ff81fd0cc6244c493807d8b0a3d3203cc7550e221bfc36486c70d9a278c15c81250bca1b2c4f086bf0aa20c5c18a826f1eae21b4201852d0922274405880b311a604dc16c82f9022a016c049885300fa1b3436382f500f2045405888d280fb1b1c36686cb13c2100c24d89a10922274429686ff1eae21b413787550e221b244f182b9024a179435f80b10166234c09b82d905f204540ff807d122600544f844038d8e1b2c36689e104de1b244f1860b0d7e1fb433186ff1eae21b43d588ff0b0a1b1c36586cd13c209bc36489e30c16089415c84f5024a03ec2f286bf0aa2151c29f8317062a0c44065809710a600ec0298f5b134223ec201819f0a6e04cc056822d13761d1422a86db0e16201408186a501a212f47b34f5b8aa215341cb8327015923fe2c286c70d961b344f0826f0d92278c30582b909ea179418a831111fe032c09989f1033e05cc4894f5784de049424f80c48bcb1b2436386cd13c61b2c4f080371eb621b4093849f04ea3d5c2f24a7994da195c53c4ac38d961b1c2bf8ac28e5f1c0c3ea872e9e53049c7944eb98d961b2475c475785f2031c3ab8f6b8fe21c022f2c89d09ea26b42f280c49ed31d5c17c4f45862e3d127b3c66f09c2275a7b2c9831ec719fc4eb4f618ace16a27afc06114a93ace4e380a312951e762b58eb28dbf1b7c3ce4f5d8ad216a27adc0370d9a1b1c36489e30d7e3d5c44e812509ea0ae44d6870f0dbe2024354874d8d921b1c36689e30d962784304860b138e02844a546e18dc21d327acc80f0e953d5e36486cd009e01342d849bb8d9a1b1c2a88547062e0c5418583d7075a00b401883ab13ae024c0868f251376214c44e88d300be035c51e4f558f661c124f6c58b13d93d4e1ae8a089ea30cec56f4ac384ca19324d6c2b9020d219e4d6886715860d745654f4f8ac626aa546c6cb0d9215ac31348fb8d9a1b1c47d8587151923ee36686c711f626827a6c31506223c6a4a4c58912913d2e36686cb0d92158c2d48f498abe17723f9c547062e0c2c3f980a69e8b008c0108f248dbb1b7437b4f418ada0cda79ec0cb10dd3ca606485e5020d1f8e3fc87e29deb0c5c0b280b700e23bd2786c31706a202e40398ef581ce3c92774c551062e0c541a68019008e01b40494adb8d961b1c56d4ebd847e39ce12e821e822308fc0884adb8912192a54dc0cb017926b6433836513591d9e3b38322951b163448949ff8ae6052a47dc58911f527b60038a0493631b2436386cb13ca1b344f185510a9a0e5c4d38587000a28124d7c6cb0d921b1c4f2863313a526b61ad8ada93571b3436585510a9a0c541888195071e15ec2d447f588be1fd24d4c2650c9d262e4ad832092df0e1c199495d864a256e3b3813a92b3) (ReplayFast.packedGroup 6 0x1560bb800100aa03220bbc0110d921b1c36589e500f20c5c2a88315062202540cf874c81931b2436386cb13ca09d44f580790d7e281406482010e0a1ecc3eb85ec81e7011c19c86c90d8e1b2c4f28079134e10042c3849b01e60dac3bc87d50e0605d44f5817710de09d406441778d8e1b2403c86cb13ca269c2c380f302ea032c50241758d961b3402385790b52159c1a781110a9a151c24083e308c2032c77480a681e71b2436389a70022011c36586cd062e154418a83110002025442a80071232067c2bc80578ac616a2008c0470d921b1c36589e500f20c5c2a885470a7e0c54008809510aa05dc07989a700ae161c5288077145a05d401180270e862bd2079c327018205dc02381110d921b1c36589e50d9a0d4c29885790ad20dcc2d5816701e6295c522800f0dd21d443b483230c1a08ec4a640f38d9a14c42b486cb008e15e42d5837301e60d4c19380c10d921b1c0bb8551062a0c5c008809510aa04cc18180770a663d1401288d503d601744a2453382ce044436486c70d9627941888303144228cc00786e90ea21da419083230766183403f8a15129914c607983270d921b1c0bb8551062a0c5c008809510aa1b2c4f280790a9a0c441cb819d0aea24640a581490b120284528833700ee014451640f3864e1b24363817700f2154418a83170022025442a84050252011c08886cb13ca1afc2a6853f060622441cb85310686274c2488533023e039c07880af01e6227c4c4864f13ba0abc1fc80771e5514ce2ba8891064e1b2436381770aa20c5418b8011012a215408886cb13ca01e446a80bf04ca0fe403b805d128a056448c814b029216240508a2d00a20cda298c891008e160419386c70d92154418a83170022025442a81110d9627944df83510162122446a805f07f3295c528865714b50c9e36486c702ee154418a83170022025442a804710de001400189a712320fe42c0817f136214c41a1887902b23bd419345319e1a0c9e05380a5064e3d3403f43f98d8e1b242a88315062e004404a885502521b2c4f2849f04ea031438287b30fae05dc001891900f2101410186bf062206742c285ec82ef00440238177112215a41fc837300ad0fe60bb857907c612040888a0b0d9a1b2c2d5816713ea1d5450685f9135e055439587510f8215842d9855887c727ec0888a0b0d921b1c2a68547140206d62308441139905de0888a0b0d921b1c36589e500f20c541888a050b12195c48c8a0d033a12244d440c78b7e0f8a008c1330d921b1c36589e500f200040638201036a004c008891910de16241398177024e127c39780c8836b031c02a820100021b2436386cb13ca01e435f8855025206d42c48919002a21bc13a849f019221ac38243e38ade3b1a1e3c03b13650db648c801507c621ba0bbc27302ed06d602380c706fa2c02063c001008e0ce436486c70d96279403c86bf134e10042c3849b06d61dec3d987d7018e1e6442a40c7808e015c36486c7134e0c5c2a88315012605d40638575036905d602385510a7e05d41a5802707e106d60258332818f01e436486c70d9627942c381110a9a151c5658461018e27320bac481008d031e36486c7063a012c4d940578d9a1b2c2bc8f5c808f015c18a83030d8e1b242a88317008e025442a853f07e621e40f880c70d3a159c36681af036a177202bc6c70d92154418a8317008e025442a854d00ae05d41ca405780ae1b1c3648551062a0c5c023809510aa1b2c4f28079134e161c1b68a51140a01dc516436d8d8e1b242a88315062e011c04a817510a9031e36386c90aa20c5418b8047012a21542a6838f018e269c433817591220db2063c54d0aa20e3c36686cb0d3a3d3c2d740578d921b1c02b8f4511a9015e01386c90d8e154418a8317008e025442a853f07da26fc02f8a54808f1b2436386cb13ca01e400080470b0e16244d3891904020054009886f10aa049c13a849f080a1fbc36386c900f21b2c4f280470b0e269c2c489190026215402b817d06d9015e01b80790d8e1b2436589e5008e161c4d385891232004c42a8405002a21bc24f8275024e15442a68585071a080400083170a8e14fc18580c90e021fc437a808300ae029c3f9810d07da039c35489be80af00dc36486c7062e151c18a830b064e26cc01d803d113e24a4086802f03b5011e36486c70d962794063870f018e080402a86c70d92011c42a81290002015c3d983c70fb21d7c39987050d9627940ba8919002a238c43743c780f21afc2f6417582ea053c1b640578d8e1b240238855018e0f1c10080010d962794398836d029e062448c827302e9011e06380010d921b1c36589e5062e154418a80930026004448c886f04e61b1c364804b13661b2c4f2849f006e011c024889f125213cc1fc405580021b2436386cb13ca01e418b8551062a14cc298840507fa21544d980930026004402b8055006e24644378929113e09cc1fcc2b71e510f1e063820100f21b2436386bf062e15442a6853f062a0e3438385eb080a0fe41fe8855137e26cc04983c707d91c1e00086c90d8e1f4c3ea8f3d0e0627ac36486c70d9627941f1c27511c5080603c86c90d8e0804101891900262152063c6c90d8e031c79e436d8aa214fc18a83031109031e060888d0d921b1c36589e50d7e09d44d3849b0002049c063807908021c1c3af877d06d6))) (q (q (ReplayFast.packedGroup 6 0x176c1d983a30f0e1ea439d81a9051602bc20745338aa214fc1f84443888629540168aea8a6324b433a892e89770d6419044438abe156c36686c90886177224dc17d0291110e0dd83c7157216e42af855b0d9a1b2436385db07662954221869b0d320a2c25a867d0351110e01483c70d9a156c364855f0bb60ecc0dd8ab90b72125c3c387a90e76110a24bc5b9074a11ae53884c51619110e1e38ab90352103e538829116190fe641e884d00c620ba1e3c6c70abe1b2479983c687c72a7c0be8a08878f00cc57580330a8e00bc29f84e3062e00ac7928025062a15440498303078e29541ef8a71161a2b7c262858103e60f8c418806310810f8e02f806111590f1e019853f005615441f88547005e138c18b8f2506160094086831501261b243638a71145e295458684c5136a224c4db8851118a19dc01c805d12e224840d6893687271564743833c87230f4c2ed436d9156211a1b4c20f01250c9e28e86bc85eb096411182e3016d0bc61c8854b072509ce20784f90aa9092e36285ea845b105c04941fb83f617a2100c6250a021aca0dac6c90506186c3344175863208bc0ed411585721a9a083c56712dd03f62b68332812f0c741fd83bc80ff04a401d84f3020d011e22b843680230044015804700420042023c5470aa2011c03f83d7005a004203fc0790d8e1b244d983fd00fe1b2c4f286cd062a0c2c2d881db0ade176c2af85bd012e215407e8013031e269c2c38b0081fb011c36486c70d96279403c86cd123216ac2c48114812f01fc000801100b61b2436386cb13ca01e435f81290406020c37c86f70f661f543eb870312ae161c2c4836d134d01fe02386c90d8e1b2c4f280790d9a15442a68315061603f44d9807f03b6025c2b783970bb6269c2de8587022b2ba456583b91459025e2c286c70d9203f44d98551062a0c5c04b88550252011c008805b00f21b3435f856312ae176c3eb85bd0f661be44008acf07722baa07ec551008e00442a3802d07ad011e36386c90a8e0044014830b062e0084086889f0aa20c5436586cd008e00ac08a809710aa01e4092805b0d7e16144ab87d70f661be44008039125200ec4d980c90ace15340ba80fd0b563c8c78780ac81fb01e436386c90aa20c5418b801100420c2c2a386cb0d9a011c0158115012e215420282030052043444f81250b0a2794181857b0b3207b448c894504e628bc5388a9f157203f40ef88e882eb004401680470192159c36486c70d9a1b2c2a8854d0a7e269c19a85a908aa15dc24583eb13a63d444df41158ace0e1c2d785a9031e157c08a40559dbe0552023c0550022016c36486c70d96279403c83170aa215342a3830b004200a4086889f024a011c2c38589134e24641ca80130002080400a885510de101413a849f0fa2020a023c6c90d8e151c008802106160c5c014810d00560c545168ab502ea1154056823b150e076c0234175802200b4574802914da1b2436385470a7e2bd426f871081ff15b419a40558636004436486c70d96279403c86bf062e151c29f830b067201544d384010b0e126c1b489eb0eee1de43f887d50f5a1e6c0108a2d005200b4536810d15d2227c07f85370976277426f841d08aa110c4e640af892e08b202ac37506220c5436386c90d96279403c80af0b1224640ce8055020308ec73940af80220dd402a86c90d8e0c5c2a88547062a0c2c11d8021012e28b40148855021a227c7ad83c680ab004436486c70d96279403c831506220c2c0cf89190b122a1c010802b145a076c55a8047838224a2008c6c90d8e1b2c4f28079062a0c44023801100aa02bc0648a510b0e16244d3891906ea067a064c6cd0d9615e41b98f60815f015402381110d921b1c36589e5062e154418a80c902020fe40578855012a00041be8174820315f474a40af80aa27a403c86bf0b0a02bc01b880110da255a079c5e10645032602a8a450222295c36486c70a9a151c0da8a4c815f1b2436380af11aa015450880110d921b1c18b85510a8e0c2c064810d147a227c06b803b13ba26cc1d683d681931b3436485510a8e0c54185802f006202c60ed83d70b6102be02a80110d921b1c18b853f062a0c2c181811f00462844073802f113e076c3a24055808e1b2436386cb062e154429f8315060603cc02a837d012a21540648101023e02c4057895f0c9e26bc5068077004628da080c011008e03cc02a837d06220c54080819502ef158c17a41018d921b1c46a80f3008e154418a831700aa0df404a885500be26fc1a180e984ba02fa064c01106220c5402380f300aa0df436386c910de154418b809510aa0dcc06483e3000624640ca814f00ee1b2c4f2849f04ea04a429f830304ba03144af80b70dfa1c0408f880f0fe203443a5870b04960bc41678101131203a444f40c98d921b1c36589e510de127c13a804701e601541be8551062a0c5c04a8855025215e419c853f060610742408f35018a274c05c86fd023e203c3d0846b0a16277426c83f080ab03cc36486c70d96279403c80550b12246400883150622067c0238015032e160418b853f060609740b280b703e200bc08f405581e6004436486c7062a0c44543805510de032c502819f0192254448c40558d921b1c36589e5093e0152064c01102222c0c02386c90d8e1b2c4f2831506221604561825d160a058c32c819f0e12) (ReplayFast.packedGroup 6 0x3a7c1d1490986a60cfa481c299044124062ba814c91ff12cc05542438486053247dc28b035123ce1ad833e91e308fc407485d90ba0d32474c1730271227673f8eb71139238e0b2816303ba059c0d388db9d9a04e246ac25d02c9234e74c83a2913f097479f489d8272069c0b381dd02c1226e32b85e10fc618f2449c0991975223604c8cb290231ec4408488583ba0a2c0d5485f8aea0cda42ec3d90745203e15482208ff30e8c1a983b306651fde1ba80188fe306a43eac28b0fa91f7673d8e7f03521df414587db844a08823eac221044a04f23e6c3df06811f1608480ac8f8717a4443853682eb0b0c0ba47b3824a3522299c1a10a651ea642e885e8f4b02bc76d478382821e0a0fdc6c503f5025e2768096822b1b0c08a46c184fe3c122d3c6cb0b4d041609281048207049408146b78d821ada35cc6c10d7102160948084810304a404040c5824e0312061c12701851a9636186a48d4f1b0c35345e98d8a17a23a8c7b30f491c4e3d987128dd31d4437446ed8f521bb2373c7a90dcd1e2e3ea878a8f471fc43d1409b901e026a3dfc7cd0fb91ebe3fc87c48dcb1fe437247ad8fee1f6a3d5c7f70f8515663df85588a6f1ebc29b475b8f5a14da3acc7ab0a6d0be63ad82f88df71d6417c409b8df6026a089c1230225020e0948082864f1b1c19342018d9208021b4c13106d108b6098822c90f31b144ab486f815e2b6a076c12d01d921ae0958f2c812304c4048409582620252049c13101250436096810c8bef1b342fb48678b720e9242ac5bd1d8119b6365866c8d7b1b1c35e466b8d9619aa334c6cb0cd1199e3658666823f04ac08f46bb8d8e1aea359c6c90d6521460a08aa88ebb0be429b8f190eb91d4e3a982f88ebf0be43af875c87eb05bc0aa43ef8b6a11a425f8ea083eb0fd429e83ee83df07bc17f81f4909b10ec1914841912202bc36686cb0b5625644d541418b7e05040578f06907b0cf4417ce850e2d2006578846915cd1ede38a81388ee71edc2ac476d8d961b1c03c89bd0b0e26420a0c141153e1bf4057825d03660592395ce9d074d050e1528222828305043f7855d02862c320a0c033028113c6278833c8d0b0ad4190414182822b7a2c6c58b0d0905060a0802f0aa214fc1f5866f0a8e138c2c681b0865716d457541418aa214fc1f5866f0fde151c15284e31d9610dc21c832b08c605042c6c787005629520a0c14f06821db43b987f90f521e04394872b0b1a059c0a087fd82aa1fee123821e836306c424b84428fe702bc36586c71e75110e36486c708851fbe2df87e7815e15823f2c3590fb3110419147d39df6055a379c7a90de5050618a83110282065a195c5510a9a0cac1c646f5848e1bd23e8c6cb0d92268c33a899c8d53195c31e458d8d9a1aa43e8858d0b1226323e8c6cd0d9626e42c5898e8f8305c40aa47bd8f9a1f9a3ddc7cd0ff91ee636686cb11b624ec2c489388e0f1c1c58546a98d9a1b2c35447838f062afa387c6cb0e1e1a123dac30b06063b4415547878f0e2b7a3d0c90d0b0e23ca3cdca9f03c22ae23c1cab308d22aa233dc6cb0cf61e0a3ccc23b04411cf611d821e8e471c8c3fc871702791c1e56f846915ed19ee36587070e7a19ea3c3c3df15d51e0e38389970b1223c23bec13d0e2b15647a387148ef725e42c488e68ef3089431447778d9a1b2403c89d50cee25da3a6c2a50e011d2e36486c71336264c33a89988e8b1fdc38a81388e8739bc3b14739854a138a399c76106491cc61a9872f82ce16ba395ca6d15d21c462da84c5074d1a3e3478e7d0ff502ee05080ba8e1f16244b247078d9a1c1a385c69d0d9a1b2c29886770d0a25fc2c689628a631b3436586c90a611c2674183408e0f242439e89948d3b1b2c363807911f61a742c589a48e0b045c05f470184c2088a37ec25d04451be63de85588def3b140aa46f58516088a36ac5b90d921b1c49f893d0cee19d477346a99202240c2c388ee8d3b1b2c36388fb122d19f677081568cf7161c4854659961e2bec3058ad28bdb3b140ab45eb8f8215622f0c7b90ab114c64ef89110b1a267a24bc6890cfe0042221c1b1136e19dc4da43c78f521e1c24b431787660e920d8c6c90d8e25c44ba867512e5014e364805312da19d44b540af8abe156c36686c90d8e02bc34c85e10bd902be05781b100622baa0d8c55f0ab61b3436485dd0bd60c2c1e3830305560c5c221805b062a07c455c85470bda009c086865903621b24586840f0a6119662f581bb06160f1c18182ab08862ae40f08b0d081e2a7c33d81a90afe1ce458587e50bfe39ea2f6c0af15d517ae2af855b0d9a1b242a3853f09c617861d685da815f157c2ad86cd0d9217740578023078e110c55c85b90abe156c36686c9062a0c2c0dd81db0bb60ecc2f083a30f061e1c3f287a90f761cec0d381e1153e3abc2f545e1815e008c1e383150616076c0dd8443157216e42ad83df0bc22b7c0f0857d034e2c2c39c87e50f763abc7448b088bd72c242bf8e92815f110c1e380af157216e42af855b0d9a1b2436385331da21a6c34c828b096a1b542f0c3df153e160456f4533862a016c18181f10732151c29f830b0556138c207853308d625c2299c3990a8e14fc271831700b63c9423588b500c624b2057c3d90abe156c36686c9073214cc01485dd078e2ae42dc83990abe156c36686c90376)) (q (ReplayFast.packedGroup 6 0x2a7c0a08ab902ce06ec2358221051606a439b821f1cde26c2299c9fb0022158c56f82f7153e0f1c299446b80423c3a1e3c1410f0e0f1a17bc9fb15d6050455c86cd0022158c29f86c90a8e0c54185830311222a2417b878714aa19c451781db0382177401485bb08d6103c27182ab123d19c64fd82f70f0e14ce0108a5485ef00444488a890ac621044fd8aeb0d961b3405785ab02ce154429f83eb02821b2418a830b0a66076c1e985db066e00842dd802305ed14ce0a08ab90b721b3436485b107660f4c1d18a2f0efe07043a244439dca0e8a1f1c5bb125d0f1e3cd87a487231b2c36680af0ac616ac2d481410aa215341c7818f01610bde29f830b0606278415581b1158214cc52e40958376069a008c9fb15d62c040a08ab90022154429f89fb07d602bc17b8a550f0e02541c88023078e05843cd87b8878f28bc4fd878702822ae42dc85510a7e0fac05786c90d8e0c541858a0b161a1b543cd817d1512076c0e0889d124619c449243918ada1b343648533006a16ec1c842f796022b7c0a08ab9002215b42a8853f13f60fac36586c90d7e151c185805b004200a4086870f0002211c3bd8167002600541e383e31da21ed4586846b081e138c221888b12f225ec434884507ba0f6c27a849f05ed1dee55c80af0d9a1b2c2a3853f02c22a7c76887b508d6103c271877b12ed0f1e36686c9062a0c2c0ed83c712c30ecc2d848478ada27ec0a080af01fa0ecc4238a9f02c205f40b383c6908f2ae436686cb0a8e14fc76887b508d6103c271897712f2161c4b043c7945e2ae436686c9062a0c2c54481db038204e42ee871d0b760f1a387c02902822c0456f8551015e153418a8311072a28241ae870f11aa0672387cb01157202bc3668161153e27b476887b511ea103c387409594aa2c0456f85510a9a0c541ca8a09012a03f41ae83d3108e01dc5174a0d82fa0582505c56d015e3b4a340c6cd0d9216ec2ed85dd076606ec34081a694032ba456b835915911a0636486c70e763a9c43384b50d3119e62b785da8c132b8c56a8359160d00464fd814115722b3c5758adf16020d643048a890ef20c842dc86c90d8e1d9438f8ed70ab2219c25a8011161a16ec34c40118cf21a0400847798d9a1b241d983b90b62075c5174609959e2b7c1ac8141157227ec57585b90d961b245008a0b161228143bc871d0e3e182419147798d961b243bc813a940b02bc5024a0b815e282c38f85590bf63b4c5864a0b8d9a1b241908323076610ec22085b115ee06ec5064a018b721b34364855d0ad62c2450083b30b6206ec50583230876110457b8a0d886a118c4a6871d0ab2181c09e4a0b8d921b1c3b2871f1cfe15640d485fb05161a6c5864a018b721b2436383210eca1c7c76b855910ce17ec25a8699161902c636686c90aa2151c18a830b016127ee0a080af0d9a1b2418a830b10aa27ec3f3856f004e076c2d883b316022a245008a0582de059c0b08a9e9403050455c8acf15be2c045448a2f03820d6440147e78b7a1f9a4fdc8550b7a050405786cd0d961b242a8854d062a0c2c2b185a90bba176c2d5838f0796063c0ed47b783821eda42ac56d10a91a161ac868493eb0ad419e46858d0a0cf24f8c56f0ac127b65048b0102e22a7a4f5c167015e04cc7518aa102c20ecc4f586cd0d9216c418a8303035e07c24f5c9eb005a2bb24f5c13313d6008451949eb8d9a1b241d985b1062a0c2c01b83b903b62b442b68f3093d309f433542f7825214dc3ad86dd1ed6020c17b87ec93cb024c048821300390b1608682c50155278e28182bf0219278627b84e293bf07bc0f8820702c52776176811e93af12a425083488b1f195c2c749d584ba057a4c8c43b1321274e23189d1887610d24e6c4db0871271e294811e937f0b0c1028318937b28ac51383189377195c2c949b98882185a309c6570c2526de11a8902936b39ec2ac8ed71d061fe24d9c02317d9269e2bd89a69363091c0aa49af837606a24d6c3df074526ae1ad8b46935311a419f49a782fe05824d0c23d043d267e1a98463069d25264a48788933b156c1a6499b8af20d324ccc3871e2d265e2408f35069e10241a7843906f625ca4cac69f0d360bac193499384fa19a24c8c4b5086d1fe61ef87f88da71b4c38c48e384ba238a3fcc7f906791d3e0f0874f1de1263e0ee8156931339ec2ac8ed70e3e0e9425a8988931b115478b4989886e260e21d832492ff159c1b9833292fb12041a7445188a210da42ec35310b925d61a0895f88c6257a421c8430a6d25ce26484d10aa925c6226843692df3adc49e496d88aa10d24b1c4530869257e25a843892b33c9c5cb49199cf6156476b871f123110962128324830f15ec0c349578ab209561ef8708830f061c12a816292ab1bb402249518132327a4a6ce83067d060e0c18160929715942b0489d9cf622743b949498dae069a4a2c3750669250e13a875c927f0dbc1a6493d82da04e249cc57912711d3e1458e8e8bdb39ec73f85ed03551c4e25a83a685270d4c21d8f1682270a4c08987130e9d24ee0f0815692730dcc1a74937928e0cfa498c4a50cd124be2b38560925b032c00e49299cf6078473f81a6924f05b4761492186b20cfa2f6c6f50bd924661928425074920460f081a68d73204435c491786ba0cfa489c365168505160be81449223195c30a490b87be) (ReplayFast.packedGroup 6 0x4e4775815286533b8c3e540718022077436686c90b7217ac09f86d70e89014e0388b0d0652014c36386c90b761a6c145801103ba213c55c85b91d010ca658586c70d9216ec34c869b0806151c29f83290bf21e74584405380e2100c0578af115e616ec02985f915da04462b5856080a7100c0888ac900e22bcc2dd8af10022077405786cd0d921b1c3058ae711ba1a6c4f88a9705162a0c2b0856b15da195c31d871f06420c8c1d9843b0b62014c21a81bb155e118c0d287370e6a1f8c75b863d027a19e61238659844a087a31dc6570516100c00881dd015e1cec3e487df0fd2164c0b38163048e06cc31e8aaf08c6069421a813508762442305c4030b761b2436385470a7e107434d869906530aa426f411180e2100c5058af280e30ca40888070863f3bcc00841118636068c3a540f792920e8a038c32901ee06842a685510b0a125c00883970cde100c2a3853f062a0c2c18181f1004200a403880b10556138c086817d063e044224bc6bf00210ca607b8011157216fc01281af08061b3436485510a8e16c42ee832907ad0c7e36686cb0d920c7c24b8675130226142c488ec863f1b243bb831f0b12243c33b88e6863f1b2c36489d90cee25e20d1c5fb0cb1044608881a30d8e03e40718a7914e5068e36586c713b6125c4c34177815e0c54181816303d903de0d185fb02ee16fc07b8779157105de18f81a30bf6100c00886cd0d961b24363860b0c762b245788aaf0cae268c4d286770ce625942ac81ad0e3e05dc2d8463b863e2b3c305831f034619bc20186cb0d8e151c29f863b157e0e8432b89a50fa2008c271463b8b6a068c2fd866f08061b2c36486c70a8e14fc31d86571346269433b87d10e72259231dc6cd0d92156438f832107660ee42d881cf146d182e3aa81a28743100c36686c90aa2151c1eb8679016103de0d1866f08061b2c36486c70a8e14fc57886571346269433b87d112ca03dc271431f8806068c2b6860b063e02bc1a7834d07b20e842db85fb0c762baa1d0c5fb0cde1b2c36486c70a8e14fc5578abf0b6a195c73d89a3134a3b5c3e886750742137421883b3065d0c7e2b687ee862f16fc2b041a38b0a100c0888aed161e16d42ff87790ef62aec2f58e7b0ee63b5476b8e97063e068c568856d062e3cc20d1c6cd0d920c841d989eb034616c218fc5bf08062bb400886cd0d9212d438784bf035a2be42d885dd076615b421b831f15a11c3e24b86c90d8e1c3a3bdca8b018e2aea387c9690cea259a305c14115721c3c30587558bf61d2e201877915d5182e18d84030cde15342a3853f0eaa19643bc8aed0c161374245877b0e9519662ff86030cb11de62db85590bd63a9c36b87788ef7200456b4755828219bc2a685470a7e2aec30584dd09161e0c3a5470f880605043aa8b0b0bfe1dec5578aa7157616d42b586cb0d921c3c313477b8b6e100c00881dd0ee615642f58e971d4e1b5c3bc8ac915da025436686c90b622a341d9831f88760c7a3bcc5b70022077436686c9034e06ac0dd8497062e16c23aacb0b0bf600440ee86cb0d921b1c32b89a3134a19cc33b85eb0dae06ac367c14115711afe18a830303d918e60ee88b887270d641c945338cae18e2201c0330805136626c8e788807004418a8303005a07c2195ce830679068e0dd813882ef0ecc190405380221b3436486c70b6206b434d40118d7e00442b58b0880230044029886f1615014e0298855159e17e420186bf0ac60cac02988550b7a004436686c915722c040bb8657034617ac76a8139037607042d883cb145d068e30280af0d961b24363854d0a8e16dc586869909ae12d457b84610882250429981a30e3a04e2201c0af00a616f420146bf8fce014a354c5f90d5114ce3ca871f0882103c4cf8322881f17f4220842e865700cc029c011015e1b3436485510a8e14fc02985bf018e15842b6802507ae16c40dd8a2f15d62b3c54483b902ee04e438e871f06420d4c299405380a61afc05786c90d8e2bac55c8b0d159e16ec34d8699051612d4195840393e22a22195c5b902ee0cac0dd83c791b606a2195c6cd0d9216c420183b316121b3c1d241778022059c502817680a70f1c19586bf159e2bac3cd8a5500a61de401080b080a70cac3cd8a550cde151c29f80530052138a029c6bf15720cac3cd8a550eaa19bc18583030ce219bc0298029081d1d562a8854700420f5a195cab915d60cac008886f161617fc3aa86cd0d9215642f58ea70dae219c3a2c745034d1d5658585ff092e3a023a2c1bb12c11c3e21d87078ec20c8a35fc01101921afc58046d5933e164a35fc6cb015e1b1c35f864d002205942b685610b7616cc5758ab9161a2c2c2ff8e8d1612195c2f0863b0f5e0f641a680c906a60dd44f685928d7f00444378247002215b405785610b7616cc0648aeb15722c045868b0b0bfe3a3458486570c761be41ec87bd0c7a118c1a8463b8ab23a9c2f586d70d9a1b2409f83a70766125c4d785b08b5318ec3de86f88a670d3401583f088d712241a8417782ee2c021e3c0af11a90e46495813885ef17843d78592802302bc00885630ac20bdc18a86cb0d9a02bc00885630b560c442d489fb0a660e441c3819515be2a7c1e38a5515d6050455c85b902ce0d4c2dd846b029a247435f8e9115be01542318755086a1c1a35fc30b060619c601482aa88d7)))) (q (q (q (ReplayFast.packedGroup 6 0xb2c10281da92df16ec350496b8b761aac34f49698f5e1c5a4b3c40b0bed25961ba834e92c30a943cc495b887602b24a4c441122109de11082770445144e29d853d06a2144c1a546dd85be053436e89fe92830dc419a439d86420e7419e4935889611cc219492f8542096c111480386b605b44014663825604bc33149258cca18a2491c8670b723aa248fc1bb027924767b580c48d2b1a5435d490f86ca0d644fe427b84f6058a476c27f04ee058a44cc3650cae0c8c44c859291cf075c0a648dd86fa0d321b4c017003a105c1b448db843e0aec11148d5803a005c25184170a7d22e6251848a916f09e41038159033922a645b822305c6047c23e88a8916f0ba405a811f1153147c21c48a7895212841a7489d8a7215141f841d583aa074418c464985d6148c32486bc84030b1c10048998e3e1f22448c6ab0d35223e2bf856090df1294333486b82fa15a42bd89a70296126c434c16305ce09dc008478380ae0a0413d87830295015e00b822d00ad21561cb834e90a30bac35d484f82c2156c0a44847839615bc2ef42738a3209ca422c3b9064121060e5856f0bc5200629289dc831b06340a547f386ca0c823f7c525023d1f9e03b800c8fa310542fb47b9858e1a0a3d2c17d0f491ed627f853e8f4b0524161814a8f3b122405e479b82fe05223c3c49b02fa1e0e2ad81628ef7101c1f84779894a19b23bbc5270d751db637487688eab0d6c190474b8b0205923a2c51b0a4210e239cc4d708711cde0c481608e5b1ef43e34273894609ca387c4f907ad1c2e16f86dd84f20af610682bd06311b3e1a183ec8d9b04c409786cc834704ac09781a28d9b05f400b46cb825a04bc78046c9854e1382235c57d08d51b1e4b787208d8304b409780a68a0b17742ef82c70a0a1aca35fc40b041617da353c3590b220cf434ece830f911a0e2af855b0bc61774340c4110bed19ee0608247017919d67378e85067e18cc0aa4671894a19aa31cc4830869169e14385a6820b13d439688eb0e7e1a9c082829103850ca60b8859306520552258c4a3096202f22cfc59f1ce91826292886a8b8b12cc336458d89ae10da2c5c3d30665161e27c84ff086d15562dd8f06802300444df45518022265a2a6c01112e509ce008827282eb00440ba454780221b0229fc0110aa90c66008831883d307a446745318b8a158224bc6d30279100e192871f0fbd0fae4ad83228743223c46080d512d5037643888a901ba229a043c08700310c7e36e870c862b12fc75a430b82e2054a181c5ff0ab107a64bd80d51131073e2718436836316d426285fb1d6906b62fd8ea48347097405b41779d6e04ea0a0c715027503de1dc813e81931c7c19140c7863a10ba057c16d00a902560d585fb1ced01e633a88b680e3115c21a405782fa0072029c7ad0ee5004636686c90aa2151c008840300a60d4c02b807115d202542df80f715e601e42ed85dd039e06b41eb80c70d3a032438586770b1901e6038840301ee2bcc02b8ae900a61b2c36486c70a9a151c2b6856b15922bb40578ae708c211040a080790b0e272433a89ca80f31b3436480790cea27120a0c071080615b4564856b15da02bc57384410a8e153423080f70a7e137402b8ae900a61b3436589c30b0e2702057c095028202bc029835312f903de4278095880601c436486c7012a2bcc2dd869b00e2100c04a8af30b76015c0298353015e1b2436385470a7e0aa434c84df0ac215b44be8a00812b025420180710bfe1fcc5784095880601c455785b70022077436686c91cf639fc07b80950b6103de2018071155e16dc73d8e7f002207742a88547062a0c0c07b817705160a4453381a700460f5c512856d03822a0c11181ed02b205220bbc40300e20c7c55740f78376100c0388aaf0c720042058c56d062d01d60b7815280e301c400880b10aa2100c29f807507e103261a986cb0d9214c42c58587122902c60298353015e0d32038c011062a0c0c0a080710aba15b449a83a080e300440ee807110a216e4058868115c502c603888510ef217fc3f98ae080e302c40a0805700a60d4c057807116020cec1ac835d15722b3c50485b901fa0f4c51780c90b761724586849b1512070444e87f30345032600883150282014c1a986cd0d920c2c2ee81db02fa05dc00e80b30cf501c600881dd0d9a1b2436780710bba176c0dd83b301ed01c636785b900220c541818141019207c402b805306a6077418585bb00e206ec2e481a701fa1cec3048ea7074e12d433881b080e316ec36785b90162032402b80530022077436686c90b620ecc07b83a30f121b5c0d581e900e20704544814902fa3d4c58041e980220c541818141126901c602b805306a628b451c876d0d0601c2064c4030aa214fc1f540b18282125a02bc05306a602bc36686cb00ad014e00886cd0d920c54185830300a615b40f480c9028202c42ee85db07a6076c44881ec81631b2c05786cd00a615b40f485ab00220c540648141060607b40ac81f10b760504185830300520aac111405380a602c4580463b8bf21562058c63b0162004418a8303126902c620180b11122125a31dc4030d9a1b242a885470b7e07a42b185dd0bb60c460e783d683d3014c58040c7818e05042018011015e154429f83150622065c0cf81e906ea18ea029c7f300a518ee1f8834c81ef16e407b460b82de) (ReplayFast.packedGroup 6 0x21a40a4489785ca1af2313c62d0c4e0a0c338489586a60d2a445ccf90bfe33ea43ecdc10bfe370a43cc55b091219421eac3cf07a921de2b58c0e90e71c7442ec71f1d4e2174190486d9abe15946b147778ca20bac3bb447588ea0d3a430c56d10c109f613e866c8e570f7c39587cc90d71e2c29b48618ad6336a42cc56f0ada3272429c16f1309214642887728497084c125422d802e08b400e48519d2e12ea418c35b1061212e112813a906327d43aa481382ce005a406c56d1a59202e1ad833c900f1104079480586b613c21eac3d50a7d1ffe28d89e0810302042c847fd82de05b459947ed84c202f23ebc2830cd91f3e1b287ce8ec31d8413845978b2e31ec2db8c488f9f05cc1f547c38dce1c723d8c16702751e6e1308f3e8f1b156c3c647838d221e0a3c6c46f114e10d23c1c2c10d651d7e4c08c888e8b31d43a0c5b9189d1bee2628eb48dbb06140b146c3825e04b405246b7890619421f6c74507d907660ec81d306311a9626083a48b37166c328469784be087a344c8510ca119fe1ad832286f70dec23b834e819f033c00e46458b720e9a320c099186d18fe239844b0869186e0128c4a856b0c8c15a89a88c330d6c32d4613854e0882304c4ab086917a627b853e8b9f17ac77187fc8b9b026461a45cb86fa0d3a2e2c2a50441169e244834e8b473a0c38f839c8b431d0c19145978b6a16e462a458b86b21c1a2c4c16f06b20faa2b9c35b02da0faa093c1270cfd015e0be8056825304a4425455182521f0a297c5790aa114b60be87828a2315cc36e44f38bfa26e2273c5f90c2513962fc89108103080c040449d8b7e265a0cdc405102506660cd830d03310f862b4879a874716e41d1411589ea0452042c56f010901e61728078874312ac4bd42f98b020d42179c57911b90b562b788e685a31b3443542cf85121712157c56d0b150a3e2ba8332851b19d42c9427186ca0c8a125c40d012507fe2c0856083fb13b41dd4081880a0204436881283d300ac09041b589ce14e4272412181962a6c30480b6820b098410f40e389f61aca06ec20503d5036e10a859712cd02160eb814880ff081c173815903d501e634b851d0d7501662a083010aee1af2001c94300060394001894301b6250c001812b025a03844394003825a000c4458943025621da001c943025621f442c80d500f201fc08282f3051e1a9444b849f00b207a44308115100a3dac3f6894310fa035409581311062216403c807f020a0bcc147805910c207a408a88090b4e22f4403888705a222b416788b10002000c45188b70b0a169443c85a280b3250c43e885901aa01e403f81050d4a225c24f812b025a0b5407182d1115a0b3c458828d026220c415785410242154c02c85a3080a021406e85d90baa230401d84f3036a1f5c429878d0f6202041dd83e100b60e641f888c4836b04c40958831080a150418983010496162445186bb0d7a05643238f0b03d90216202803903861d0439f88530f9e021412580010006161445b88a280b304ac09888310a8204b42a98313060217342e585cf118201642fb86bb0d7a00ec2bb8f0b143501fe098812b128621f406a8831025a1b1436185a3119e17342e788c100b200ec4f34079826204ac4a1887d01aa20c42a0812d060207f410180dd0b46171c2e780790d3e1aea03cc1310256250c43e80d51062080c2d1812d03fa03742e888c10b9e21840f482af00f2045440485e500fd0416095894310fa03541578859024204b41848549020a14b429784930932127c24e88c9118e225c45e863f04e2038c3af880b0cde1a2430c86b2820b04ac4a1887d01aa2164096810504d209d413688b1112e22bc32080e303fe07a44308689022a20243ff880d05f2144446486450b4206d42d142f9826204ac4a1887d01aa20c409087b1080a1adc2d1862f0b4107fe18485490c3625bc3594105826204ac4a1887d01aa20c4157885902421bec49982f9110e169c08281ff128621f406a812b114622f42a983130bd2168c2d285f6820b04c4095894310fa035441882af025a0ffc20283a10b4617342e881e901ba00e4082487d928604ac06988b49097080c20288e48b4704ac096889501aa232a2d0c9430a9e0c3c3358859026204bc2d185a1003e21f450380030012212a43ec12b025a21f406a88a2912f250c44b897883d3250c095812d03d1265e0e581b8912f04ac0968896930f120c21c495388fe10e24a1c12b025a03e453748d186260c040f84813840617a23e1c203080a1f0a33fc49f128519de229843680f301e433f867711a101e603c88b48eaf0be42f281028c433d5406245a79eaa12743ab42718a9e04ac138826d114622bc31085a69017153c187812b1026202c35b862f0cd2181430c89528c7f1504180863f0d791a96095812d059e0b54458864101c507fe13881fe836b04ac06a813110620abc2a7830f036a19ac4c98861119e161430286a5100e221c43c46418a820c0432086bc92a71a944674757800a1fb20ffc00303fe1d5a43bc0df10ed1e8e3a98f5904991d6e3ad87a308d923364a980c4912f225c06a88cc90c3035427a88ce90b304ac096812f10c2035442c4689825604b4344867703d10a5e14b8220930b070409c485592ee21524c0c359126d25f60928129008125ee14186210cd925de1a7840906a1125e2ab849692e7)) (q (ReplayFast.packedGroup 6 0x44202cc16706a6015201fc12b025e0d1a01dc1310256016401d83a9007e20ac0318836875304c4095812d104a018c410403b825604b401e805f007621c202cc3a9007601621d4c131025a20e401f8826834f16e40d3434784c202da16ec6570651091640881279ce224ea02cc12b025a220c02e887480a31b2c0958309062604bc0ed8051024e15b41578337004601642dd8561048a0d1c2b685bb0a9e154c1ca86d90a9e1504095812f0172115424542458262008c02c85bb0ada1584157830f02560c4c0978387002e065c0ad80b6824f0914189830903b6153c18781310aa604bc0938023004201642dd856105ba0ea400c8017071a16040cb43a98a9e154c1cb88d10a82154c1f88a5302522bfc1b28a0685bb0c4c18481db0042008c02c85bb024e1584468824505ba15e441642dd8262008c02c85bb025e00642cf8016824f06ec189830903b609142b5856300460b742a78131025a152409780a70876118409383a90e3a006438f83230cc620ea202c1e10c150ea62a781310aa604bc1a98397102603ca1b6c09915310b7652f82dd0623026454242dd825a04bc053812b025e1b0c05b80b9043610c4001424586260c240ed81bb14fe2b1455285b900460914001828b03521cd475b8126848b15042a484df040704ac096812f017210c405340598a82152427188aa80a30c4c18481db00a20f4c566405180a200cc02c418f844a10ec4ae4127827a0894361405980a20c6c2a985490621014618d85530a9201441eb83ab06120c4c02881db048a016206ec5f910a101660c785490aa60c6c02883d7061217442ec85d70b92153c2a0830f060200c41d6802d00060aac769869911a201641cb866d0406037441d857d0d7903761878313033a037409342038a820c0444786bc81bb0c0406e81291482293c0b889f2825304c4095836c824f04c4095812d025e23d443188a110f623e447b883311b21b14101827509ea0ae420282dd024e04a428685170f420ea4477418f80a215242a9831b07ae0c4c18481db0bae153c098812b0612154c180812f0032005c018818f075a0e3400182ab1da60d1e1a380b8921f07840a94245848a1b0a455c00306120c047a1483b921e280c1ad8ad8905b154c2a083f30636153c1c7813102562b745038a5306b60db6455836d1076018c416436d826204ac1b64a579d9a204252ac45908ba14fa528c2e505552936117821e91ff12ac47f4a4582b6087a315c45f0ae218aa427c22305fe0b8417a89d501963c7a176ca3902ca0bb418c477986b2196a338c3b91d3519ae171884e8c1315fc12f8a38847b182434b83a1047a1de421a46098cd619c43044a3d8f7e1f1a51cc163040e059251bc5bb132928ce16082aa8faf1af419385230871129e25384ad0869129625287d6945f128c7364a2d8942140429f42e985d202f2515c2c70d6525ee5158ce112f63822515ca251c3a13146714a25898212fc676436b86760daa50dc56f02911d1e08f85390219039e073811e8d4f156c2af85da841f083c0ed45118aea0522104c20903e1024e20c8092889f08f428840b581960292051c21b087210dc05180b501f10ff6227843684d705bc1ac86850d4e0cf427883fd0ed61dd475b87ab1dc604ec2c9815502a60ac4135860d0456286c3a34a21884e178250dc88703f5285635585bb12d61a6c28e84f709bd094e1298231043d2846373871f001e0c8c060843b01550da60658368941709940b14a09814a02ac281810c940b15e42b0470b843e08840a5870b029928060b68eee811f023c0c88389003d130e2618cad194612fc65044c39a8a13142618d3a93ff354465384c51a7d27ee23e843893eb095c0af48b7916e362465b84c51b0122de45b84c3097e32d245bc8b7198121062df884093db15bc2ee49eb84c2194a05dc6390906098405d810493cf093c10f8251050202da427c2e90445171e11a8220838b05e40e242178a120432049c217012507160e281e3109d1446288822087c3171c1f049dd895e199a165c5df0bb60b2c4edc5010d65276627b84a10a3214fa139c2730669272e47f862a93930ee41d24273866e09cc21b49498a3614fa3dac335066612843da40af86b602ba2a8c6c50aa104a636281288a5b17e44a4430d861a14b2299c5f90a6524962b2892484df16dc137437b8af20dea2e5c5790b95169e2be85a68e871aac34c42718e8609c23f3c36502e61f9a4e2c8e9007a00324e1c16f0721230e0e588c290d315a443449c18af606240b149bf9a8216e469349b98d563c524d8c5b91c191ec611287b0935f10ec31649a786b205bc02a48698af621a24d2c9a31c2616e46d749a38b6e16d46d449979c5216dc6d6497b8986384a4bcc5b51a1125be3e48592928716e46c0493383c231fa491c5b91b790bbe17786bc9223007400c88e78426065a472c6ab0c5923760e48f030631233e0b38154919716fc08848c99b7a16dc72a48c7918e36c42da8dc2918f16dc2dc8e38918b2ec42da8bbc91830ee40e08922917b0ecc2ef48b78982361245ac9e90c5521f643e86030c02375a458cd0f0c02222a451c6bd0d311dde39481548d77148c35d42438eee192a0e4c1c904851b3636688a2915f199431547518ea21d22456ce390bfe38da451c7a5141a05f424d81630296081417388ed063121a64d3817f0296) (ReplayFast.packedGroup 6 0x20861d880310f21207e264897090370a8435082eb0445205617d830703e1204e2ed89730bbd1ffe1d8855d066d1ed6251836c8f431c5c74287cc8aaf155c485444f889e26822d2c2150b4a1f421c1c3831e2d1e4628f811e851324c414480a48c4318843a4478f85760b8418c43158c060c522a9c6030aa51e36476825d046e0bb405b47778c02251c4d4477182ae39c40d3476788120db2385cd8b02e6345a369c4310c590ef63c583bc8917149424546cb8a4a02da364c76702790ba6174811e8d8733c467b84bf1a19144e22a82728147136c79f80a3101d0be628d85128593160417c89770a360db2024c0cb06d2012400b404d8196029402682c91411045e08b80b88d8302ec241870101ea10e2265c1c102790dee2bc8f351cf2120426e837b0a3617a44bb84cb06d9198e06580b8830b06040c283188c3b101c1bf83328bd310d43ff84388b9322c4301888a860b0c1413f8a088b3b12842454553897e3ab22a7c5fd0f9a1dac3b88e851d2e1e4c2f08325073e103a139c2730869153677081528007000c385444f8006113a139c00304e5152600187b48a8f000c52a4541800628b229fc00313b10bb600182ec8a5f000c46e43d580060f5227ac00310d1076600181d883ab000c0ea44df8006235215ec00305790046001801089bb000c2974497800615320bac00302e90fb60018f2e871f000c2a3436d800614fa18cc00306310d162208e9a8657000c2ad83510a3625dc21a878d0bd10c4e2ad826502c619442ce82870c3a12ac3364311848e118c354430f86de0efc4ce83328603000c1f4853f0a020c02184c3c51e810c062ed85e3034708443e8419d83a20854288413180060dd4240834b069e156c09883351cf2161c2038447129106562dd888e8263156c1a28332825f0f142de85da825b12fc1d2412b88ae08fc3164051896a014206bc56b1371035676a884a815f0704369898480bb0f7c19540518772219a020cecf102100fe2de85e280770a2c24b403981a60102004c1cb1435001e2be88ca800b0a9c1114003800600ec1a985c9140d000e0d18039005e000c5308009000a001a004c1a3007200bc0018a61000200ec18783130d9600fa002c03b0346198c27a8a9306b62a42001c791000200ec0288663000e0014095812f016e198c0d18039005e15041878549062606540ce85790ad23c2c270800304363aea003c03b007200bc2a08131025604b42a4812f000e002440a881701ae035440f86c91035014601d8039005e1504098812b025a1524097805100ba001c0048815102e035c06a881f10360a9c27080af0d962a02057c03b06b602ba02ec31303460c3c000805d0d96065202ec0050075014601d816d0626068c1878001026600fe0ca8005825604b4097803f000a215c069885a807f04c4095812d061100ee01c80250626068c187803f00021b2c0ca803b026204ac096805100ba0c045118a93150201dc0b683099046034c414430180ba0c3c18483130602198c188809913790c46028803f00ee04ac09780b7048e198c02e86cb03460c441b6812982da04a2188c663062104a679b815480bb00fc02886cb034600e4017812b025e29845098a5f00ee05b405b800d048e1b9c3bb4051807200bc028878f147501463c7803b148e198c028403f8076153c2a0812b025e01744fe803f0172122c27a812f025602dc26e8541007200bc2a48003025200cc27141298072170c409405d825e04ac05b8663007200bc2a085490066137c26e8002807704bc095803b00b902be36584f514fd017602e81a315390176095812f0f421b0400086c30672153c2a9833f00aa1dd40b68ee302ae04a4057805d071e13d4413405d826204ac424805d117502be3c780af149504a6360878f007e0ce42a78541091602bc2a783390a8200fc245833f0eea3b8c0ab81dd0d821e3c00080390aa613d41c7812900660fb2360c03f067220842a78541025604bc3604821867200e42df8a0709ea204e2a781310aa604bc2e480170b3e0e323c8c039005e29ba3c7c02b00711b0e01f83390a9e1504095812f083a1b0624580b8840705b409d40398072000c095812f09ba02da028c099149500e6028802d007102be36584f5147e02bc5214039840600e226ec21b0d850fe60e0893c83d7070424b403b848e02da01cc051004e0c4c18480390d96076a01cc3130602068c0f5805100620eb41d780391496026451d40398072289c04c8a12807304c4095812d00760fe426e891b0072220226ec05d00c222fa028c1a3096a153c2a0812b0a920c4c180812f00a2080c26f84dd1e7e203c0148023048e098405c81eb0916118c40986c108761e443c78abd14b228d441087811cde24ea410c5b9096a20823c7c43b096a153c0988549025e20945588601085e1e3c73786cb047e055453e846102da1fdc4fb4825896a20945138a0f0c0210bc76c893a904b12d44158601104a10ba415c5b9149609140e088278d962a12412c5b91d911e46189830103d62a645518a41151e286430085b9085e1e4476b882190ce0e9c1ec803a90272b945558aef152a2924300893b0e521e54217843b0d811e8623180b88bb31b5c3a74127824e3bc22ebc56d0bc517461d98e9a8b9304c409780188a2f170c0d9899489eb04b40978455014d0fc61e280fc875305b40a943478b76))) (q (q (ReplayFast.packedGroup 6 0x8fc3394181830222fa3cbc5ff0b6e28ba212c3df07dd0e7e3b48797081e17f4212839f0bd5297e31f884a94bb071c0dc4a5b8b6a397a439c1dd034d1fc60e087f080cb0ee443989848073070403b893d03c21c5c38e86ef0dda00e40324a599dc63b5451347fb84ba1fea52ac2251ce51fee2ad816484f309e413f821e8123104c04840c9844a1fec0644a2f9d8a24ea50cc29d04a60c622d4c6570bf216a250ac5810d71240e481821f049e0c624e5c9d1063208c44e3c251043d11d60c8831886e30dc423a427b850a09ea4adc2fd033d23762db85b91bd9234e2b78d2c915f316c6d081e11add1b56263836c895718a431684ab13d11b3e32b86d50d510a361ae81710f5e0a322a4c16d106d101e20386cf0a9101ce03989c68d9f148436748ab9736070461d42c989ee229c164489b82e604ea2a7c4410a9d21ee50a8816909f0964427445b88b6272a40ec5f911351e7e1ac895a8f0704cc50c473789321e7a18ac5b50629144628889008d730dd443d467388be22aa11ec6970479075e2ba81d68c5709fc40e461d8bfa23722e3c5670c3904be2b6812e8b631024517452f847e18aa28ac2950b8d13e62b288ae89df13e4469449589f61e0a200c57b0e6d0bbe29582ee85b7071429742d58bf21aa427286570b1e139c2998593080213bc16d849506821dcc28a86730d71075e15783d303ae021416a85a5142e14462888f41051e08042d285b094a7097405e481190220a3a527c21f014202da451c81b114526ae0168019004e279247ac5791355105e20b80908833106447a4a4d86b205bc2dc82f6948f291c59a420f8d5e083a247c4410ef10dae247836a949733142348cc69493125c21c4a4782da3102521c4d506d9239676283f48a3f147c17180f5023d225e291889680230b84008481d841a3c6a40cc2110bed205e11f88e48f531ea440e881700c620621a4c57d08fe0d224a6c94d0605149e13087010afa149c2b04239846608e418c4a418c72120c1308105147f028405e4a3d80e208fc10f80b3147708fc22b80aa946b170426b83b088e30f142b68f2107e10fa61f483e506da12ac23842a385460c62516c7691daa1d8c7378a2782aa211e33c813a902316fc00485a5108d1b460f086d1102107b610382e702b207b2510c58102c126ae1b989aa83471aac2b8833301ae068c2ed432d8d560cb24adc33d09e23a1451048cd81960062375c6eb1d2e011419280fb12b51e7e1368445119a1e7a270c3b100621382511c2e9017114de27684950a6e1e2c04b4a1b82da05bc5b34a1994321c2c5ad4a1982da05bc5c64a139a42349c2208d1a941f09740b24a078a461d0a501c5c107610f9e1f3836f069527f61df836c91cb15ac47249f782de20da327c4ab074227a410f4079844601e432749f38c061dca3a1c5bb0e850d461d8853f06a1059610f816504450c3e1f2830e8f1f110432d46bb81660292172c6510c9a0b9435d416594720594476878e93b3159c28949d1846e240a084c1090149271623d844d06d9014e2fc805309c90af62ba823b057a087a4dec5710a251b4e34886d293730ecc06b447988f2121c1b6461f8ab6194430f821e905b0d6441689209357159c1a7834d0c3a159c2a4499d8ae2114c19a40878196021a4ccc0cb016d262e11d800292ef128c21a45538b6a154a3a5ca9b019618243a586cb11720cd24b2c13b044a041243dc96510f60d324bac23f020925ce2818460929308fc10f492b847e246e110821f0516244e1238126921708ec16a43cb8a32138a01fc3cb007d23fe47f866691f30d644d448f58826177a477c8dd1cb217fc72b48dd8c06180473548d991b238143018df091b317ec2fe8df48d2f093c526460984a61a5c2bf825f0c12088c3c7816491ab15f434ac47f0a3710e421a835112ee146c27b88a706d9149e2be83510ca6149c172869481df0afc07782168f730c642ad81d50f720532469c51b080e0db2257c4af0cd1152629085488b97159c2e589990cc20bcc25084ff0a4218741b648d18ad23c2215ec2df029a052c13c82bc919f15d436648bf83ca057a45dc3d3020d22c61ef833c90f7148443d4471886e10d4263847106d922ae2b8862d044203ac05642f78bf2195c17b41a78382069a447c21b13291bee2da86fa9117096414e821c839307240a5814d041a0c62443c58102c5220e32b84e7147a164a41ec35d107a23a2440c3b911a521ee1998335080e151a294c529017112461ac849090e3120c39c4869848e233a431cce1004e2eba42dc85b06b226aa42dc91319c9215e0b3884b81960e3600e8017082e0e32424c4d70d1520ee419855890730d940b9813b12d2164a35bc55b0d6d20de495813a90673a0c38f833f105b118c4e883228d0b0f7c342482b838214d22a8c35b02da262a24fc36502e6262a248c7290e423a0c373871f0f560cf419f800d001e0c8419185930b22143c24f84ed0aa109d60b986e31d6e2712064c7c106521ca430680c8833705cc1ae813b0e2e3a1437287af067e003c00685910b26124413a80c503361c0e44387029053156474189751d59209e4e986a88627120c189863886571204195461580a61852412c2c5014d208e2ac835d12991e360a9806100190cae19584388e97032c2ad878d1ce51b0636088a901750b0612e874a81d70b0428480eb0219) (ReplayFast.packedGroup 6 0x5b479c44ef990e38ec1ef8e1e89d314643da44b99dc2055225bccbb094b02646c3449f88e60db223bc33b0a6e10ba23ac1c10da111362208614887f072c288427d8c9609f432942cd8b7a175a10bc2cd042d105620a83f0887b15b416543ed88120fb2165c5bd059510ce147885f119e13d4254839487ff12044b643fb895225da1f5c4c712e10fa622682b706da0d9c21c43e588aa10ca121c57d07d2090a1cbc39708de0f944e282b7086d0e5e23d846f072e0fac2af893f08f611bc1cb89c5056e1ffa1f5c30f056e0ec21e1c5710c4e13ec33b433586de0cd21e0c28312610ef61c0836c87770e5c2268a350ece0cca1cbc3c313f90d0e2de8309078a0c3c29f83b106860fc21b3c5190a420ec21b0c3cd070203f21afc3b306290ca60e5890085a715b428942ad86da125c4fd4127819628ea089c5b903c21dc449d81270fa60ab439482d31d4e1914286811285cf0dd44a280a112210b262c08435059210e2161cee30bb10ae604c8cc2856f133c36a427987920f041b642138c0217aa0bdc17902f60c620fec325129e1d941128e7f11f608820f6c20705ce07b401581f283f70cac2408f351e1614c42f4414188d21f3208ac5f911dd03c614a82c3037103ae13c847481ab17ec2ff8c208193078c14a831880e701cc2ad855d13e22f0a054c4a50c99025e2dc8ef080e701cc2b586750b0a1e7413f407d9daa3b8c0b7807b908e0fd2039c56b0cea01cc0b780970cea01cc0b7817302ce005435b827f00f61fec58b407b8ada01ec22080a900fa1c7c3ec80c586a624b2054c7fb17a501f63ef856d0ad601f4272407b8ff62f1a039c0150d6e15b42b5867504fe01cc03d80a917e2110406581fd044a03241f540a9818a02a438f87d901930d4c03640c58ff615b42fe8bc7018a15b404c8bac818b00bc018802917aa2f9c5cb85b9104d02a62ad871d0f921fa409d86790d9d01ee03980150d6e15ac03d80978ff62f4203dc27f0ada15ac03d8247106e01f611280cb03f901ee2b58223133203c404c8bb880e715ac33a807314c2308459283650ff62f4403d865f0cba01f4123821f044a04ec24f87170dca39bc3d7800d001e01d42c883ff018a1c0c0fd407d86ca1f041c888370e520ac4373822b0c42003a039c6750ada02a45f886570426005435b856b0b0a09fc099855b0ff606645e380c900f60d4c1a7886f08ee01ca03dc3290b26091c3e580d5043d01ce2b6843f087a09fc50f8a1d0bfa15ac33a855b069a23dc1b3807b10fe01cc112860f0442245415f85090d66203c10b40738ff62f1c2a488df048e027405b814105ea01ca03dc07b0e1a1794475878b10121d6404b88fd0ba613bc48a890d0972045203dc07d00f6245415b85d511ad032632b8585019221bc23b890508c213a42a284ff0a0614041cb88fd10fe245447b807d07f60ef438640a9802a1adc2b6856b0cea161413f81330ab611043fd81990152195c44c89ef019221bc23b890508c213a42a284ff09ee140c280839711fa243443f891511ee01f415c835f06c21c343d9878b096e0eea064c34f10aa2774453890481531f3c5e940158d6e15b42b5867504fe1b1443b8c110cae005458f80c911c1005647c801500db24b42ad834d119a01b412540159822195c2c2835313ba164c3e487cb0e3e3b541918879027610ec00a82250c1e02a448a80eb044123e60b788e18ff62f2a43cc13b044a07f2054c5930f963b5409d8225019602a2064c365019220e23e3c6570f8e164a435c7730bd63adc7718a26905f17fc2da85ea8f9f2fc46108b2706ca03243e7479d84c21e72413c16f03c23b0a35bc32b04fd183644d882f122d0ad622082b484ff1fec073c0e704fe19d42b6856b17a218345e58bc9178e0d6435b8bd30cae1f1c43585928f8f1f243e3871f0f7a209c191486b8b0a059c0b987ed94be2c5a35bc56b0b0a094c31f866d04c21ada306cbc9178e1f943b18e850c1a2f1c5e48359088216140998b1703320bc40b9889911c209845e9460d86b2032c19f88f908c61fb45e940e781ce2fea143c0cb1411039e33a827f07ea1ca4741871f01ce20b414340e78cea09fc073860d0d8b15b45f4460d8cea09fc4fb82250d8a11a430646c587ea27dc1128a610e4e1ef4354860d8ada04145f840e787ea1c843d58eb70e521c7c771816f0ad60d644d3813b064616442c986c50c1a28c460780e7083e17aa13fc27f0ceb158c60a427f84fe2f3a1fbc16714bd09fe1fb827e8ca308c418c43f7848e087c0b7822502761c5c5fd87af1d0a156c1ac89210b26118c32a86750ca23072143c56d17d909fe123827e8283087c112816f005e3cfc5ea8bf30b6e050213fc16f0ada087c112813b0e2e39bc0a9827f175a00bc014895884ff087c112813b0e361efc38b87e30f5e3a1475b8be5143e287453086050b0a02645f4819b0c7e2c6c1438a9b0d6e118c16a8bf0842715b458d41fd8ab621e2073c7690eea0d6419e833f09760e74191850f07ee07f4276848d10d501ae06588cd003a084c035819705fa09fc07380a490f302ac05288a712e50e361238390859f29643ba4287859e19b4143838c8f3b1e74167887884d709ac41e4a7b925a2334473c25111cd29e621d865a94e705bc1ac8a2d064529c60b78a6f94b228b4536c7751059299e11c890294c315ac2b68bee8ce7)) (q (ReplayFast.packedGroup 6 0x17fc68443f7945e197c03e4051997633bc4a48cf503f6329c07385eb043e088c112828b0cbe01446658a2f00f907ee2fc85ff1a19039e2da85b919a101f65db8021186501464bc8ed50dae04ec0a881ab1995005628382470aaa005466e8cd7193a32c40288cd50c020fdc64e8cd702de091c67785031985014600a8cb1193a155466b816f19ba141c123805100fa336c0fd8cd307ea1c843d589bb06a60d7453d8b4080fb3c2c302886080a3327466b816f19ba091c6778cc30b720d1c35b8cda802b1554283801500a232ac65f8d010b5234040b7824719de333c2dc83471a1617f437b4051802a15542838cef00a201f42d08611197a32e422082a70442009411280e71751184602885a1010f021c2d4c24707ef0a9c110839f844a27da043ccff0882170c12382a71e160884012822500e60ee4192894f0ec606ec737898f037101f6300824719de0d1c03e8cbd195e021c65c84410b721c1c4cf881c80fb091c1fb807d02de1804281839e80fb05bc300824700fa140e2dc86f680fb091c03e43f78c02091c6648cff0b7228bc2208c310e660ee434e4051848e32940288c9b0daa32a422082a7044200941128ba701cf14b41dc840280a3326430085b9145e1be42ac8c270f7e3a9c2dd83471952110432b85a90042184435a8ba70d46014434c40158aaa141c1238015195632fc67c8d0102de05543948e830e3e20b428d8cea802b15542838cef0a060d1c3118015196e32e478581fb004a00ac65980e718520ee434240158a0e15546778503068e188c7858247054e08840128225002a0ee41fb89f719e50fde1538221044a141c2aa824703f627dc1538221044a091c6728551106e0fdc5a3465f87722622311c503048e188c65b8cbd195e32e42fc85b90ab220747538463087210d425a843b0c8a162c38383d9112a32ca311c5bb048e197c31187030b721b3c2fc8cff19d20d641fa88330e511c0e6648ccd198a05bc1ac87c68d9f178473783f519f9197e32f8cf3198e33dc0b785b90d6f17e437b407d9992333403e816f0f961fac367469382de21aa03ec07d1991188e6798cc719c6293467b45a19e16170c15382210c46223a281cca3194a091c64c8503193600940158ba7184e0ee428d8685193d140e1a38ca90a0616e4517881d1d56309c2318ed7004210e40288ba6810f18046598cbd195e11a422082b50b4216e42a7873306a62cf461483b9010e2ea21cfc41d198a292c66685a1073e1e3c59f8ee306a61c340aa465d86a61c32288c5630b762812283cd070d2633bc2838c99196232cc2aa8cb906b2144465b82b5129232f2288ccb3196232e41ac8005043e32bc11285b9068e32f432b82f71072059c52f8b3c8a0f33bc28385550a22180432e870319ad19763008005043e089432e89490d6e16e42f587771daa0d4c42d813b0e1b059c496465d99ca331475f85b90e2914463008c9d194a327c23485108a0f33bc2aa850719ae32742dd83470ac2336c2fc865d000a330a32ec16f0b721edc413827f004230b2283ccef0aaa141c1a385bb000a158410f8223044a0a2c35b85b90e1a338c679865d19ed1c3638685f919d233fc1ac8ebf10661c72386c5eb1d023b540f08ebf027a30c40e0802104fd1ade6648cc5199a19760b783590ab9141e6528c9f0b760d1c2b085030cba16e4283403b843e088c112803a8d2733bc2aa86930d6e32ac65f8d01000a087c66782250b723afc75b8773068e17f468546b799de1adc65c8cb10c02001410f8caf044a16e437c87bf068e14b465e46b78c0233bc35b8cd7193a1c0e0b78005198616e4369c8270f6e30b40108bac8d6f33bc35b8601000a087c11286d319951ade35b8ca48dab15ac78546b78c02001410f8c9b044a16e437c87bf068e14b465446938d26146c67c46938aaa1a4a34ec021176917562ea821e8d2716ec349865f196d1a4e1a38cef0d2616ec34e85f9000a087c11286b70da716e4362c7731d6e3afc67e46b78a36331a34ec65f19ed1a4e2dd8ca30cbf0cac2b0465d800a326a32cc16d0ded194e11285488c9b02dc40080bc8c970d743bb46279e26299a310c57f14150af615e87988c2b05b42f586f71daa091c32c889a8c1f12243ce85268bcb17944d442d582761c5c38d8eb71d0a1ebc3f187bf05a917a6234835d122e179634e89ba839308ec44581c8809f15c411f84bd08be02b415f804f066d176646d80cb15360bd423183190f1e064406245d78116064400b45d5844a3afa2e9c8cd125a239c54d8999090a01aa2d0c35b056916460b685e10ee639bc75b851d82aa0c4e33c820284cb15fc31c8265062610e432985610a3a1a4c4f0455d937625a409d401182fa1e1c008815e8a7f15ec507408f88e60ab44e580cb011d14de123894888f7156c289433588fe11ec237857108a60f0c19a836c84e309c43e0451b8902146a298c57108a619dc4b1862d0a321b4c27d84e28a4309744d0418d84820632288c3591302196c3c785b5087632a440b8cac8a1b11a440e450986b215ac6548cad0bf616d42ac871f0a121f64651450986b216d42b58ca90bf620ea283c56b195221642ac83590a0e20cc65145078ab21c7c3f243fd88c625321dec4c907f90e161c283bc8a0732ac2fc8ca88a030a9c38044ad82aa0d642d04019895a12a400c404f8a0e013c08644ff80ee) (ReplayFast.packedGroup 6 0x26c30881b5194629a45358cfb19e616d40038ce3076a232c1b5400799e6001c1f143dd8cca0f0e380826105c9026e00a8ca7078611e404d8cf4876b21442c5898107260ed41db848d07ba1d6a04dc09b19f911e634a8cf487c70dac34943c3810e0f0c1f143e5844a247c28243e399ea33bc07383e31a1217ec68243e38bc239ec32f8e6f1cfe332c3a7807c87870054043825a86d733ec2fd8cf684b712f411f8949124a096c5194087810e3362185c60f0912098430f8526810f155400a8229194e33bc18586d5010d0c2e677897506160d3408282250d89021e0438004869b16e4665430b8bfa3412149c479153508a60da8cf48153041413080a913d5089e40b8a2d109906d65208014813705bc5378ce6802b33bc00a809b197e089c65c8229196e0dac66081b5116e16d44178ed5009e32f41498637196618c42864293997232fc65e865719322cf40cc81730b9e226a114c227002a0c741984227813632fc00a8cef044e32dc1f18cc1116e16d447a8cb306061e5414942278136005465f8cef0aaa33041138cb30bfe16d42b3898d08aa0cdc1a983b3129a3ad423184b507c9089e00a83731319026e677836b0136343c2da8cab14ee29d400a804f1a1617ec1148d010bc239bc1988cf9044e2d3431b863107e9089e2fd85eb1daa1784737830b1136196449e82d7044d0cc61ff8330845333bc4ec8cf90452138c5a642298bf616d453b8a7502da17ac32c89271daa0b5c09d8139044f08a411381f90f45026e1b5809b083a06d43008ca7002a33bc1e1804f069a14ec2e985b5105e12fc2f08ee30fc614cc2f286010b6a107437b8631848e17a64cc8a9b0a4a128c24545e58b6a059c0b78ce508d203144a6453383322d0c5a5869d168e11a40b786310a65174e5a78d0d19da340c0b785e50b530d4c292ca7b0a4914ee300800102da066429d8d0d19da17a4681434d994e0f0c677801506d6026c20e81b5069a013c2d4882f097e3b542e9863786ea16822e9c19916962d1c32b816f0276173e486822511fd16a65a783750ba50d3665383c3002a0dac04d804f000206640b6841d036a1804677834d0a7716d441784bf0cb23b54123863702750d360b680010c0233bc6868d030cae1644073802b004a30e41a688c5082e277403b88348787026c3008ca706d6005467788f5078634242da84bf0df21e4c27182931685138e1af810685271804234894d052610ba1e1c97903f718042c8409b994e00541b5809b078607ec67784e319f633cc67b85b5105e05bc17b8ee306a614ec671815506ba091c5a2852593322a6c292806a8a77174c2c88b4489c7146c198c4550d1610d4239847d09c615142c384fd0662273c1ca43c3802a0dac653809b0ae215842d983c30b921a4c6794249870e24b204dccef0a7616d42ff88f513b2338c4178ed50ab23a9c2f08e850ace026c5a2838711761fe44968bb3185e059c3db85a8813729ac534816d124e196449e813b05ae09240fc82b101361d4a2d4c02b198d14ee2b3851319f514de0b886f68787114c4b1867707860f2a1cfc247073d101e4e1834f848e00ea1a6c56d01fa0d3c203834c88ef16a4002438d871a00ea233c16d0f6d0dae18e8014866b0cd44b1431d8ada3b4a00accd9002a341a05ac41d0b9232fc68785b513e63a5c2c88b4d097e156475389c917761be43c980251a1e16d425f89c914ee29d420e85c9199e02d432288671a160f741ed84770fb10c5e2c88b4c802b005465d42bf8b6a11a41818795057d01460128316802b329c00a8051083a1724677853b063a0dac18985b519ca05bc4f98eb708cb3afc11285ce86d7340c676816f06b211a415a80550a6e343218eccef1a12031e25f841d0b9216d418985591d4e27240638025175d0c4e2da86f90f2612fc23482bf8eee10bc18e8314818f10742e485b50ab23a9c37c879313e63a5c25f8585018e0c4c15f8469081e341215fca6514c6331467488670c8a103c3ec83b5076e119c232884306d5031e20e85c90b6a164406380b5929212f411f82df05560afc05a40c78b6a156475386f90f2612fc5a18b3f08d21ddc06388668a77329c00a8051083a1724677853b0d6e16d425f85591d4e27244f98e970b420d4c3ec8759119600945dc4759905e1b5c77187588b4316841a647598b6a12fc2ac8ea713921c563498cc9176a1d3c381c021186118de112821d05161a3c318c6310c6e243443789068d6f33bc4bc8d030bd6156476a86b719a200945de86cf8772217235bc82710a61a1661c8021177914ee677853b1a110c4e2da89f31d6e0c4a29dc41d0b9214ea2d0c3d90aa514ee2da89f31d6e154c1ec82f316920c4e18986588a0f25e467743178196279446640519a0e00546778051062e330465b85ff0b6a197c0128ba8862f014418b8cf5002a329c30885068a1305bc5da4507848e33bc28d85070b6a340c2d08ced0e520d642d145078a361b3c12385e10cb239bc34e86b70a8614ec2718934862f014400a8cef0d0a0c5c6518cf30a0e33ea18bc50919de146c3678979062d1b3e46581fa8d6f215c0aa4317862e197c012827e8d3b0fd45a3450999de329418b85090a36327a342c61100a1188e0dd81b88c23158c18b45d5844a28422d0c3f51a05141e4178ed50ba90146677801500a232ec67a824701ce332c1fbc3f70a07))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3404685816f009e252466e8247134e107c25643e399ea18041f18d0687a73a9c322432d99761604673407d865a01f415386fd197501f6677834d194e33bc00380d7065a0f4c73d85e10ee639fc7428eb719961fc423c8cf519ce341c0a0807c87a70cb422441a387a6068a196c0b519de329c67e847719fa0d3466587731d6e0cb2261c6ab102e193c74543f78bc21dcc7378eb700f50cb6413885300f9035e5208d0701ae140c67780d712f20fdc1de80070ab633bc196851319b1121e0ee89d488f7077422fce730f622752196c32d19cd0fde1fb84498892001a1fbc0d7000e0ef4653816f0ab60fdc22f8d0f0bf60f2c685445f81ae329c1de816f0a060fde677897910d5035e00380d707ee02d422f84798afe32ea22fc4490b06157c15380050c263c4c0ae824f037203c40e383188893160465d43f7877a0fdc06b440f890201c21fbc613044a001412389f7194d0ef605a8cfc862f0a9c37e430387b2225438340d79482001c06b830283f707ec139430388f63362040c5b90ab23a0c3b987ab0dc605cc1ae800d0f6e22c404040d7862e02d467780d719fa332c2dc8303065b0d642ac865f1d0622c403e423386b205bc43585930b461f2206bcca7062e02d4003855f0ab633bc1198359077a1aac40b843b0c9e112431482250d9206ec06b832d0822125c1b68a07149109ee1ac816f044d08ce337855b1a0233242dc827b0d56205c21d864f089218a411981fd176a0fdc65c8f130fae07643a180d709a20f521fbc3f70e0507f62dc81c1077207f21fbc5b907be0b0c3ba81130c6a0d0218bc007062e0f8e2be8ce6862f339c0038581197633bc00380b5194e0c5c1f185f91a0d0f8e003855b07c508e62af855b0d56205c21d864f0c520894447895d04460ecc15080d70d4e084411c43e39a0a1aac0954317869a156c18b851307c50c5e1a6831687c7330c66b816f0da50c5e32f8e7b0bc239fc737871484f71dcc75b86ab102e10ec32787330c520ecc112891f01ad07ee40f8361018f111c15640b5800e15ec65d80070aee0fdc13d8cef0af6329c20785c912f20f8c0638d0f19f202d466e84e3062d031e6538979018e33646848cf503f6138c5a440c78aee15e468480c719e90f8e4bc85790aee33ac6768ce3018e0f8c669440f8aee341c207857919ce33bc67a8469054e00141108247044a00ac2a48c3316920f7c1c3870d0971103e2bb8d070af2339c1538cef19b233d42348221005608fc619854f1a090fde00383f704f6156c28985771a0e33bc4bc8cd91a1217fc32f8025176d0f2e095804700e21ac41e543f7800e15ec65d8cef000e09ec653857919ce157c15380050c2600ac1238225115230cc2a48b4907ee118c33143f787be19f43d081dd0c4604f21f1c4e303f62d0a13dc0070aee341c677800707ee329c1f1834d081e332c67a86010eee0d4c1578bb70f6e1c3413d440f88be001a1fbc00708f60f8e67780070af215dc2bd83e307ee17246538cd9081e33d405a83131a11103e6598ceb19da031c67143f799b215dc683857b19760d346658d0907ee20bc12382c31292103c61943e3800e0f8c6538cef0af611e465d85771a0e0d346658cf518661804226447999de0d342bb845f1996341c67a86010eee09ec3b9835300423adc5db870d1309117e2bc8ce687cb17e451743e399de001c1f28cd9069a15dc2bd83e31976332c6838c331a0a0b0c2fc85ea889b0b0c2f543e599de001c1f28cd9081f00841a685771a0e34145db85f90cbd0f9666c8cef000e0d341f1c3bd0aee157c40b86ab08761124156853d0bde228c35384b50ba10c0e68385f91a090a7622b881684f715ec14e8cba833f09ec0cf42838cd2264c141821e84ab095418143dd8cae05cc2c9418383ca060a0dbc5bb054e001478981b704410f0e12f800484cb120c1324229899211420dbc8ed036e05841c781b8836f078c28b86af0631039e40a82ed133102a61ef880a800f283c0038cba802b0d642dc833d09e21dbc21d8ed70e2610da003c229000e0054073856d0ac206dc18e81050e0202a415d8a50836f06dc380436b88be19cc1e98f4085cb091c32942e392be1f32114c229000e005418e80e70162329c08f85670ac216cc082870104c20aec15582e313320a762c88b48823f180c2fe8d0c81cf013c003408785ca088a003c0e7010e001c00a8cef023e327466f8cd70b6a05bc4f98eb712c9047e00a80e7000e021c677811f194e0a742da84bf0c061c04054828b0d6a1a3a14ecd031a1a1104082860f044a1624676411f92ea0052073c087000e005467780e719be180c2da8c9d06d616445a0870104c20a744cc8a9b090e00ac08f436b99be180c2da85911682041438080cb05760bd415540e7810e001c073801484b712fc19d40e786d6039c67783dd0ac616fc502825b0b6a041438082bb13e63adc1f285f11431096e6768d0d0882094c08282610bb208942b98b4e81cf33bc073841d036a0f0c512825b0d8611042fe87330ab210a41cd87088787096c07383e30c06039c08283c3044a19542268d0487c733b468683b58bfa0cea1b5c41d19de130c65685b50c0606d464f833b07ba32a219dc5590e3e1e543ec8ead0676103a003c007002a290466a41b584c212242d3859b0a4d05460b68a2d0ea9026e0a8813a800f021c00a862f19de) (ReplayFast.packedGroup 6 0x385a00cc027005a00640498031194d006600c84d70b82206c06888a9086e10e436084e28033024c00c83670062328a049c02d004e00c400c8093044e0a1c67a82b5109230b215ac4d70b820e640f082b5175a10e421b83c508c60e5c2508863146a0fa41ec85c70a12153215ac4d70b820f8c21c8437094233641e28a3507d2171c67e4287844e024c00c838b09ae10e421b852708e611f42b683ba844f00c40498019044e06841438cf509ae10e421b853b05ca118c21d83d90ef20d043b787750de23b8c1d68b29056a30c21d6c1e1127601a4123810f149d089e143809300320e2c26b8033087210dc29d843b044e29cc15a8cc8871700cc663428780620a1a15ac4730a190a1e0498019050e0ad426b8e7919cd0ad615a8c2e85cb1ce451a847308fa09e215acce30aba2eca143c59300661124663422780662cfa00cc0270062006428e8ca6841f17f422641a5901e0b9479f4019805a00c400c851d176d006601880330a3a00642cd8c3307c633f200cc51d1866147400c8ccb01da12cc5a440ed838205b4363890e803300cc01885a3038215cc28e801901da30b4618835902de201c1138c3481db070419c814f03c20f8c66b81a501da216c27f8b4681db3404143852519fe0d4c15a40198a3a30cc2d181e10ae60ce428e841d0b82158c36c80191a0e11a433e854d048e059c0b6848b169100662e085550b4607840e085730a3a10741ec8cd913a20e2c1d8820f01da133400c8b4906b613fa00cc287139e0064230438b99b217041d983c9075a206c4e5838b10062d221c5c9d1021a0a1c4e78191071611822d1c0310b3714746654593806633122b9c51d006215cc01985898062332a202c405140115ce6738c33176e15761f1851119f9149e0198cc28a3b10741b3450388c6043c33144518876205c509439f8dea3a021b3c0930132351a13dc7290e761d3a03dc71d0e5201ea049c027005a024a10dc71d0e521472049c0330126086c1b3839f04f62e5c04c8849173509ee13d8339029e0264228856d1da6160c3608c7e88a307040a78c59115e182a1cfcc4501322124625436784f60ce41cf8367013209fc2cd4367873e15b41cf809306ce0f8c13d80390132140c0e0833901a23b4c22886c11c91140e424858888a3053c281855c873f0d9c049821b17da0f8c6fb436786ce0e7c04c884917b50e7e1b3856d04f6024c1b3809901a23b4c1cf86c11b790e7e19c839f0a06286c6dd8dc10b1201dc1ae80550252164c006439f829e140c6dd89d1019617a41cf8a0886cf086c6d04093843602640498c5b0ace0d9c63f40938132024c29384510ace15cc2cdc513181915ce01c8367170911460f0821b01a215cc58d8be909ae22a439c858d13a211440868a4f0d760894500457380722dca293c099043636842b383671b79024e04c84b30436024c6f744b3878a041a10dc0330a4e12cc13d80990436166c29d8c7d18962e6c42985730e2e0a34641459b96622cac5998b130b1a05bc1ac81c101e710ec07945938dce18cc4b7458997062c7c1f18b648a4f149c2a4c5770aa9149e10d827b0966026406885270a7631fa293c5c116622cac58984d711521ce42c68451038218fc156881b008e293c231843b0506272c123865b0bea1cc41c8421b84f612cc04c80d1043615243608b1f16ca0704293421b84f6034410d854982da0d6c52c87750ed20cf4191832107b210ec1d98a03099a274441280ed018202b400782250dca1c5c101453b8e721634231843b0c31086e259809901a227442e08b8509ae22a439c858d08a2206c08687d704361a82259c033013212cc29d854910e215ce63f81e10a2e302c0e081a48a9314ec259809904f6053c2a48339029e03442b98c7d115618c44e14573867207842b9816f07c60d6403a8c110e42089c3d589bb181d15ce0a78c0b038215764e880cb0bd2282412382250e4624ea2a5cc7d10a62e6a29dc4b3013214bc13d814f0a76152639c858d08c610ec2d4865a8a7703446e08dbb02de0d6414389d1019636fc299ca09044a1572259c4b30a5f098409087008a4f07840d24245848a0d3c49441a5820a1c04112828b027a3b340d2450d8aaa135c22885c108fa0ab413c8389041e2332245ca9b13320e2c24544b38b8212cc28680990b821554068855b13a230340e080cb05ea28244e58225032204f4024892d0e3a0d4c38f83210b2a22f2049c4d70b82024c21c450d813217046de84d70e72206c3eb86990d5a023a259c4d70e72024e228881b011d006e049801a87170e2c2a589ab003612cc049c0930b5d09ee04c827a841f156c04985df041e1a9a143c9d1047e0a1a256c5771c4d007e45c801e84f709ec256850d0af200b401380331c92145e6068dbd07c631fa286ce17095b12b413d45038ab60d9a256c4d7087210dc2e08027103600b406888a9089212b42bb84e38fae1a844f1821b949e086c35d436789ae10e421b84a10b820f141b383ba895b053c01686c10b05112626b8e78880b089448d427b8aaa09ec202802d0a36112423cc0331b79112663f83e3004e3032202c27b005a009c0198c6917f636b41f1c1c1080909ee70f851b1c9101560b7835d0c1a19e402a407d81ae02d4003807d07c633d43008ca704f6107e23c8d0684f717f420f8cfd1a0a2524321827b0a5e336220fc5fd0c02)) (q (ReplayFast.packedGroup 6 0x92c4964075925a21a454d4013818201d400c801300fa203c79f80a3044a091c06180d313ee31f2069c019002601f4154870100ea03040618019002601f44078f3f044a00bc2dd8745111e1aac643816f02763adc1cb877281870064009807d101e3cfc1238225014600bc4fb80c31b7607840178dbb1e7e091c3b881c10046302a061c013003201f41548701003201f479f8247101e08944fb802f1cba18046e285b9145d030603a8019002601f479f8247101e089406089f718e503060178f3f048e203c11289f71b6624ec3908eb7004604f40e08c04811f25ac44b874280eb01d40478019002601f405180c118fe0064009807d0552023c3808019002601f40178745191e3cfc123880f044a069441b87770cba2cd2060c075011e14446344097828218044a3408f8cde004c00c807d1e7e091c04780c1014600bc04b8dbc81830f7c089409787be006403e8f3f048e0aa433781130e0200bc79f82a9012e0f7c12380c11b42030c25c816702da09245b440c1805e0304061c4691b9d03062a78dcc812f16ec35586db1329023e00c801300fa3cfc40780a3055200bc28887010b76091c44786ab011e248c6d58e1b07ca3862047cdad0b7224ec77182131c4d01d600c801300fa028c00c8c7500b200647198019002601f479f802f0552203c11282471b6a24ec39487271d061ef43808259139638fc2f8860108d226a431e8353106e1954397405980321444706401380b2004c1cf8075053a05b41038a41191e32343a0820c80eb0164009839f003205b414e820718ee290463c85f90e8a164202ec35305ed01661cf863f053a034400c8a41050622a4114805d0026053c03a8059165e2ce459b81990ffa2ccc2fc8657040e01ec11988a516563a9c59680e110ce11541d98f4080eb0344454808f1669018e2b681fa80bf29cc4e9892080bb004c1cf801900ba017c0b68481086a034473c84d11446030405084b5043e184c123874502aa1ca43738ea7001e0d4c1a583d9074e31d202fcc6302da0a745208c6b18da17e4103838b0b2101760098b35073e034406184a101a20e7c4548013029e319c0b7852514822664331812706a631b4123846318d626ec39686a88027004c1cf8019012e017c069816d040e0f7c1d6807505a601741ef83ad00c6367a02ec35d00b9018e1ef806280eb0f7c0b6820713b23684031c16d059e202a02fc019073e004c04b80d302da03440a788a902a6066410382d302da0ce4178806303c2243c39487211d061eac02f8de5053a29041ae8de9137637aa02fc35b1016228402f8f3880c705b46cd8db306b6124413588a100c601d20a9c16d040e27640a9426d86b620ca0a9c16d1b6a243c39487211d6e379c1ad85d50405034e5c083df075a0344454833903ea2da452085c30c260a9c002888f004a027e10b80de812f004c1cf8019029e054c0cc809f012e05b406888a9045218fc28d8e7909023b7415684d1086a288c12380c10142055411087290d221b9c007835306961dec20586a6812f054c04f809701a508362fc8590840f184c15a800481a7383406888a90656120476e8513086a091c21d8e3b04e2379a04fc15301a2053c5bd8b8d0f0622a4520863f09023b745c8843500e202e44f48b8f013e195c43f80d31149054e103820d06f6025e0b681530e421c9475b8e7f0406089411086130516025c6d6415382a605540f08247000a36b2106c37b1c19081e1bd8b7a80270e7c11480d11152004c245805883ef118c3bf84351d2e260a06fc0df10ea03644594059829e198c02c852508fa0e1202cc339029e198c4cc8a5f08c61494123805880bb017403d41c3832e08b2009c013073e170c06888a9054e001412c82290cc6032c4e5847d09be081c10681b88027004c1cf80d1018739e424080cb00fe1344174407f8902198a009c013073e12840a7868b045213441c28524802700641cf84a10622034445480010032053c06585251332198c12c8a5f006a0d4c2d882471396059c03f8013006e20dc0fb815507221ea41128729056209b406180ab0e3e1bfc21d873f0646070c6ee85b907910c460688da91c1622a40f080750e4e1ef452081271332198c70883111c1d12861cf848b81a222a4047c22901960bd4047866287a705bc17b43bb87a60eea23bcddf020e2dea1cfc099073e31fa202c56b09850e7e202839f0032026471983df075a14046de407b82de01ea202c39f0032026471983df0672101415385c3004a0014123801901a207d44ca821701be1f4c0ee82590372071c4e540df81be034c44443ad83c216e41d6440587be248c6de81e1075b09ec3798ea700d203841d3432f8ada0cba1cfc3ad01320e7c202861a88c315f41a34405813200641cf8c710b7231942888c7d02de053c1138c810c1e320c2fc82f70b220d4c2928b3087930784202439f80320eb404c83c908c200947198dbd0b720784113839f080b05bc202439f83c2392c3078e4d0bf20e7c51744619c1238540b780251b5616e40f08405923601d41128eec879314440128dab079216e42308b7703c21012230c0cb05ea175c4e543c98a2238221ddc5b904f50eb604c8e170a22392423b8516872f18042fe8c92871716e462343678afa0c7215ac247044a20da143c7e70eda1fca113c511129208fc2b583470d5615f425540938132) (ReplayFast.packedGroup 6 0xc64163888e857f071428a8318856b17fc64a425384a6120428d8e79139a22a476e8259053a157c15a88a90172129c26484d106da10d41cc89cb0142184c1108035092a17cc1ea86a6856b136c4e682a91e7e192435042538d820ad2038c43504a601c4225866d0d1209f215ac28905e60ad41668335057d0ad61448399090239e421a84b5087601ec16e833105690b7673c82f309a60b72179c28905e60ba416642f380f60bc62408435087639e425a82d485d3115c038846f0ad6252411f88b485bb01ec24084351cf213dc25a8ead07b20d2c1fd836d06de35ba16ac3031d590b361668d930bfe3652166c5fb0bf2365a15fcd730bfe35c215ac7731d5a3a5c1ec834b06a60c8c6b742898af2146a142c601057d09fe300831284d7111c1f441b7878606da11cc56b079508ce1e2843c841b0f0414441fd850a0c120f6c101109d017e29c805e836b0efc19b415982b207b2064c1e70191066e3e883f083333c4c481407980f210e20c7c51905f105462bb8610825715e40da4125878a0b3208ac62f0229045e2be837081e715ac09540138266004a061c409060102ce12e874a814f04943ab407b8b6a3642031c581141d017e27d8541086d016601780e080ab17f46a9403b9a8e004e00c82390026018c19c803b14e2015402f807b014e16e401d8a7102de290402c8013029e0a740108bef17e20bdc10683530a4a2c6a03dc0a70621017e538816f14820704119807b138616e4376824712fa087c112819b05a6087c1128deb158e2dc414e8a9b03fa37a202ac063047200ec538801300560ce455b805500be029e010827f0a25017e015802117a9015601d816f01462904009802b00b200dc03d8e830dce017c4e8829d045204340538455086a02b44e78463044a01545b589f905aa2db2053c16f029e36946d180a7056a2d7a053c16f00aa0d7416e84630cf6003a01dc0190146290402c8013018603cc08b803b00422fac33a8512807716e401b81c113a20a74114810d02a2115421a80a7059e02cc01d41519bf637e42fc82ce822f0b4c6f240f38186290419c805900260c6c07985b903f60a740108c17183208342fc8b2110d6059c08b40f38032016400980f300423012079c0590032028c5208e3d0636030c19c8013029e00dc0e089d1053a08a431f810d0cce03cc0cc8b7f05e205b4082835b07223a0c47b8633067d03ce18d81170a4a273c0b3835301e5030e00c80a3002600ac135805902a2367c2b680c282a300ac1a7831b1b660ce401b83b913a208a408682e9031e05445b3418f8196273c0c78a0885d3059c52f8a1a847309ac0098385047205bc1c585b904660e7211cc26b00b23922119c1c1071a0b3a0fec46305a9018e179839f00c60164009830b0a36120473c855f086a10ec063823303fa05bc174823900422fb211cc059061639e428d855f0026120421a80c7046605bc17485b9064e08e4010824b183a083460d432782de146c02c830b0026053c0108c1d0472306c2d482f685d316e40fd81c10f6e37fc01d83c70bf209641458dfd064e22420fecdf703fa008460a4233890210d4063843b0a3639e4195830b00563bdc6e28da102de08cc0108bde846737142af83b9064a257411c87630ed208946e687af1daa08842c78139092a179c758406380b2004c0a78a4107ca16e4031816f05d20a740108bfd17fe083417b85a91639018e1f280590026018c0108bf880c701642dc81fb03823774031823316f10f96009802b1b590ad606582b50a490e7e179838b04d601640098e4905d20e760108c0c8717004c015826b1b79031e73c84c909020f9c06342f380260064179802b1b6a0e1400980191c1a0e2c0e08021180d0e2e4e18247043e120451f8434870b09ac00c8e32834716ec0d141178196212c4968543094612a408b8824869f00845ee431180422f9a179c059003238ea174c16f0b72070420387b6859f39ec3b98e7f1d6e1fc215ac3530a650a0e1858d9884db05bc3db426b8026006404c802900f9064e2dc8da0819f064c0674059802600a402c40658b7201920a0c5e11d5a3a14214834081cb109c2168e9a80b3004c01580590ace144c02c81410032004c7198923011203945c28021049330340e0823281cb248c5b2804f1b7e08342a48dc080b3004c015805901ca00640098de701120922119c16d046509262dd85630db22dcc6d08dff053a16e41068dfc80b3004c0158058840f08a41564059840e039402c8013011209240fd821b0497008459142498b76158c5b486d906b604146e7829d1d061c7c6e6839d0419081e07280590032081c5c0821b84da04160b6821a81cb004c01580e480eb1e041a984631cde01d2072c20700b205046f78141003201f471980e51b79026e1238223043e0a2c112809b1d0103962b185bb0b7209245c28e5101ca08346068e53020a24bc1298225139607642a885f11179092640b843b170a05b4516867e84670e441a7859082a70894508872880b3144410380590026054c015829d16f636b471285b9041a12b42aa41538282385a072c5b902da02bc072815284271a6444b869e840f022400941fb83fa26440a941a58b72197a044c0cb05ea272c0c88089002d054e2dc89c90efe1e2475b86d70fe1050600c80e1813201f2069c46306a601d2061c5131b750306179837d119a))) (q (q (ReplayFast.packedGroup 6 0xee401486fb194d0f2e1ad883a8703118c53c428d84ba39cc01888a9016e02842c681ed84ba39cc11188db046207b41554209812234941468d47041217f43008d4d12ea353a104c099194e16e4696832b00462f0a0c4c0cb1382062420082630412005a088c5bd02210a366a38385006234fa087c5770b7a3c1a04ac9471015024604880951a4a043c4de8d4d1a7e29041e38d4f0bf20a344ec85250d1618fc1988381092d0a362dc8029187a044e1ef8828821f0244692809516aa34fc2dc8a411a9e0f1c68b89bd13b235346a585f9051902466a38d25012a34fc04883af005230f4068831b07fa345c4068c3d03c20f7c2dc83cb00d2043c29789991a9e091c1f7811287fb227c30483fc81230e1401180951a7e0ffc68b8b551a4a0c6c19c8bc3005207d461e81ef07be078403b883f101a02421ffc029113e182461e83fd9aa210946a743fb890e3a021f4c3390167097430480cb01662a6c365859c87cf118c07443e58af61552033cefd00cd0246048841706650f2e37886ef0ede1e043fc43c98bfa180c6aa4095806202542b38513075d02561cc8339012a0f241c8803110920eba1e4c3c70c12351c1e280fd06a61ddc6a743c78ff6144a04ac0951a7d0e7e2238a48812b0e7c04a43c1804e19ca1dfc3c50ada0d841358336873f0e7c68b43af870a351a1cfc01900660e466a885b71a490dee1ac837b1301025604a8d3e871b02646774095806202541c2c099194d025669f8031012a34fa11cc29d0471025604a8d3482e3290469c40959a8e345c00c8171005a30f46538d51006626f46928d4d03c20a4404a4171803200b44548d2d187a352c6a8835902e21b0433183fd1a9d05c66a58d2d16aa05c40198491121e34921bdc9d30e0d0a3614685e086ef00bc05a434981320bc2143c3b9050d0cae1dc891880cb0ee42c085b900c90c9e1ba806d0d710bc6196800685ab0ee418a41a9838206a20c7c5eb0f6e1b5c0b3818e85133b8c3f0406580ca21740b3873b031f21cc51041318512355a063c5b51ca901c6038802d00e200a4098851b0af2120421a8439018e063a098c481087210d4063807102620bc416a418f8662063c4f042f1805201c216ac9e1023a0c9a164c5b51c01031e038802b0892031c164801305aa34fa164c4810892031c1648d82818f0b54063840f090210d421d8439096a01c419582f1002600842dc867117850bc62dc848100e210d421d8439096a0b2446a82f10ce20d242fc802117a50d2624082c900e200845e8432b8656004c692432b89020b246b040c7890201c41648435018e0b546b780131a590afe34b8257057d0c462ff8e048513004c68d428385e634fa03dc07b1b05062e0c5814884e30ee437d407185aa01c2121c5ff070901fe1958e4080e30ffc03f827106220a0c647857d08fe254c12184cf00e10a0e1388c3d00fe09c41448283071a17fc6198c4f0b6e17ac36b802704de07045cf428984e20c446484271851209c43608d4e85130ddc144827100fe0d241c68edd1a4a091c3cb437784e201fc14480191aa10d2626c88a8851309c40318d1684e30a2413842b78b7a158c502428389b201fa121c4dd0af211fc4a98435098e090c1a489d706ed09c61c6807f09b20a0c15b837b115209c42db83c90d8216dc6808edd0522244a1bdc28300c61b046c74283871a0a0c15b85ff0b6e113403f84d905060adc2db85ff00fe018c2f586d7197609bc0e08379804e2f3a15bc3110506397c15b831100fe0f8c0138c1e856f018c1888d90850701fc018827180c60a0c6b08dc5115201fc2408e791dba02e421a8247094e10ec1d78271056e0d2c1bc8b688507018c188837b071a0ce470082830b6e1b041c84283850636921c8cd71079237ea1bdc063062201fc1bd838d806601fa1bdc8af1c0217fc6d085b70bd63a04161829109b232c2188c44900ff01fc69f8481059201fc360837b1c7e360c71d801302de39042ff886b065600bc18843858bf239121bbc377056d0cd625785aa865716dc6da43139472221c4ad89de860b348c29b8b50856b0ad464b85fb192501fe16a807e860716fc0e58811001227b410a868080970dd433087f70826012c4f242d58656262a129ce030bf6381a03fc25305aa004c05188a90606004c240851b1dba10d477c8247087609c403f8b5486070ffc69642d58d820b52174c5b90b6a369a16ac305187a0c146478303060a0ba416e825307320ad473d85911dae120473c8435096a10ec27b831109a60e9c16a83d906960fec1b6836f06f22cb2188c8a906620c9a15ac5f905690c16182830305d10c161818253060a0cd41c2802f1cca353c1898310870b0e641984335860a0c4c1298303066a39946a78311862217ac16186931b910c4e2da8e68860b094c1818385071a0dc41828312871b0e640178330870b094c1c282f3066a0c4e18985f9071717ac1618d24870b094c181833506e20c161828247044639e428f8edc86e316e42da8dd0860b0c142fc8a2f0dee05bc6e243059b9a0c141e485ff1cc10cd61cc802f11520c9e2408e79086a278403f818e86270e646aa8d27137e0b0c41743118bf6398c1e48dd6860b28bc37b816f1b8d0c0e1cc837a86030c046ea85f91bad0c062ff85fb1ba50be622b87c485e716d46a842dd8b6a3242129c06304a5093e12782570332) (ReplayFast.packedGroup 6 0x2e1a040c0db01260adc0618c7f0c1202020c3c5fb136902060ca88c71b7a38cc5c28e551ca617fc0408e490af609740c38f1d102a0bb41f38956832b31fc1f2856d032a36f47198b851ca639241ef892301020d7441e85f9088606ec4dc8e508187030c15bc0db012631fc0d68033062e15b430480c704ba39cc111828108be1c5c38e8eb71d0a3a9c3b987f911590a0612e80c90502193206dc0db07d2024a12bc7770c8107ce04c8ccb0b6e34220f1c6030c02325a06dc60901b5057e30185fd1ba9036e0f9809301b6057c6478dcf07de38fc1ef80990282001c44f82fa82bf057c3a281e307ca180423485590eee1e541a98f17087610bc63a84bf1921057e0af825707ca01fc300846912ae1ddc1a98e41055e0b3c60342578132001c0f8860108d2255c71d864b170107c644f807e82bf1804234815f036b01fc0b0c099113e001a0afc9571b69036e0f980c38126030c2bd85671da616f41e2894b01fa0cdc11985a50be2058c0b0825703e1030e06d855b01860ce41e280b304ba39cc100832f036a12c41ca40db8ada16f42b040c38b82283c2ad80271e260f1405986fd04ba39cc061869102be0ec406d8f0f0bbd07ce01981250125078e643864b1669049604c81ad000d039e04c80068187009c3fd83c503e6105435f83b107e2208443284e901d1024e30480c301ce024c0928e17078638a40a78dad059e078c5fd412581ce385c06181a2821b16d470640c381ce024c0198e1700620f0c01380c301322ebc0e08cc48187265c06140e781ce23d46f7810d01ce23d415b806f029e36840928099038226cc17842b79bde06b40cfc0990169039e0cf80e683c7026401182f0833f04340cf8def0347053c0d68348833f160416081ad04ba1fec0f1864d110e28540cf410d856e0432092c58111c5043601980e78b020434160825d0dba039a070c0c90445024e29f809301c2018c6ef40e180c603841968e171362283c2bf81a31c1a389c5fd860102490cb603180e11c2e26c4507857f07f617ac76a86d713621bf4442845e81c3038418b8daa825f02646ed40c394aa1df2049c0310126336404c8dee8127053c18e80c301260cb2059c12f082a02ca206c76914d90ffe60385b917bd0f7620688cc85bb0b7463a418f989e16dc648406f831e01ba1c0c8171ca10d461ef8140861f16dc5c942998fce1f0c474428586ba0f7213ac58d07021ce2003c14f00fa001c67780d7083e33d461984251a1108261ef871083070d4c13a40f1804a2e82061c5bb0b020c3c078856d078a0c2407e88a701860d420b2c307141104561dc86ea809f0e0421b401f80c600ac1ff8dbd009e00b41ff8209003e18247298021009e0a142dd81650ff6045200fcf130dfa39cc14c801e822b3c4c0c185bb04ba39cc4e58225117e045431582150e3617743df86a309ce39420c1ce311c9616e42fc818287f718042fe8e2a832700c40a78a0f01320cb208ece73051608941fd406f8326366a00fc25d0c1206040c2831902be0a044f380bd023a01bc00f41998332093c202c8db0ca10ffe027802d01c10fbe2dc8e3e830717ac76a86fd1ce60a2c11283ee82cb18242bd8183049e05921fdc5eb1daa0fbe09d816707f5038644f80e0850b18243138183080901563008054831f16e46f341259cf639fc35581a90f6e069c145816703ba28dc0af4115827a0704605889b163d02ce0928819025d01963008e06809f00a40598285004200b420b802b19ea36f430480c7022a0a441f78c0d00ca063c2fd8def009e39421f7c0c707dd04560638e3907fe396c6098df5009e04540c744178166351a142c02b050a00a4059802d19ea36f472a88c900420a4430483ef181a06a436b882f1ca50fbe3048c03115a20aa142c209016700a4016814f069202cc0168029029e0fbc04c8cef000e12fc142841e87df00a420040b380c600ac3048029005a103c04c814f19de332c17885c919b202cc1f7440f80520e12205c09919b1101e0a783488803026468443ff9b86304c0328e38859f16dc16740c7818e38ca104c2091a6101fe1b8807e87fb026466543ef816a2d240408cfc87d702642e443c38c02180c71743bb9c9a17fc72743439b8a16dc72f4335971617fc5c44313822a23bc2fd8e5a830715ec0c1430b866a16b217dc6010c0639a2179cc110bfe304a114ce010b6e36820f9c56d102506b615286fc825704ac185410d8b02097418982c081e30d0c49c40df8672005410481ad005e001401582a70066184c65388a9187a009469f81f501e20f7c114810d01bd06b600a802f03e630f417d83df05e60e646a8820913fe08e41d381ad1a990bee00a80331a7d07ce015801481e300ac2e182fb060e03c416381f30786223a04fca41013e223a1d6c57108a619dc4b183eb036a133c24f42099a8e005406ec02f07090246215842d0e55005604882091a4a0fbc52080a3194e34b406e8c3d077634fc1ef83ad002a0ffc68b40dd9a9e34b40168d3f0b720ff40108bc307720a740448d4d01ba352a1fec5b91a9e34b45aa835b107617e414e8d4c877700642c687391a2e10ec231877907ca352a171c2c307761dd417143ef87de30f404882091a4a0e441fe8d5087ff14fc6a543fd948234b46a785ff06f6352c29f844d1a2d0fbe1048a41012234b40108bc31aa2353c2ff802d1a7e)) (q (ReplayFast.packedGroup 6 0xa4e15783731c2d0a36107819f051a0e1c06588cd04aa2792146c1d9033e23d45bd816d013202d45fd80290382261452b8c68851305b43db8ec303c22e620cfc023033d0a060b7860307ed09f630185fd1c5909de20988cc82bf057c6e185fb1b7d09ae2fd846684b700a405a42558052067a127ce390bf638d208fc099023d01b6036824f02de1b44121424f9c9617ec727406d8ee624a475b854a80970dd4065806d0095090e64085fb1909089e37d8e54843b091c02c83610525083e1e6837f01f908163fa818883e312fc43341d980aa00a41d741b7881e01520dac02919dd03262da80c8835b001c52340978486025a03cc079043d036e0d080da835701f4684419b8b7a0efa02bc05700c5064e30e831280bf151402f415d861a018a06ec01f1a29001e0998006803f007c03140c98c06096a02acc3d00aa03246a3405580aa018c68b40598ada064a02ac0df1a6a0164113805480b3015402c84bd054a0e1202cc055072224ac692405580b2037c02a802f12a1016606f80551a6e037400c8d2f1a3a16e4107405581ba057406e801900aa347c02c8d2b013201f40958f3f048e203c11280191a82350c2888d3d12760a24296405581ba057402a81178b72349202ac12b00aa0e2a02cc05901ba006469f4059822e16e406e801900b2349208bc0dd0032026403e802f004623d408b805500c60aa44078f3f04ee091c0d5855b05ce066a0d5c3270335045e06e801911ea15f42d3848908d6045c44e83ed04f9066e226830483270f4422e833681bb03741e483910715062618483c5046625fc0cd80b3060e276a0b0c2611535057600c8058824b0f7c7564067901601dc033411d8a8e0e0c1b640f5848e0872070c5b5022503260388080812716e41ef82e280c7018c003808181be34d201ac5fb18d5001e04086c1010200d40518193000e024c0188c5b01c231e40fd80c881c332442ff82cf00462e7a064c0231745024e0038035035a313a01ac007010200d407080930342165c454825d13ce088c46d80c908be3adc76a877301ea32444178c8e81d331b42ff8c6e8127024c070c081000e00d445480e105ba09744f3822311b6032422f8eb70ee608e415a40e19152097401989e70446236c0c780e1019206dc3b9403581023c4c454811d034205742dd825d0ff61bf407489e7024a236c23986910632125c2f985db079e00d20aec0811152058208ec00702ba313a07acc790bfe31ea070cc530bfe315204bce430bf6391a03cc435074201e2003c0970102001c05180f503421b04070803108c607c412e8223051604743e6876b0ede3adc73f847b0355047629f8e3b1c7e39044a68359078e379a07ac0810d82020404b8007014600c40d6807f01c2118c6da8dcf04aa3742070c25d044610e407a80e881930b8406482aa800f020445480970312001c0708097031204740d0808111523c4c29f8a0f04ba1fec37e80e913ce157c46d8463078e0c6409284b50d2206d40ec845f040a082c2ee41b59bce01bc39541a38bf2044a0c4c11d01270684049411d810222a404b811d000e068c070c0e908c606d40c480e908c6097446d82230a7e03840ecc7171daa3a1420687cd1c7506266f38e010b6a0622070c0e11dfe117a0dbceb708bd068e18b853f04ba39cc0748dc5044a118c306899916d10626262872a81cf26f42de856d078a3d04165841504d5025e0408071012e0a02070c25d13ce038422f40978312025c040807103460dc47148dad04ba17fc07341a38312025c04080711c52097473981ad0b6a17fc0d141898312020404b80a3115206dc36080711c4d06de78980710c5e05746d68a0f0ff61bf407489e703f6157c239847d17f607641ea85e30d220496092843682bb001415385c3036e093c0ae8a5c85031b047134189810201c40c441b58a7e0cc20c9c3c7010106261e38dde812f020403880971c1905862c6812584ba293a08ec081012f00cc1464093851a02060498c7f0102024c3048e528103025c049811d010204940638e3307be097472a85ff012a0e4c1764125812e024c08e80811c660f7c18b8923141e15ec7248359072613c42fc843b070104860958e36812f0cb4049c28102c2024c040809702420adc30484bf0b6a180c12e833b1292324a090c27f1921025e049811d18e9024e3048093023a048404081250132001c1ef85b90f3e025c44f8193028104963048093012e04740928dce8243182404b811d1c7d024e3048093012f04740908281031206d404b4189850211a40908601023a02040b0807f0eee26041ad8e3b03122e020b0c281023a0582140c081023a053c140809905e2018c7068e2905aa008c5fd4281823a227c20341218242047409241a38bd6088c76a82808243068c08ec11d18fe0474040832f04ba283c37e857b1c92009c606812103820a62090c12117090cbe08e8478865b018c70b42818502117a176cb851382392215bc609192d064e301853f1cc504763048193010200c404c8d0704ba283c23489490af634142478cfc81cf0474111409380c6389a040c0811bde020462d86090126020415b82ed01ce01940d6807f065a0d446f5432d9bce109470042ed913e102a15bc0811bde020415b42c1859e2fb215bc031081501963018064832b16e45c0408181260fa404040db924638ca061cb8b0bf6) (ReplayFast.packedGroup 6 0x2a659d827f1671026e04c8949048e23941078021005202d45da409380d2024449580830136024c63f409b81520e72048c069002602444ba82fa812301a449580130122026c0538c850bfe25d464140a7847e0be411c409b80d202444958c7f03f62e7a048ca3d004212f4145823f181a07040d481150e6901a6048809b012601a4009844d18fe026464880c9004630d2034c5e11cde39ec73f85591d4e1bcc74180a706a2078449483df024a255c4588069135a243c49d81a7037e06f4285835706aa048c16c83b702d628a43ae40a78026020c5cd8ba101922e92049c093107621ac1a98167125a06b204dc0910152026a041c7731d6e39ec73f85591d4e1bb40e087b701ee0ee40218045139206a449e813d02d20f6c04180d909d60acc18f8102813717847378013013605540ab816b02d2077c01080a70656050460d8441076a0e6c39940a78ee63adc73d8e7f0ab23a9c3768c0d03820ee41678045139206a409e8afd01b213ac15980a6815307ec1e5883b10d60d4c0b38021125a2c8a048c0130152180c2fe80d504ee00840488c9481ab0ee407240a980260354146824303c20f7c161827b0eea1bcc05487cd00d2140c061428d8026024c64885fb19190356009828d002607ec0108a4101a9026e3b98eb70135030e06186030bfa2e52157c20f01bd095e12b803b18b6113412b803b18b60abc1078055002624ac46c406580ca37cc2ff8df4855f083c02a801312561b0412942a582de1192137c6c10569095e12b803b04dd0a8646d8223017e1c1408d82aa84df37bc04c802919b109ae107838484af28f401d80210542004c135425384a6095c188425584aa38b42ff8e2a81ab09bc06a42a1841e068414c426b84d60b047004299802a34a214bcc1f0bf6306a096c5b50259062e2b7818d136e093c0c5422f845e271a149c12b17ed0a46677829107722c52148ccef062a2d3a144c5fd192909de2fe86031845062e2b7818a81ab035461142578c0a095a137c5fb0bf2309211ac235052d06762ba85bd04660fc42b0819d0b2a1f420acc00902b212720c5c31903aa062a135ce010bf637f212dcbe30bf62f8212cc55f0b59095e2fc8252849f0a84127405380a631b212ac5f90bf638ba127c2590445090635082ef01f1013e0278438806b00d463741fd85d223746cd41c98ade00944b081c9029709040fe814a849714142fb86810a8a28ac420404d8062013210ec4bf0ce1083e2b7898a80e70ee403940d381a622c2025c1d5029100ee16982bd009600ec0258013070a004c0f8c02900a9067e22c8940831f0da40a441879b7217ec6db404b85a6012a083cc010bf62ff2025c2bd0095016670e85fb1c31012e025803300b103b604c8cec80970dac025406d8162093a025c04b00da38ca058c6030bfa3912036c04b01da016202ec43b08c6273c3a3866280970174146805d00b200ac0ec814f016201b402540b1818e16445c2405d844e01742c280590056053c083804b804a14bc02585830161041e0ec8059020e16d42c8811d805e02645a44107805e047a02ec05900560174083833909de154c72f410780ba016401581d9023a041c012804b09de154c711411d8326180c0958e22820f296c2c88b8c80bb017402c40ed805e0e32035c06b14f62662059c20f023901b60158387020e09dc028405d81320dda02cc2bd00b215b41b580ed00da0dac02e815f01da07640598dc4823f02640d540b382de01fc1fb405d81da0dac02c856d00ba01b61e283f11e820b2c05987d1060e1aca02ec0ed06d6076408f807f00ba0a34036819f04da303202ec36b044e061c1b581f102de09b473d8ed7043a063c60d805d183908762f58ee304da18541fa821d049507c62f586d7182a06a472f8291005233f20c3c36b030e180c2fe8e6118460f8c64a41878ada061c1368827173d061e0c38c86833f17ac36b8e4f18160704137802919e501b603681c11156209c605418f81fa0ecc0c7805b181200a43528684831f07c404c81b4830f24a40c381c1136a30120c3c82703c224a476181c102da2fe40258b20823f03b41b581d900fe0084011811f051a17ac36b8c7f104e3bc4727829119e5047e03f82af06a603b41b581d90ada008c0c78187023e01fc0cf418f823e17ac161818f06ea31a20c7c591031d067e22685910a5e063e04c8b28830f064c0c3818f18fa32041e98c82831f209c4da8e30830f095c3bb8827136a38f2076c187006203b40c4c3fd1b7903b60c383c5020e009c01681d9031216dc0c78b9301da307a0c4c187078a0dac087819307e20d4c0838189005a009c0ec819f05320a4c3bb816d1721067e18d828908ed061e03f819f1b7a067c12a836b1b6a15b46e88dcd030e026412d8c4e84ab067c47a8dac833f01fc1b5819f051a089e30185fd1ccd067e0cf81d904d60dac2b68255054a0adc0838029076602d41138e32856f1dcc75b8b8507f23032152ce511c6639540c38c7e84ab0a941c382550e1a0a4a152c255052605b45c089b516690a4e2f58ee30f6e243c5cf419f86d6067c011811f051b39442fd8e54833f0764135819f055e0d4c3b985eb0bc21b8c7718e85067a0084157835311762e140b6878d18fd09ae03f828d04d6172c70b426b86d6076414988f51c3a38645bb826b17ed0a6614c816d17090a6663f84751819)))) (q (q (q (ReplayFast.packedGroup 6 0x5f6014806282c7058c6b0416587de373a0b1c5b71b2105764a18d5c81ef040400f40d1841e03da066c295046e0882061c0cb086e030c4e740bd85fa094406680bd0fde02da04fcc0100e2304a00dc20f0035014601d8b6e80370144019801a80a3027c0c585b5003600bc283805102e238a2028c09f003604840be802f0a0e062c03d805500a2058c068803b05910346538816480a3027c2d9801b024205f40ae802f0a0e062c2da807b05ba034423187cd0ed63a5c0128c1f0076032c70082f5108a0d4c02840d1813e05f40ae80d10cc622a40b2418b813e006c017850702ca057404f817d00aa16cc00d812100f6009401780cb0076379c038863f1152043453882f50cc638ec23e85630c2201441c485990b2a0db41b485870bbd01462b188cd125a014407581cd083104360868e1282fb00ac00d417180e2059604c80c682c7296c71d415d813e2e042da8b928033083c00c409f803600cc04f414585360a8a084c1c502fa00940ae81090ab628340b181e7035e06cc18c8145058e18844ca4109804a05740be81c509361e940d789f50631027e107801b021200ac04f80631b05027e0158063005e01f404f80710949027e1538221044600940178c410b6607d46bd83df0132361c454809e821303dc00d40cf849e272a024c0991b01006e00d8049041e00640098d3f003601241078013022d012603f8171019e04240b28589004e03442b185b30ac218fc01688a90cc611f413c804d0b3e165402485de809b032c466892d13561064787804c821305c403881090036083c1c8899714e20d0a0b8c8c900fe033c0b0c0990b11046e23181608213006c084811b019e006c01d8d9d00620ae208dc07f02ca066c11440cf82ca006c03f80310b6e1004013802d006223241078055019616dc45480b7048e324460f893b1dd6033a00dc11b003605ae1078169805a018a0b2c30f16d1055e0bc81d502f61abc3414141849e1bf473982bb02f5046e00d811b02ae16d42dc81411ba1055e2dc8b688237006c08d81568283062c0b2411b82d202162b7814102fa0b4424d808503a206343dc817d031e032c131811b016d05a603f816580c63c4c12e8181080a087a0abc19516c505062b786cc824b0e7c21a40cf838200dc4c2813d011f059c11281650459006e6b08b5b0b72360c01884b70b72360c2db8d910b6601c4424803109ae35ec6b78027024a10e421b846308761de46c58549011e084c13a86af042e0d4c10680cf0036064440d8318824b16e4091c02d1b0504860158062822b01c4088c8c700b6370a084c03b03f9041e04c8cae8207083c69480131bc503de00980f380560152077c9a5002634ba06cc20f1a66004c71140d5841e34740098dae818713f416240b5804a36a204dc5b50439024e2db805a80cb0d7c330405b81de019401a805b0126026c22680b5013200c461940b58136113405a8023013230ca05ac09b018602d45cf826d0656030463940c38136164205acb2f06562c4a04dc013013624ac113409b802604ac0f1409380b600d40388093126617b2049c0ef006a004c049405b8042016a049c0710205016e01a80ef00ca024c016809b00b6026419581b480b7016c04d85eb1daa004c1528c150af20df460385a1183d026e00980c2812703bc03280930bd61b5c76a87f1006a01c46064093805a00d4077801300e20ce407b806901261b3c71c85ff0241024e00980710afa026a02dc02d002602d406180990b22016c1488b230656024a061c6030c02030c06a802d0256391a061c0710256024205ac01300e202d42c880d8816b004c038810701860cd407980b4820f01c412440b580e22c7c19a8b7d077201a42be885c80cb03bc01a8107021200ec01180650222009c04c820f016a30b44138cd682230084084406580760192084c03501de00ec08481c100ca1f72085ced50fa90196009807100c9042601d8bec820f00d4038803b1bdd01960958064820704ac04d40f785260242077c03501de083c0db40f38afa0442077c20f00e2351a056c3d9133500d602080ef006a03cc0098bfb059e38a2053c2df0f8a029c05640f3889a008463440ef841e0202053c10b055500d6020803501de029a072c5ff01c903be009805901de38744ba83c281df004c02c85ff0c0603964ba8e1a80b309f402c40a7841e34c430085fd1a7225d469b403584ae01040538a3d002600d412a80210d8100d6009810703820394122803481cb004c08381fb005a384c2fd8e0e814f010451e820f1a6e17e40b8404780420152020c047055e01040168027041e006422680a681b32c7c1678b8a814f32441678b9e80830abc02380a7008200b406c4041814e083c00c802d0152009c02040d99256083c00c80b198fe180c64840a98486180c14440a7804e00b451e820f003209bc020c20f0032246c112804103820a5a04dce550bfe394a048c2f30c06180461240698e761c743f84047855e01a40238091089a008463a409380522cba048c0470026024a023c013008e02c4301860112ea391a023c0470026024405389751159011e0488e33097a08fc0798457008e03bc0564093980e0b3c7204091802601b4041ca41012d01a612b82af00260c6c10780691256252411f82470ad602442c880830dee059c049809901362e7c22d89750152032c42581090169) (ReplayFast.packedGroup 6 0x34620803b0069003600d8063047a00342bf825f010d003603180350aea000c1128273087600e4006807100960974008404b8002014c63340118002018c01a8575000609cc11186970022028421d822500e200e4006801b056a1dcc033804b06a60a3c1f883b318e613bc09f40678002018c01a8575000609cc050843b044a01c401c800d00360ad43b985e11d0a012c0ce84ef0679012e00087ad09ca2ce4411846314a500d601a8c4100c61cf401a825d188100e60318041057e268201ac039005e00d411c8033007100d601a80398002016c0388039188d00d60068035006617ec0128001041e01543b98eb7054a31645ce865f18e501060008041188201c402d8c47041e01544de8c450436049c59540418a42018a01cc001041e015402d8c4514e23132006c20f001a018c01d8c42801b012c628806f0002010463580710096314401c8c43001a02a42ac8ea7192a317464084bf139203c2025c0010072016c621404180ee01043048c428083019c020804b18a101060008339008101de03b8c5100f6310c0068093192901ee000806300ce32046498469072e31742ac8e8311e62cdc168875e80ef00040338c81192611a41cb8c5d00ee00342e18c4300c6156474188f302122cda03bcc951926019c6408c5d04fe01be0198c7680cf01bc107806680df006c137406780c6310c00d8c9518ba019c0498c5080cf00040198c770cbe03c2025cc81005e173201ac00100e200d41078055003631bc6308c5514e2322c0a882b50b2220ec435865d1675011e39c847d00e20b941f9840907b9006e01c800d18810066000837a801b083c0098054801315bc34b83e502ae012a002c0d51ab100060068009000201fc0c78013041e045c69f40018032011c009800d000a062c677801b000202640638071021a086c6f34047801a011c00c4005803200340028047841e03441414005803216d400d8001001a004c00282c90132031c038821b1c510066004800d00f600240068d8300de00240238019003616cc0158bcf18820a9c12789cb050e071c6c581b90a2207746bd83df00cd01be00481c91a2d011e0008d6e8033009448580090002003403785b9003204c40fe401980120064006818e803301bc48580470b72006c2da800d0316004c6688077134a086c00c40778b6a026408a406f921600240378001001a07f46b580131a5501be0c5800d19de242c004806f1ab6347c0098db900ee268c03880be80ef00340c58cef017e00340048d5b0436006a037c00d0012063c0068009121601bc03e80470316004c010807680fb03bc06d406f83160034677890b001201c4010805500fa16dc009809902210026004810100930084031400983161fec2d980090242052c46184f5038a072c07e824b02990026006807f001a00040c5806f07fe006c004834d0b720ee404c892300e20f94132829d1b5a37140b28dcd09761d8c3d78101050a3492004c18b001a33bc04c800d000201bc719807107ca027c71d840d1daa093c08089cb0102117c0f28062800301241e883cd0002002407b80ec81fb071416d814503ce1272076c0ed0076062c44940ed807601241e883cd000200246c3804907a20f3400080f700130ab42398124800300ec0004005801a062c28340018002003403d4001801a0004090807e800313d40028049079a003400d800100fe0024181832904020b1c09b817b072a098c2584005801a062c00281710a0d001601d80ed0ada00342d981ff031e00ac00282a702b20152076c3670ada01241e883cd00e200340c5801b0b6604cc00f818d1ac2184c00282a70a220894447887b0d46067c1b680ed06a6363c3858d8b11063632076c48501fe0d2c050852881b735d42dc8d588093003401d804900fe01ec21f812080fb02640ae404985a600ec006818b00fa33bc06d801f0091036e0c5800d19de03b404c80da81db0034408818b19de02fe04c8db080fb0b4c01d818b00fa20441a68099124501f6006818b003e129403e409f936236a200cc099118d003600d8001003200cc016800d078a3d0423880fd013e02fc1ca80ed046616540c8843300c503b61e0800c817f0f142d985450a7a10542048233137a138204fc00d078a0064102400d806600640c5814102d6003201cc10100c50036107809f001a00cc00c8228801b00b402a8019004e062c00685b700ee03b401c40778b6e006c0b6835b00ee07844878153140101de61c809904363212006c0190066265c013802d0066062c00d8077001a30ac04c821b189501de5d5809904362f6a006c01b06b605b4016818b0b6601dc094800d048e1b9437187630ed60c8440588f307660f6423183b1017e19ac3c8409f803200cc0b1403980aa018c00d85b718de027c67680391afd050603881f3119100660a483ab00320b9400f856f032a05020a4c019032a05a4172801f0ade05060a0814882d300640ca81690ade052427a8a1702f2259a00cc019031632ec0cd83d9035e02646c380710b1a10ec0d641af80322124252419b8032062c65d82e50949065600c819b00e221242c682e508760f640ca81ad803635bc4028d7a832b00b40ca419b805a066c0cac19500c5066e00c8d87031600644494195849e08bc0ea41918076058a0c5c031005e01fc44f818b0026063e6b0818d8b72360a0c5c20f03e1)) (q (ReplayFast.packedGroup 6 0x4c52080b481b303642fc85fb148203cc00b80bb0026020c012802b184a0034081c3b901c5036600b80830187044c028c02b0019005e00b8a41017600ec03880f30176020c08c8225043e091c061805101b2049c08140518232089410f824700a203cc09b80ba818702ec0098ddd1bc2378c0b780c2823301c407980bb00a2025475b81191d7e377208cc0f3010602ec03881271d7e040e0128bf880a301c407980bb0026014206cc0d90bfe388200bc0bb1482005c01d80bb01e6004c0388051083a02ec1078083073200bc06380f3002601c40928119020600940938c008233020c03886fb076611dc0418127004a01c45fd4017948202ec079801300e2005c028ca3d04a9005e05d82470286087c11180f3022e014405d80710076046400b8b7a823300945f24051810602ec1238071024e07a402840f3841e03ca041c033010502d601d8252810702d4107808301bd03ee0508ed50001020e04180bb0076379a041c08301f602ec05a811502ce04fc1a9892d1701020e05d8a3d0026020a07dca3d0176004c0418116819b008400640b5805e01c401980bb041e34bc0098e13147a383c2fd80a11daa00ec6ec811716ea000470580cd034202d40658017141102ee07d8101017503ee09080bb817600bc44940f980462f3a05dc0bb1b0d03be1dc815681530ee405440bb817603b60388d7a8117022c1a040e3822207dc2ab40bb81c600ac0198d83188200bc0a488a90176363a029c07100a5038e51e8d8c81af17f46c640c781ae33d201cc0210071015e02b81c2817301c452f40b7803e344a059c20f1a61028e0bb8094813b35dc04c80231965020610080e3086d01a6038831b17a62f341ac83230876205c6c685f901de01bc0b387ec80c30024449404582963102021cd7901de35f200ec119016d002600e831d013a3c4c0518009003d007601780310552008c3cc88f10146007402d80131782114468f8d211a4e346c2fe83b9018d007605182a90f32007c4788023101e08940178d8d008634446b68d57178e17f400e84ca8087010c05182a90f32007c4788d8d0062360c0228023101e3cfc112802f077201cc5e580690d46018427940698b761a7c34d80b90bb60bac108817480c3028c1548799003e23c46c680230062360c02183b9179617f43df809e8087028c1548799003e008c4788d8d005e00c46c1880f044a16ec034801f1a22355c5e384cb03821c7438c86ed1d4e39fc02183a3034e01840148c3e808b028c1548799003e23c4011880f044a00bc01885bb076603e46c18d8d00d234446ab8bc709960704040871d096a1bb4350881b008a03ec0594069803e00bc0188d83101e08941548081096a1a8434f881b01661a8c07d80ed01ba01a45e540f980b6004c2288d211a4e054c68d406981da35740e0895500d103b6220840309e5020600f80810efe3adc07c815d09962f2c0768bc682bb007c06e80ed1a2103e66ae80ed1aad02e62f185dd08221c3a059c2a901f214ac38086bc813b0c744078f3f055216ec0b486ad0f3602e42c180b309aa027205cc5bb101e3cfc154831d0ada05a43cd86ad033e05c40ae836d013b1a8412082ef0a46027405c41718ada0dbc1e6833282d3223c323869a818717fc025408b9d3a01fa00eceb70129005e06582f5046208dc0758319003a005c1a9808b025210ec061415f9b060ee40af81691aca180418a80a91ace13044788cae82d3360c1dc815f0afa0d1c18a8d66825b04b40b2c099006232ba096c12d11ea355a096cd83077216140388d5d0a22359c30184bf013604b4076843b0f0a363443687bb097a08fc316828b0d4601f20b1cd5d02bf055c6c6415d90ca290a0acc4410261042e050810b01e1055e22081538bfa031a0a8c35b03f601bc6c1804f09ae0b32000c00105490536000828080b7000402d4069800201a20a5c00106a1052600081a282270004089414580021d820a0c001035104fe000883a82770004195413780022392098c0010ce104a60008706824f000432f41258002196208bc0010b210456000886a822300044d6410d8002249a084c001139103fe000863a81fb000444040f1800214d2077c00105ed02be00080ae81db00041a240e98002162a06dc0010e5503560008850818f000439940bf80023ab2054c0011d69028600085ea813f000437c409580021dca043c0011cf5020600083a480ff00041d3407d80021a3203dc001012901de000877c80df00041e54067988235ec1ef8d8280a7037c689404d800224da025c0010ded01060af897510f900d60008558802300042f0400d8d82000400680110072310402d8c4f0002010400d8035056a012c32f8025173d012e00689d918b50106000800d002200e4620805b0082009c0128c48808300344ec8001001a004401c8c41041e015400d8035056a01c40208c5718c621ac32e883a808300040068563003600d415a80110072310402d80710b7a00cc6238c4510760d4c026403985a2018a01ac127002300d40088c40806b00340318697007215ec0bf88d10ad20f8418540118002006c00882b5041e00d402a40118002083c02a8011006b164459a401180e201041078055003603a4008816d043600d462f85ff18c100d64b183ad08c600d4112813b0e2e3a14484899c806b1714298822080232cec2ff8b38801b) (ReplayFast.packedGroup 6 0x32c53d801d00d50086107814f00a203ec6cf4003800e000c07b8d568007006400b80070046000c00f8bc50772057c0108d5911e208fc06a8d911abe026c13f843b09f23592001c023047600dc0398002806f113c0808021800e058a00dc31502ae375200cc0071b79005e0038188802b001c07b400d8456111436f8748800f28f4520801b000e00dc02d82cd001a011c010400d803600dc02d8007059a018c0168043002e00540038039001a17fc00d85f9184600dc04b81fb003100e600d803700b6001c02482cc801b006c003800d00330b4c129400d8086005c00a801b006e016c00382cd00c600640068c248033010c00b8015003600dc02d8007059a018c2fd8c21001b07ec0168096800f001c00682d30072013c00b80370036016c6c88019178d00e600682d3006e016c6b780218036005c0f64007800e00dc02d80430042075c0248d8302260332010c00d000e033402181131bcd0066167820f00a1001e006801b005a039c01b805b1ade001c03188d3131500360218019007200fc29f803700b6010c00d8d911b0603840d2800d00422f3a01fc563006e016c00d85bd0ac215ec6c88027007e0b3c4c58052807f00dc02d8bce807300e401f8027182900fe01b805b003600fc6c882cf041e014a01fc16b007338ec01b805b0086006c09380391b222f3407080cc8073049c1078049182900de01b80171ac201a401c808500c500e60148069007200b4010801b002e021412e8a0f1ce6236c0c082a103b611f434180670c4a017c0e74039806e00e400b803f1ac100e6041856300de01a401b80170bfe35842bd80390ac22f7c2de81271b6901a6034806f85a6005c6d040698086005c038860500d201bc5b44071806e006c00b80711b222d5c03c85ff1482359203cc043002e00dc169806f1aad01c675e8043002e0b4c6d1806900de2daa034c0370036005c18086090186364201fc6091b9d00de169803f006e010c00c803f006e083c0a7801701f6014201fc01b002e28f40344037806e006c00b803f147a098418040699ba217ec6e6403f848e0b4c0258167007e03140218017027e368201fc043041e005c00a811716d100de03880370086005c03c803f069e003408980271b6500fe0348043041e005c00a801b043e236c0408563044a01dc0dd803f0042010c00b800d022636d2041c0170036374203cc0710036005c0348a41060101c600d801700e2022403c80828113005c03880891b92023400b820f00e2348c11188db029e006c15582fd05fe065c01d81150172286a046c017008600c46d98a3d1b8e0524014800c811301c403cc48300f101c6021820f002e00540388089011a045408b813f02ce0d4c4968b68811b006c00b8a3d030e043c18040898112005c0388ccb011a28f400b801b04b60ee46e881b11b99023600b812717bd02261078043002e0054038821b16d2088c14f88db043e08c418c85f1147a00c4021801700e2006c0758029001a02240c3810304b502261078043002e00542b18225003601dc09f81bb06a609642824071802e00ec6d040698036005c25e823f1292115c0534043808601c400b805b1b59010e10780ed009203b473980ed0a7e03b4021825d11b5010e0768ebd002e010c787806900c6038c0ed4069802e3c3c34b81d51e220b844ea404380860e64033ca0f003602042ad855f0d0614142f185f30b0e0b4c1eb404f82fa011e023801b0ade1a5c11a852103aa05ec18c814713aa283c040820b1e91011e14f8f10808705ac038801b1c262fd43048e110bfe010c1078d2e808701c400b82cf1b51006e169820f00360364021866f002e01c400a805b0009010e00d80d900a5006e0218013003603640238639130e21c421d84b50262360a023c29d01b2006c0218013006e16ec0048d8d008e027c09387bf1b06135c39c858d042610ec35182170c2e089435d821e808f004c6c6801700e217e46be8d6503f605446c18123008e2d72021c0d9002635ba00dc04f002603640218bc7004e019c00d8d8300e235a40898a41147a35c42fc8d8c80cf00845e3404f8086036400b80508087010c0278055002e008402d8bc0809f010c02a80d900422efa021c0d90026290414e8d8d008610e439c8435096a360c21d804f1b1e004c2fc814900de03a46208021162e02245e6404f8026360c0388d7d179217e40108067017d010e06c801300860de46c1404381b2004c239820714820a746c6807100862f245e980ff0bf2052438f806f188201a40448b1680870084231801301b201c400d8043086e12d406d8d7a80870f3c06c85bb00e2010c2ad804f0bbe17bc2c1404f83a6033a021c431079e0e6400980d91b1a005c0388555019e074c2f9808d03ea07bc20d821906a6059c027804281b31824789806307ca16ec507855b01b20c1c08c8167148a056c1c78185042a089411f8223142e1774010828b0766125421b843b02422c8c09b8bec8243005c0388121026e0a6405181eb1b4104de00b807112ba005469c8d37113234ca090c01700e22dcc4ae801516a5046603180d901c707944ea40d99e2616ec0cc40c38bf6363205ac687010d020e6e585ff1b910146688805b1a35005e00b80b5017600ec51e8dfc802f005c04180c300a2005c04180e3077228f405a8025183502d604180170186036405d80f30c0a))) (q (q (ReplayFast.packedGroup 5 0x8fc099801f000600ec000811700962d8c0b380cb125a02ac1a9843b025100a60038040804f02640118cca803b00746cd4021844a04d405580a502aa278c07a4017827a023c09c40038042360c0018005007e026465d801700520112010c027004200e401f4021807e01846c8802101760b3c6b04021807e026407c8ba88007008401f8003004e02640188ba88043000c19c803f0266026407c82f0800701246c8803f0086011c05d812d004202540278d8300060c542b683b300ca0ccc0c18b56809f02ec0b24049807e010c05d8009020d011e05d85fd0c0618046c68d9108c23592021c03f008600e630180611b2100de0958004802f17f43018d8d11e23642002c007000a083c00f8039002e0a2c0248037009e011c6ac81c10fb601da01cc007002e0a2c107801f000a35dc30087011af9005e003820f000a012400f8037009e011c6ac8d77028202bc36b8039002e360c5ac81731af216f42b180a10c0215842bb8d7c8073001c107801f006e013c02380051ab201240a0873b0e3e00e46b481c11aee0ee44608325084603c201cc007041e001400f8d7706d6035c003820f000a012400f8037009e011c0218d58800b016c0038039008e36ac107801f000a180c01b804f007604ec6cc4037806e016c003820f003e0272027c007008e2f5c107801f00b62f22024c007016d00e602d8017000e011c1078d1d16c236ac0a780050c06045a01bc007008e36ac04c80231989005e00b803700b6001c0238048806f005c10780471b5234bc00980931c25005e00b80391b05005e0038037002d01266d5809900623312023c0bb0076001c70b80470132008c6734047808e01245fd802f000e02ec1078033009e004c4bd80510c06047a028c0871dae04241c6404f841e2542024c049000e00cc7044049800e2fdc0238049000e02ec05980131c3a039402c4049800e0e6405d80b3002638741078271005e031a023c047005e334a023c007025d010e0e0810a807f001c6c34039800e00de042801e804302ec6af4017800e35dc018888c8003007400c8017004623c4000813b17c50006001820f002e008c00c84bf0042021c0508ed71daa04245e0800117b9008600c84bf003a12f414580b500fa1a8c11f8565135e000c00b8019003a008c25f820f1292091c6928117025204c4025865d163100760018019002e006e011801d1b42083c00d820f088203bc5e0801317c612fc043812901923b5c1a98bd7015a01fa00ec20f0046008400e8d2317ba371c0098159097e372a00ec023041e007400dcd2717c2004c1dc801a803b00d438f8023041e053c22081570fb205141dc83531632) (ReplayFast.packedGroup 4 0x2e12005c001001a00bc135800a801b001c00880bb01a2002c01783eb022e02ea005c03300160014095800f000e02ec00680130326045a007c00701760034009800f0022045c08288ad07761c7c1b28845004a0242008c00b006d003e00580050af2232a006c007041e351a005c20f01be006c005835b017605b4008880b00f620c43b5877509da1b8c75b8ee3001e080c09c8155093209a430382b10019004605d801b0016009c1ad801d064213b400887170406181c0b68737001e1b9c37187290ed60ea40aa833f05ae099c31a848d0a1e0062013c35b017605b474286e51cde0cfc007815508c619ea00ec16d06b61d8c3b4871f1d0a1b947378ed5006a0cfc0078155040604e4303848d0a1e09a431a82b108da1d44115401b80160d6c05d82af0c3205b4094867f09e21d8c28786e51cde003c1d48155092609a416b8635003311b412686e10f4d002e1ad800b0252002c1ad842b0cb5002e213835b08420132000c20f003206dc00c80070266026400f8003002600a40b08ccb0076009c55b8001003600745568bd91b6e055c220812906a6002c5b1892d02ce0452005c00701423b543748133003e000c0b68125021a24f4101836305ae07e4158803d04ce3da448e800a8003001c099801f0006004c01d802902c236840038949048e)) (q (ReplayFast.packedGroup 3 0x9405d80d1041e00ac01780c7017a03040658057060e2824112823f0326028c0b78e311c9e09c4605400f80660034015800e8023083c0d5814d0779003e00380bb01a2003c00880131c72321400383df0176009460983b901fa044403a8556802702ec068800f0022083c01780c70026005c00388ad04120f7c262878101163a1473780d2802f001c00780110176083c01780c7002603444ba806d07be131408d808a8027001c05d80d10161004610786030c0202640d580bb01a21d34734400f81423b8c04a8eb7006a1c7c01780bb004a032c00b80210146059c496822d06a60bfc183832300ba0132006c007023a) (ReplayFast.packedGroup 2 0x1002a000c00282bd000e0762002c20f000e007c00080dd1a2200140058d830012346430184bf004602a45df400b805a0152002c007075d000602d8001017600ec0028001005e002a002c007000a37ba005c09919b20016000800b01e600cc006800f000a026405d802f0021001600380050256))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29012 : (runProg 6 (evenMask 217) (s29012,get4 s29012 0) p29012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h69 h74 h75 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s29012 := ⟨⟨⟨⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u32 Z1219 32),Z6004,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z7008,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2907 49),(R (R Z7765 u55 55) u119 119),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z377,Z5106,Z377,Z377⟩,⟨(R u96 Z1451 96),Z6366,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2230 75),Z7155,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3117⟩,⟨⟨(R Z692 u10 10),Z5393,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1646 96),(R (R Z6660 u55 55) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),Z7477,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3434⟩,⟨⟨Z1021,Z5748,Z1021,Z1021⟩,⟨Z1857,(R (R Z6859 u55 55) u119 119),Z1857,Z1857⟩,⟨(R u113 Z2617 113),Z7605,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4751,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6064,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u9 Z2087 9),Z7034,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2988,Z7785,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z501 74),Z5198,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u89 Z1505 89),Z6440,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2269 112),Z7403,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3157 u121 121)⟩,⟨⟨Z777,Z5483,Z777,Z777⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6725,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z7505,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3498⟩,⟨⟨Z1042,Z5785,Z1042,Z1042⟩,⟨(R Z1892 u33 33),Z6898,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2671,(R (R Z7648 u55 55) u119 119),Z2671,Z2671⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4821,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u74 Z1347 74),Z6118,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2144,(R (R Z7103 u55 55) u119 119),Z2144,Z2144⟩,⟨Z3032,(R (R Z7814 u55 55) u119 119),Z3032,Z3032⟩⟩,⟨⟨Z565,Z5280,Z565,Z565⟩,⟨(R u96 Z1549 96),Z6492,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,Z7422,Z2313,Z2313⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z924,Z5569,Z924,Z924⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6783,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z7543,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3533⟩,⟨⟨Z1101,Z5843,Z1101,Z1101⟩,⟨(R u118 Z1953 118),Z6947,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2724 113),Z7671,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3774⟩⟩,⟨⟨⟨Z310,Z4932,Z310,Z310⟩,⟨(R u89 (R u75 Z1402 75) 89),Z6298,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2183,Z7136,Z2183,Z2183⟩,⟨Z3075,Z7841,Z3075,Z3075⟩⟩,⟨⟨(R u9 Z631 9),Z5353,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1600 96),Z6596,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2344,Z7453,Z2344,Z2344⟩,Z3339⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5712,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1832,Z6820,Z1832,Z1832⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R Z7574 u55 55) u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3632⟩,⟨⟨Z1160,Z5870,Z1160,Z1160⟩,⟨Z1992,Z6979,Z1992,Z1992⟩,⟨(R u118 Z2784 118),Z7739,(R u118 Z2784 118),(R u118 Z2784 118)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨(R u96 Z1235 96),(R (R Z6016 u55 55) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z7015,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,Z7769,Z2958,Z2958⟩⟩,⟨⟨Z385,Z5140,Z385,Z385⟩,⟨(R u96 Z1458 96),(R (R Z6388 u55 55) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2235 75),Z7160,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3121⟩,⟨⟨(R u74 Z702 74),Z5404,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1650 96),(R (R Z6692 u55 55) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),(R (R Z7485 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3452⟩,⟨⟨Z1025,Z5752,Z1025,Z1025⟩,⟨Z1863,Z6867,Z1863,Z1863⟩,⟨Z2646,Z7617,Z2646,Z2646⟩,Z3670⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4768,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1325,Z6075,Z1325,Z1325⟩,⟨(R u9 Z2096 9),Z7069,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2994 u121 121),(R (R Z7793 u55 55) u119 119),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5217,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 Z1511 89),Z6460,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2279 112),Z7408,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3184 u54 54)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5508,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1750,Z6733,Z1750,Z1750⟩,⟨(R u112 Z2436 112),Z7522,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3505⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5795,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1899,Z6933,Z1899,Z1899⟩,⟨Z2675,Z7652,Z2675,Z2675⟩,Z3756⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4862,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨Z1369,Z6138,Z1369,Z1369⟩,⟨Z2165,Z7110,Z2165,Z2165⟩,⟨Z3044,(R (R Z7819 u55 55) u119 119),Z3044,Z3044⟩⟩,⟨⟨(R Z591 u10 10),Z5298,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1559 96),Z6540,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,Z7428,Z2327,Z2327⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5624,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1812 u97 97),(R (R Z6789 u55 55) u119 119),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2480 112),Z7551,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3569⟩,⟨⟨Z1126,Z5850,Z1126,Z1126⟩,⟨(R u118 Z1958 118),Z6962,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2770 118),Z7676,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5007,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),Z6321,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2203,(R (R Z7141 u55 55) u119 119),Z2203,Z2203⟩,⟨Z3101,(R (R Z7851 u55 55) u119 119),Z3101,Z3101⟩⟩,⟨⟨Z647,Z5369,Z647,Z647⟩,⟨(R u96 Z1604 96),Z6608,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,Z7458,Z2348,Z2348⟩,Z3359⟩,⟨⟨Z990,Z5716,Z990,Z990⟩,⟨Z1839,(R (R Z6825 u55 55) u119 119),Z1839,Z1839⟩,⟨(R u113 Z2552 113),Z7588,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩,⟨⟨Z1186,Z5882,Z1186,Z1186⟩,⟨Z2014,Z6994,Z2014,Z2014⟩,⟨(R (R Z2864 u54 54) u55 55),Z7745,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨Z185,Z3885,Z185,Z185⟩,⟨(R u96 Z1242 96),Z6032,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),Z7020,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2967 u50 50),Z7774,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z401,Z5164,Z401,Z401⟩,⟨Z1486,Z6410,Z1486,Z1486⟩,⟨(R u48 Z2248 48),(R (R Z7169 u55 55) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3141⟩,⟨⟨Z738,Z5413,Z738,Z738⟩,⟨(R u96 Z1654 96),Z6708,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),Z7491,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3462⟩,⟨⟨Z1034,Z5767,Z1034,Z1034⟩,⟨Z1867,(R (R Z6879 u55 55) u119 119),Z1867,Z1867⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7629 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3701⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4779,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6089,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2110,Z7076,Z2110,Z2110⟩,⟨Z3006,Z7797,Z3006,Z3006⟩⟩,⟨⟨(R u75 Z545 75),Z5253,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1530 32),Z6466,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),Z7413,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u118 Z3201 118)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5541,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6741,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2462 48),Z7532,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3514⟩,⟨⟨(R u69 Z1076 69),Z5815,(R u69 Z1076 69),(R u69 Z1076 69)⟩,⟨(R Z1918 u97 97),Z6938,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2680,Z7660,Z2680,Z2680⟩,Z3762⟩⟩,⟨⟨⟨(R u69 Z283 69),Z4878,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z6148,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u74 Z2169 74),Z7115,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3049 u121 121),(R (R Z7827 u55 55) u119 119),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z618,Z5306,Z618,Z618⟩,⟨(R u32 Z1574 32),Z6560,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,Z7433,Z2333,Z2333⟩,Z3320⟩,⟨⟨Z941,Z5671,Z941,Z941⟩,⟨(R (R Z1817 u67 67) u97 97),Z6794,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2484 112),(R (R Z7563 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3613⟩,⟨⟨(R u118 Z1134 118),Z5859,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1967 118),Z6968,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2776 118),(R (R Z7684 u55 55) u119 119),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3828⟩⟩,⟨⟨⟨(R u69 Z340 69),Z5058,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u32 Z1430 32),(R (R Z6336 u55 55) u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2218,Z7145,Z2218,Z2218⟩,Z3106⟩,⟨⟨(R u69 Z658 69),Z5376,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R u32 Z1627 32),Z6624,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2362 48),Z7465,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3385⟩,⟨⟨Z999,Z5727,Z999,Z999⟩,⟨Z1846,Z6840,Z1846,Z1846⟩,⟨(R u113 Z2556 113),Z7595,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3647⟩,⟨⟨(R Z1198 u119 119),Z5956,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2027 u119 119),Z6999,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u118 Z2879 118),Z7751,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4737,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1250,Z6050,Z1250,Z1250⟩,⟨(R u112 Z2076 112),Z7025,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2984,Z7779,Z2984,Z2984⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5185,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 Z1499 89),Z6422,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2255 48),Z7398,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3152 u121 121)⟩,⟨⟨(R u75 Z763 75),Z5417,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1658 96),Z6719,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),Z7500,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3491⟩,⟨⟨Z1038,Z5777,Z1038,Z1038⟩,⟨Z1871,Z6892,Z1871,Z1871⟩,⟨Z2664,Z7643,Z2664,Z2664⟩,Z3708⟩⟩,⟨⟨⟨Z261,Z4805,Z261,Z261⟩,⟨(R u89 Z1340 89),Z6100,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7081,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R Z3020 u51 51),Z7802,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5269,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1535 32),(R (R Z6480 u55 55) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2307,Z7417,Z2307,Z2307⟩,(R Z3235 u55 55)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5562,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z6746,Z1765,Z1765⟩,⟨(R u112 Z2472 112),Z7537,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3521⟩,⟨⟨(R Z1090 u81 81),Z5832,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1931,Z6943,Z1931,Z1931⟩,⟨(R u49 Z2700 49),Z7666,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3767⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4916,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z6162,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u74 Z2177 74),Z7131,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3055,Z7831,Z3055,Z3055⟩⟩,⟨⟨(R u9 Z624 9),Z5330,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1578 32),Z6578,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R (R Z7449 u55 55) u119 119),Z2339,Z2339⟩,Z3331⟩,⟨⟨Z967,Z5701,Z967,Z967⟩,⟨Z1821,Z6809,Z1821,Z1821⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7569,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3617⟩,⟨⟨(R u118 Z1141 118),Z5866,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1977,Z6974,Z1977,Z1977⟩,⟨(R u118 Z2780 118),Z7733,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3832⟩⟩,⟨⟨⟨Z356,Z5072,Z356,Z356⟩,⟨(R u96 Z1444 96),Z6344,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2225 75),Z7150,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3111⟩,⟨⟨(R Z667 u73 73),Z5380,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1642 32),Z6644,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z7472,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3397⟩,⟨⟨Z1016,Z5744,Z1016,Z1016⟩,⟨Z1851,Z6850,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z7599,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3656⟩,⟨⟨(R u32 Z1203 32),Z5983,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),Z7003,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2895 49),Z7756,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨(R u32 Z1221 32),Z6006,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z7009,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2910 49),Z7766,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z378,Z5107,Z378,Z378⟩,⟨(R u96 Z1452 96),Z6372,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2231 75),Z7156,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3118⟩,⟨⟨(R Z694 u10 10),Z5394,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1647 96),Z6664,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),Z7478,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3436⟩,⟨⟨Z1022,Z5749,Z1022,Z1022⟩,⟨Z1858,Z6863,Z1858,Z1858⟩,⟨(R Z2626 u119 119),(R (R Z7608 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3665⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4752,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6066,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2089,Z7035,Z2089,Z2089⟩,⟨Z2990,Z7786,Z2990,Z2990⟩⟩,⟨⟨(R u74 Z504 74),Z5203,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1507,Z6442,Z1507,Z1507⟩,⟨(R u112 Z2273 112),Z7404,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3158⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5486,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6727 u55 55) u119 119),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z7506,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3500⟩,⟨⟨Z1046,Z5786,Z1046,Z1046⟩,⟨(R (R Z1894 u5 5) u33 33),Z6899,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2672,Z7649,Z2672,Z2672⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4848,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u74 Z1350 74),Z6130,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2158 u10 10),Z7104,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3034,Z7815,Z3034,Z3034⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z5284,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1556 96),Z6536,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,Z7424,Z2314,Z2314⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z927,Z5580,Z927,Z927⟩,⟨Z1796,Z6784,Z1796,Z1796⟩,⟨(R u112 Z2477 112),Z7544,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3564⟩,⟨⟨(R Z1119 u54 54),Z5844,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1955,(R (R Z6955 u55 55) u119 119),Z1955,Z1955⟩,⟨(R u113 Z2725 113),Z7672,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3793⟩⟩,⟨⟨⟨Z320,Z4942,Z320,Z320⟩,⟨(R u75 Z1403 75),Z6313,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2189,Z7137,Z2189,Z2189⟩,⟨Z3078,Z7842,Z3078,Z3078⟩⟩,⟨⟨Z634,Z5362,Z634,Z634⟩,⟨(R u96 Z1601 96),Z6600,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2345,Z7454,Z2345,Z2345⟩,Z3351⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5713,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1833,Z6821,Z1833,Z1833⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7575,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3633⟩,⟨⟨Z1175,Z5871,Z1175,Z1175⟩,⟨Z1995,Z6981,Z1995,Z1995⟩,⟨(R u118 Z2785 118),Z7740,(R u118 Z2785 118),(R u118 Z2785 118)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3879,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z6020,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z7016,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,Z7770,Z2959,Z2959⟩⟩,⟨⟨Z391,Z5143,Z391,Z391⟩,⟨Z1466,Z6392,Z1466,Z1466⟩,⟨Z2236,Z7162,Z2236,Z2236⟩,Z3125⟩,⟨⟨(R u74 Z714 74),Z5405,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1651 96),(R (R Z6696 u55 55) u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z7486,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3454⟩,⟨⟨Z1027,Z5760,Z1027,Z1027⟩,⟨Z1864,Z6868,Z1864,Z1864⟩,⟨Z2647,(R (R Z7619 u55 55) u119 119),Z2647,Z2647⟩,Z3675⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4769,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,⟨(R (R Z1330 u10 10) u25 25),Z6076,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u9 Z2099 9),Z7070,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2996 u121 121),Z7794,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5225,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1516,Z6462,Z1516,Z1516⟩,⟨(R u112 Z2280 112),Z7409,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u118 Z3189 118)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5531,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1752,Z6736,Z1752,Z1752⟩,⟨(R u112 Z2437 112),Z7523,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3506⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5801,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u69 Z1901 69),Z6934,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨Z2676,Z7653,Z2676,Z2676⟩,Z3759⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4863,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R (R Z1381 u11 11) u25 25),Z6142,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u74 Z2166 74),Z7111,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3046 u121 121),Z7820,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5303,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1560 96),Z6548,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2328,(R (R Z7430 u55 55) u119 119),Z2328,Z2328⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5649,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6790,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z7553 u55 55) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3572⟩,⟨⟨(R u118 Z1128 118),Z5851,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1960 118),Z6964,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2771 118),Z7677,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3800⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5028,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u32 Z1420 32),Z6323,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2211 u11 11),Z7142,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3103,Z7852,Z3103,Z3103⟩⟩,⟨⟨(R u69 Z652 69),Z5370,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u96 Z1605 96),(R (R Z6616 u55 55) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),Z7459,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3372⟩,⟨⟨Z991,Z5720,Z991,Z991⟩,⟨Z1843,Z6826,Z1843,Z1843⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7589,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3642⟩,⟨⟨Z1195,Z5930,Z1195,Z1195⟩,⟨(R Z2024 u119 119),Z6995,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2865 u55 55),Z7746,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨Z186,Z3886,Z186,Z186⟩,⟨(R u96 Z1244 96),Z6042,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z7021,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2968 u50 50),Z7775,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z403,Z5167,Z403,Z403⟩,⟨(R Z1489 u25 25),Z6414,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2249 48),Z7170,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3145⟩,⟨⟨(R Z747 u11 11),Z5414,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1655 96),Z6713,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),Z7492,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3465⟩,⟨⟨Z1035,Z5774,Z1035,Z1035⟩,⟨Z1868,(R (R Z6880 u55 55) u119 119),Z1868,Z1868⟩,⟨(R (R Z2652 u50 50) u51 51),Z7630,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3703⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4789,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,⟨(R u89 Z1337 89),Z6092,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7078 u55 55) u119 119),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3009,(R (R Z7799 u55 55) u119 119),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z548 75),Z5260,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1531 32),Z6468,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z7414,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3207⟩,⟨⟨Z883,Z5543,Z883,Z883⟩,⟨(R (R Z1761 u66 66) u97 97),Z6742,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2465 48),Z7533,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3515⟩,⟨⟨(R u69 Z1082 69),Z5816,(R u69 Z1082 69),(R u69 Z1082 69)⟩,⟨Z1924,Z6939,Z1924,Z1924⟩,⟨Z2681,Z7661,Z2681,Z2681⟩,Z3763⟩⟩,⟨⟨⟨Z287,Z4900,Z287,Z287⟩,⟨(R u89 Z1390 89),(R (R Z6154 u55 55) u119 119),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2170,Z7116,Z2170,Z2170⟩,⟨(R Z3051 u121 121),(R (R Z7828 u55 55) u119 119),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u9 Z619 9),Z5309,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1575 32),Z6564,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,Z7444,Z2334,Z2334⟩,Z3322⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5679,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z6797,Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z7564,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3614⟩,⟨⟨(R u118 Z1137 118),Z5862,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1969 118),Z6969,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2777 118),Z7685,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3829⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5062,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u32 Z1431 32),Z6340,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2219 75),Z7146,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3107⟩,⟨⟨(R u69 Z659 69),Z5377,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R u32 Z1628 32),Z6628,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),Z7468,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3388⟩,⟨⟨Z1005,Z5730,Z1005,Z1005⟩,⟨Z1847,(R (R Z6844 u55 55) u119 119),Z1847,Z1847⟩,⟨(R u113 Z2557 113),Z7596,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩,⟨⟨(R Z1199 u119 119),Z5958,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2028 u119 119),Z7000,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u118 Z2882 118),Z7752,(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4740,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u89 Z1281 89),Z6054,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2079,(R (R Z7031 u55 55) u119 119),Z2079,Z2079⟩,⟨Z2985,Z7780,Z2985,Z2985⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z5186,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨Z1501,Z6428,Z1501,Z1501⟩,⟨(R u48 Z2259 48),Z7399,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3153 u121 121)⟩,⟨⟨(R u75 Z767 75),Z5422,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1712,Z6721,Z1712,Z1712⟩,⟨(R u112 Z2429 112),Z7502,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3493⟩,⟨⟨Z1039,Z5778,Z1039,Z1039⟩,⟨Z1873,Z6894,Z1873,Z1873⟩,⟨Z2668,Z7644,Z2668,Z2668⟩,Z3712⟩⟩,⟨⟨⟨Z262,Z4816,Z262,Z262⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6110,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2136,Z7088,Z2136,Z2136⟩,⟨(R Z3021 u51 51),(R (R Z7804 u55 55) u119 119),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5271,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1546 96),Z6484,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,(R (R Z7419 u55 55) u119 119),Z2310,Z2310⟩,(R Z3261 u119 119)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5563,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z6747,Z1770,Z1770⟩,⟨(R u112 Z2473 112),Z7539,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3524⟩,⟨⟨Z1095,Z5834,Z1095,Z1095⟩,⟨(R Z1948 u54 54),Z6944,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7667,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3769⟩⟩,⟨⟨⟨Z300,Z4921,Z300,Z300⟩,⟨(R u89 Z1399 89),Z6164,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2178 74),(R (R Z7133 u55 55) u119 119),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3056,Z7832,Z3056,Z3056⟩⟩,⟨⟨(R u9 Z625 9),Z5332,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1579 32),Z6580,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,Z7450,Z2340,Z2340⟩,Z3333⟩,⟨⟨Z971,Z5704,Z971,Z971⟩,⟨Z1822,(R (R Z6814 u55 55) u119 119),Z1822,Z1822⟩,⟨(R u113 Z2506 113),Z7570,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3618⟩,⟨⟨Z1142,Z5867,Z1142,Z1142⟩,⟨Z1978,Z6975,Z1978,Z1978⟩,⟨(R u118 Z2781 118),Z7734,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3842⟩⟩,⟨⟨⟨Z357,Z5078,Z357,Z357⟩,⟨(R u96 Z1445 96),Z6348,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,Z7151,Z2226,Z2226⟩,Z3113⟩,⟨⟨Z671,Z5381,Z671,Z671⟩,⟨(R u96 Z1643 96),Z6648,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z7473,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3401⟩,⟨⟨Z1017,Z5745,Z1017,Z1017⟩,⟨Z1852,(R (R Z6852 u55 55) u119 119),Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R (R Z7601 u55 55) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3658⟩,⟨⟨(R u32 Z1210 32),Z5992,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),(R (R Z7005 u55 55) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u49 Z2898 49),Z7757,(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3876,Z159,Z159⟩,⟨(R u96 Z1229 96),Z6008,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z7010,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,Z7767,Z2946,Z2946⟩⟩,⟨⟨Z379,Z5114,Z379,Z379⟩,⟨(R u96 Z1456 96),Z6374,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2233 75),Z7157,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3119⟩,⟨⟨Z695,Z5400,Z695,Z695⟩,⟨(R u96 Z1648 96),Z6668,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R (R Z7483 u55 55) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3437⟩,⟨⟨Z1023,Z5750,Z1023,Z1023⟩,⟨Z1859,(R (R Z6865 u55 55) u119 119),Z1859,Z1859⟩,⟨Z2628,Z7611,Z2628,Z2628⟩,Z3666⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4754,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,⟨Z1307,Z6072,Z1307,Z1307⟩,⟨(R u9 Z2090 9),Z7036,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2991,(R (R Z7791 u55 55) u119 119),Z2991,Z2991⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5205,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u89 Z1509 89),Z6454,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2274 112),Z7405,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3181⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5487,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6728,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z7508 u55 55) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3501⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5787,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6900,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2673,Z7650,Z2673,Z2673⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4854,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u74 Z1353 74),Z6132,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2159 u10 10),Z7108,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3035,Z7816,Z3035,Z3035⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5287,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1557 96),Z6538,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,Z7425,Z2315,Z2315⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5586,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1797,Z6786,Z1797,Z1797⟩,⟨(R u112 Z2478 112),Z7545,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3566⟩,⟨⟨Z1122,Z5848,Z1122,Z1122⟩,⟨(R u118 Z1956 118),Z6959,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2726 113),(R (R Z7674 u55 55) u119 119),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4971,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u75 Z1406 75),Z6315,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2192,Z7138,Z2192,Z2192⟩,⟨Z3080,(R (R Z7849 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨(R u9 Z637 9),Z5363,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1602 96),Z6602,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2346,Z7455,Z2346,Z2346⟩,Z3352⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5714,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1834,Z6822,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z7576,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩,⟨⟨Z1180,Z5872,Z1180,Z1180⟩,⟨Z2004,Z6992,Z2004,Z2004⟩,⟨(R u118 Z2786 118),Z7742,(R u118 Z2786 118),(R u118 Z2786 118)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3880,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),Z6024,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),(R (R Z7018 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,(R (R Z7772 u55 55) u119 119),Z2962,Z2962⟩⟩,⟨⟨Z395,Z5147,Z395,Z395⟩,⟨Z1480,Z6396,Z1480,Z1480⟩,⟨(R u48 Z2243 48),(R (R Z7167 u55 55) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3130⟩,⟨⟨Z721,Z5409,Z721,Z721⟩,⟨(R u96 Z1652 96),(R (R Z6700 u55 55) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z7487,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3455⟩,⟨⟨Z1029,Z5764,Z1029,Z1029⟩,⟨Z1865,(R (R Z6870 u55 55) u119 119),Z1865,Z1865⟩,⟨Z2648,(R (R Z7627 u55 55) u119 119),Z2648,Z2648⟩,Z3677⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4774,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R Z1333 u10 10),Z6080,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u9 Z2102 9),Z7072,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z2997 u121 121),Z7795,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5230,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1521 32),Z6463,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),Z7410,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u118 Z3192 118)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5537,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1755,Z6738,Z1755,Z1755⟩,⟨(R u48 Z2457 48),(R (R Z7527 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3510⟩,⟨⟨Z1070,Z5810,Z1070,Z1070⟩,⟨(R u69 Z1906 69),Z6936,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨Z2677,(R (R Z7656 u55 55) u119 119),Z2677,Z2677⟩,Z3760⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4868,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R (R Z1383 u11 11) u25 25),Z6144,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2167,Z7112,Z2167,Z2167⟩,⟨(R Z3047 u121 121),Z7821,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u75 Z599 75),Z5304,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1561 96),(R (R Z6554 u55 55) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2329,Z7431,Z2329,Z2329⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5652,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6791,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z7561 u55 55) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3579⟩,⟨⟨(R u118 Z1130 118),Z5852,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u118 Z1962 118),Z6965,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2774 118),(R (R Z7682 u55 55) u119 119),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5053,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u32 Z1425 32),Z6328,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2212 u11 11),Z7143,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3104⟩,⟨⟨(R u69 Z653 69),Z5371,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u96 Z1606 96),Z6620,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),Z7460,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3378⟩,⟨⟨Z992,Z5723,Z992,Z992⟩,⟨Z1844,Z6827,Z1844,Z1844⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7590,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3644⟩,⟨⟨(R Z1196 u119 119),Z5942,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2025,(R (R Z6997 u55 55) u119 119),Z2025,Z2025⟩,⟨(R Z2866 u54 54),Z7747,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨Z187,Z4733,Z187,Z187⟩,⟨(R u96 Z1245 96),Z6046,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),(R (R Z7023 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2970 u50 50),Z7776,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z404,Z5183,Z404,Z404⟩,⟨(R u89 Z1497 89),Z6418,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2253 48),Z7171,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3146⟩,⟨⟨(R Z749 u11 11),Z5415,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1656 96),Z6716,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2409 48),Z7494,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3488⟩,⟨⟨Z1036,Z5775,Z1036,Z1036⟩,⟨Z1869,Z6882,Z1869,Z1869⟩,⟨Z2660,Z7631,Z2660,Z2660⟩,Z3704⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4796,(R u69 Z244 69),(R u69 Z244 69)⟩,⟨(R u89 Z1338 89),Z6094,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7079,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3015,Z7800,Z3015,Z3015⟩⟩,⟨⟨(R u75 Z557 75),Z5263,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1532 32),Z6472,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z7415,Z2295,Z2295⟩,Z3211⟩,⟨⟨Z894,Z5558,Z894,Z894⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6744 u55 55) u119 119),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2469 48),(R (R Z7535 u55 55) u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3517⟩,⟨⟨(R u69 Z1084 69),Z5830,(R u69 Z1084 69),(R u69 Z1084 69)⟩,⟨Z1925,Z6940,Z1925,Z1925⟩,⟨(R u49 Z2698 49),(R (R Z7663 u55 55) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3764⟩⟩,⟨⟨⟨Z288,Z4903,Z288,Z288⟩,⟨(R u75 Z1394 75),(R (R Z6156 u55 55) u119 119),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u74 Z2171 74),Z7117,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3052,(R (R Z7829 u55 55) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z621,Z5312,Z621,Z621⟩,⟨(R u32 Z1576 32),Z6568,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,Z7446,Z2337,Z2337⟩,Z3326⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5692,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1819,(R (R Z6802 u55 55) u119 119),Z1819,Z1819⟩,⟨(R u112 Z2487 112),Z7565,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3615⟩,⟨⟨(R u118 Z1139 118),Z5864,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1970 118),Z6972,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2778 118),Z7686,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3830⟩⟩,⟨⟨⟨(R u69 Z342 69),Z5065,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u32 Z1432 32),Z6341,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,(R (R Z7148 u55 55) u119 119),Z2223,Z2223⟩,Z3108⟩,⟨⟨Z660,Z5378,Z660,Z660⟩,⟨(R u32 Z1629 32),Z6632,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),(R (R Z7470 u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3394⟩,⟨⟨Z1014,Z5731,Z1014,Z1014⟩,⟨Z1848,Z6848,Z1848,Z1848⟩,⟨(R u113 Z2558 113),Z7597,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3651⟩,⟨⟨(R Z1200 u119 119),Z5980,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R Z2029 u119 119),Z7001,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2885,Z7753,Z2885,Z2885⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4743,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6061,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2083,(R (R Z7032 u55 55) u119 119),Z2083,Z2083⟩,⟨Z2986,Z7781,Z2986,Z2986⟩⟩,⟨⟨(R u74 Z497 74),Z5189,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 Z1503 89),(R (R Z6434 u55 55) u119 119),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2260 48),Z7401,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3155⟩,⟨⟨(R u75 Z768 75),Z5453,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1723,Z6722,Z1723,Z1723⟩,⟨(R u112 Z2430 112),Z7503,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3495⟩,⟨⟨Z1040,Z5780,Z1040,Z1040⟩,⟨Z1874,Z6895,Z1874,Z1874⟩,⟨Z2669,Z7645,Z2669,Z2669⟩,Z3713⟩⟩,⟨⟨⟨Z263,Z4817,Z263,Z263⟩,⟨(R u89 Z1342 89),Z6112,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2139,(R (R Z7091 u55 55) u119 119),Z2139,Z2139⟩,⟨(R Z3023 u51 51),Z7806,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5272,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1547 96),Z6486,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,Z7420,Z2311,Z2311⟩,(R Z3262 u119 119)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5564,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6780,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z7540,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3525⟩,⟨⟨Z1096,Z5836,Z1096,Z1096⟩,⟨(R Z1950 u54 54),Z6945,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7669 u55 55) u119 119),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3771⟩⟩,⟨⟨⟨Z308,Z4923,Z308,Z308⟩,⟨(R u89 (R u75 Z1400 75) 89),Z6168,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u74 Z2180 74),Z7134,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3060,(R (R Z7838 u55 55) u119 119),Z3060,Z3060⟩⟩,⟨⟨Z628,Z5342,Z628,Z628⟩,⟨(R u32 Z1580 32),(R (R Z6586 u55 55) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,Z7451,Z2342,Z2342⟩,Z3335⟩,⟨⟨Z980,Z5706,Z980,Z980⟩,⟨Z1828,Z6816,Z1828,Z1828⟩,⟨(R u113 Z2507 113),Z7571,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3619⟩,⟨⟨Z1148,Z5868,Z1148,Z1148⟩,⟨Z1988,Z6976,Z1988,Z1988⟩,⟨(R u118 Z2782 118),Z7735,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3847⟩⟩,⟨⟨⟨Z359,Z5083,Z359,Z359⟩,⟨(R u96 Z1446 96),Z6354,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2228 75),Z7152,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3114⟩,⟨⟨Z679,Z5387,Z679,Z679⟩,⟨(R u96 Z1644 96),Z6651,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),(R (R Z7475 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3432⟩,⟨⟨Z1018,Z5746,Z1018,Z1018⟩,⟨Z1854,Z6856,Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z7603,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3660⟩,⟨⟨(R u32 Z1215 32),Z5994,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z7006,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2901 49),(R (R Z7763 u55 55) u119 119),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨(R u96 Z1232 96),(R (R Z6014 u55 55) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),(R (R Z7012 u55 55) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2956,Z7768,Z2956,Z2956⟩⟩,⟨⟨Z380,Z5137,Z380,Z380⟩,⟨(R u96 Z1457 96),Z6380,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2234 75),(R (R Z7159 u55 55) u119 119),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3120⟩,⟨⟨(R Z697 u10 10),Z5403,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1649 96),Z6672,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R (R Z7484 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3439⟩,⟨⟨Z1024,Z5751,Z1024,Z1024⟩,⟨Z1860,Z6866,Z1860,Z1860⟩,⟨Z2645,(R (R Z7614 u55 55) u119 119),Z2645,Z2645⟩,Z3668⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4760,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨Z1322,Z6074,Z1322,Z1322⟩,⟨(R u9 Z2093 9),Z7068,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2993 u121 121),(R (R Z7792 u55 55) u119 119),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5211,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u89 Z1510 89),Z6456,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2275 112),(R (R Z7407 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3182 u54 54)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5505,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,Z6729,Z1749,Z1749⟩,⟨(R u112 Z2435 112),Z7509,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3503⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5788,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6932,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2674,Z7651,Z2674,Z2674⟩,Z3724⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4860,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨Z1360,Z6134,Z1360,Z1360⟩,⟨Z2164,Z7109,Z2164,Z2164⟩,⟨Z3043,Z7817,Z3043,Z3043⟩⟩,⟨⟨(R Z590 u11 11),Z5293,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1558 96),Z6539,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,Z7427,Z2326,Z2326⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z931 u81 81),Z5597,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1799,Z6787,Z1799,Z1799⟩,⟨(R u112 Z2479 112),(R (R Z7548 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3568⟩,⟨⟨(R u118 Z1125 118),Z5849,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1957,Z6961,Z1957,Z1957⟩,⟨(R u118 Z2764 118),Z7675,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3797⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5001,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1414 32),Z6320,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2201,Z7139,Z2201,Z2201⟩,⟨Z3099,(R (R Z7850 u55 55) u119 119),Z3099,Z3099⟩⟩,⟨⟨(R u69 Z646 69),Z5368,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u96 Z1603 96),Z6604,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2347,(R (R Z7457 u55 55) u119 119),Z2347,Z2347⟩,Z3357⟩,⟨⟨Z989,Z5715,Z989,Z989⟩,⟨Z1837,Z6823,Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z7577,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩,⟨⟨Z1185,Z5879,Z1185,Z1185⟩,⟨Z2010,Z6993,Z2010,Z2010⟩,⟨Z2840,(R (R Z7744 u55 55) u119 119),Z2840,Z2840⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3881,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z6030,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z7019,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,Z7773,Z2965,Z2965⟩⟩,⟨⟨Z398,Z5160,Z398,Z398⟩,⟨Z1482,Z6402,Z1482,Z1482⟩,⟨(R u48 Z2247 48),(R (R Z7168 u55 55) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3131⟩,⟨⟨Z724,Z5410,Z724,Z724⟩,⟨(R u96 Z1653 96),Z6704,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),Z7488,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3456⟩,⟨⟨Z1031,Z5765,Z1031,Z1031⟩,⟨Z1866,(R (R Z6878 u55 55) u119 119),Z1866,Z1866⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7628 u55 55) u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3699⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4775,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,⟨(R u89 Z1335 89),(R (R Z6088 u55 55) u119 119),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2104 u33 33),Z7075,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2999,Z7796,Z2999,Z2999⟩⟩,⟨⟨(R u75 Z544 75),Z5242,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1522 32),Z6464,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z7411,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u118 Z3193 118)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5540,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1759 u97 97),Z6740,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2461 48),Z7531,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3512⟩,⟨⟨(R u69 Z1071 69),Z5813,(R u69 Z1071 69),(R u69 Z1071 69)⟩,⟨(R u69 Z1912 69),Z6937,(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨Z2679,Z7659,Z2679,Z2679⟩,Z3761⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4875,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u89 Z1388 89),Z6146,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2168,(R (R Z7114 u55 55) u119 119),Z2168,Z2168⟩,⟨(R Z3048 u121 121),Z7822,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u74 Z605 74),Z5305,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1573 32),(R (R Z6556 u55 55) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2332,Z7432,Z2332,Z2332⟩,Z3318⟩,⟨⟨Z936,Z5662,Z936,Z936⟩,⟨(R (R Z1815 u67 67) u97 97),Z6792,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2483 112),(R (R Z7562 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3595⟩,⟨⟨(R u118 Z1131 118),Z5857,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1966 118),(R (R Z6967 u55 55) u119 119),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2775 118),(R (R Z7683 u55 55) u119 119),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3827⟩⟩,⟨⟨⟨Z334,Z5056,Z334,Z334⟩,⟨(R u32 Z1426 32),(R (R Z6334 u55 55) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2217,Z7144,Z2217,Z2217⟩,Z3105⟩,⟨⟨Z654,Z5374,Z654,Z654⟩,⟨(R u96 Z1608 96),Z6622,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),(R (R Z7464 u55 55) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3384⟩,⟨⟨Z993,Z5724,Z993,Z993⟩,⟨Z1845,Z6839,Z1845,Z1845⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7593 u55 55) u119 119),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3645⟩,⟨⟨(R Z1197 u119 119),Z5955,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R Z2026 u119 119),Z6998,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u118 Z2878 118),(R (R Z7750 u55 55) u119 119),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4734,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z6048,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z7024,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2971 u50 50),(R (R Z7778 u55 55) u119 119),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z405,Z5184,Z405,Z405⟩,⟨(R u89 Z1498 89),Z6420,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2254 48),Z7172,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3147⟩,⟨⟨(R u75 Z761 75),Z5416,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1657 96),Z6718,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),(R (R Z7497 u55 55) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3489⟩,⟨⟨Z1037,Z5776,Z1037,Z1037⟩,⟨Z1870,Z6891,Z1870,Z1870⟩,⟨Z2661,Z7632,Z2661,Z2661⟩,Z3706⟩⟩,⟨⟨⟨Z247,Z4799,Z247,Z247⟩,⟨(R u89 (R u74 Z1339 74) 89),Z6096,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7080,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3018,Z7801,Z3018,Z3018⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5267,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1533 32),(R (R Z6477 u55 55) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2306,Z7416,Z2306,Z2306⟩,Z3234⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5561,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6745,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),Z7536,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3519⟩,⟨⟨(R u69 Z1088 69),Z5831,(R u69 Z1088 69),(R u69 Z1088 69)⟩,⟨Z1929,(R (R Z6942 u55 55) u119 119),Z1929,Z1929⟩,⟨(R u49 Z2699 49),Z7664,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3765⟩⟩,⟨⟨⟨Z289,Z4905,Z289,Z289⟩,⟨(R u89 Z1397 89),Z6160,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2172 74),Z7129,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3054,Z7830,Z3054,Z3054⟩⟩,⟨⟨Z622,Z5324,Z622,Z622⟩,⟨(R u32 Z1577 32),Z6572,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,Z7447,Z2338,Z2338⟩,Z3328⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5697,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1820,Z6806,Z1820,Z1820⟩,⟨(R u49 Z2499 49),Z7568,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3616⟩,⟨⟨(R u118 Z1140 118),Z5865,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1972,Z6973,Z1972,Z1972⟩,⟨(R u118 Z2779 118),Z7687,(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3831⟩⟩,⟨⟨⟨Z354,Z5068,Z354,Z354⟩,⟨(R u96 Z1440 96),Z6343,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2224 75),Z7149,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3109⟩,⟨⟨(R u69 Z664 69),Z5379,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u32 Z1636 32),(R (R Z6640 u55 55) u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),Z7471,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3395⟩,⟨⟨Z1015,Z5743,Z1015,Z1015⟩,⟨Z1850,Z6849,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z7598,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3654⟩,⟨⟨Z1201,Z5982,Z1201,Z1201⟩,⟨(R u48 Z2032 48),Z7002,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2891 u119 119),(R (R Z7755 u55 55) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z4746,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6063,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2086,(R (R Z7033 u55 55) u119 119),Z2086,Z2086⟩,⟨Z2987,(R (R Z7783 u55 55) u119 119),Z2987,Z2987⟩⟩,⟨⟨(R u74 Z498 74),Z5192,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u89 Z1504 89),(R (R Z6436 u55 55) u119 119),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2261 48),Z7402,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3156 u121 121)⟩,⟨⟨Z774,Z5459,Z774,Z774⟩,⟨(R (R Z1733 u33 33) u50 50),Z6724,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z7504,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3496⟩,⟨⟨Z1041,Z5784,Z1041,Z1041⟩,⟨Z1879,(R (R Z6897 u55 55) u119 119),Z1879,Z1879⟩,⟨Z2670,Z7646,Z2670,Z2670⟩,Z3715⟩⟩,⟨⟨⟨Z267,Z4818,Z267,Z267⟩,⟨(R u89 (R u74 Z1343 74) 89),Z6114,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2142,Z7097,Z2142,Z2142⟩,⟨Z3031,(R (R Z7813 u55 55) u119 119),Z3031,Z3031⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5277,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1548 96),Z6488,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z7421,Z2312,Z2312⟩,Z3264⟩,⟨⟨Z920,Z5565,Z920,Z920⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6781,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R (R Z7542 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3528⟩,⟨⟨Z1100,Z5837,Z1100,Z1100⟩,⟨Z1951,Z6946,Z1951,Z1951⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7670,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3773⟩⟩,⟨⟨⟨Z309,Z4929,Z309,Z309⟩,⟨(R u89 Z1401 89),Z6294,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u74 Z2182 74),Z7135,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3061,(R (R Z7839 u55 55) u119 119),Z3061,Z3061⟩⟩,⟨⟨(R u9 Z630 9),Z5349,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1599 96),(R (R Z6588 u55 55) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2343,Z7452,Z2343,Z2343⟩,Z3337⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5707,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1830,Z6819,Z1830,Z1830⟩,⟨(R u113 Z2511 113),Z7572,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620⟩,⟨⟨Z1159,Z5869,Z1159,Z1159⟩,⟨Z1990,(R (R Z6978 u55 55) u119 119),Z1990,Z1990⟩,⟨(R u118 Z2783 118),(R (R Z7737 u55 55) u119 119),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3848⟩⟩,⟨⟨⟨Z360,Z5085,Z360,Z360⟩,⟨(R u96 Z1450 96),Z6362,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,(R (R Z7154 u55 55) u119 119),Z2229,Z2229⟩,Z3115⟩,⟨⟨Z680,Z5389,Z680,Z680⟩,⟨(R u96 Z1645 96),(R (R Z6658 u55 55) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z7476,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3433⟩,⟨⟨Z1019,Z5747,Z1019,Z1019⟩,⟨Z1856,Z6857,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z7604,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3661⟩,⟨⟨(R u32 Z1218 32),Z5996,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z7007,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2904 49),(R (R Z7764 u55 55) u119 119),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29012 ok29012)
