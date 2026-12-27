import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s33545 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3359007) (lf 9224137730163476873236) (lf 1106053)) (node (lf 1324114369164197927) (lf 9371756716550672252944) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 117111478853765) (lf 9371864818334892130348) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353181) (lf 945863684692525124) (lf 16980353181) (lf 16980353181))) (node (node (lf 24740957921293) (lf 3260747) (lf 13288128534) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 8043555118842196099096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249052440094493458500) (lf 8043744286519220420662) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 6912794663) (lf 1125974681820774408) (lf 6912794663) (lf 6912794663))) (node (node (lf 82209907429036952849072140) (lf 3506557) (lf 7231889380094826070054) (lf 82209907429036952849072140)) (node (lf 16443154597) (lf 7527046286976412385308) (lf 16443154597) (lf 16443154597)) (node (lf 6107603027) (lf 725157614727577612) (lf 6107603027) (lf 6107603027)) (node (lf 1135043461982748884) (lf 9076536751577721241612) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12550643851) (lf 1144024269602144328) (lf 9002956971651933814852) (lf 12550643851)) (node (lf 12685058205) (lf 9372026940224896368670) (lf 12685058205) (lf 12685058205)) (node (lf 1108004270019068102) (lf 90162369667094) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980549853) (lf 7748398200965493506062) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13221798021) (lf 3506473) (lf 9002920916466635718676) (lf 13221798021)) (node (lf 10920724719606218129416) (lf 9372062961325334003728) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 127008023060679) (lf 9150404811357684154414) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587351) (lf 17248600134) (lf 17114587351) (lf 17114587351))) (node (node (lf 112709673787525) (lf 3391835) (lf 1108019656671526934) (lf 112709673787525)) (node (lf 11745452199) (lf 7600869289869380583448) (lf 11745452199) (lf 11745452199)) (node (lf 8117504253868195217548) (lf 9371909869724328706120) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980418733) (lf 108860778528776) (lf 16980418733) (lf 16980418733))) (node (node (lf 1220629) (lf 918841536031588368) (lf 9224263840848648126502) (lf 1220629)) (node (lf 3825655833) (lf 9371765730346996776988) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158293) (lf 10805673996) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144050661371723958) (lf 9224254819355742208012) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10478164998020239958036) (lf 7600743184681767469072) (lf 9224317901636362715206) (lf 10478164998020239958036)) (node (lf 17114325179) (lf 7527082322370501181480) (lf 17114325179) (lf 17114325179)) (node (lf 14564384921) (lf 1318934) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 9002920913168100835342) (lf 1056895) (lf 1056895)))) (node (node (node (lf 84122371432583) (lf 3473723) (lf 891802890870751254) (lf 84122371432583)) (node (lf 1342130966965354539) (lf 6641539518842936737816) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114912455614661) (lf 9372062977818008420398) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827037) (lf 1126015363751493665) (lf 1827037) (lf 1827037))) (node (node (lf 43433863553039) (lf 3285391) (lf 93469494558756) (lf 43433863553039)) (node (lf 7583703081) (lf 9371846792941266337816) (lf 7583703081) (lf 7583703081)) (node (lf 14966972619) (lf 9372081013107238862932) (lf 14966972619) (lf 14966972619)) (node (lf 139654084739278) (lf 5460875833932270125068) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 117110136348821) (lf 900827138327379996) (lf 7748515309948968140842) (lf 117110136348821)) (node (lf 1531963) (lf 7379472335485979164702) (lf 1531963) (lf 1531963)) (node (lf 134704470319253) (lf 909805198712061966) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445854497302812229816) (lf 134149814779916) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819095695) (lf 7895909104260166680592) (lf 9224480033421971603530) (lf 12819095695)) (node (lf 1056817) (lf 7822347321140702724136) (lf 1056817) (lf 1056817)) (node (lf 138003542139091) (lf 11007172644) (lf 138003542139091) (lf 138003542139091)) (node (lf 3514795) (lf 882786895388655636) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379382255801213173892) (lf 3342661) (lf 891806189405683734) (lf 7379382255801213173892)) (node (lf 11068316686594672508940) (lf 6715371531134182948888) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 58829979623499) (lf 8043699249423435006004) (lf 58829979623499) (lf 58829979623499)) (node (lf 942183) (lf 639585915353808904) (lf 942183) (lf 942183))) (node (node (lf 96217938911367) (lf 3375481) (lf 9224263839749136498724) (lf 96217938911367)) (node (lf 1482805) (lf 6420178592157042720796) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 725160912994074632) (lf 5436416017) (lf 5436416017)) (node (lf 7986896979) (lf 81373255860236) (lf 7986896979) (lf 7986896979))) (node (node (lf 10256777044239291973655) (lf 900827139132686376) (lf 9224317886243199926314) (lf 10256777044239291973655)) (node (lf 1548349) (lf 7379535385880762466334) (lf 1548349) (lf 1548349)) (node (lf 65426781003847) (lf 765693303332282388) (lf 65426781003847) (lf 65426781003847)) (node (lf 139654890217690) (lf 882783596853772302) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 160532187643941) (lf 7527028265980833103888) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105505) (lf 9371729710346070769708) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 882798996258062378) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 9224110708565712601108) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 107762072190996) (lf 1597575)) (node (lf 127004935774343) (lf 7600959357463881646096) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412634141899923931268) (lf 8043735273822407524396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604059) (lf 1098986069003108385) (lf 8523604059) (lf 8523604059))) (node (node (lf 1206988891270283277) (lf 3457357) (lf 945866977925742614) (lf 1206988891270283277)) (node (lf 25841409253391) (lf 6862972505321892069400) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 9372080996614564446262) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 9076536749378697986056) (lf 16577781959) (lf 16577781959))) (node (node (lf 97316511015053) (lf 3441023) (lf 9076563787469136674854) (lf 97316511015053)) (node (lf 1499191) (lf 6641611578635998052380) (lf 1499191) (lf 1499191)) (node (lf 7718232147) (lf 738678858970333196) (lf 7718232147) (lf 7718232147)) (node (lf 1135041811574325428) (lf 7748380185467472363532) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14698143883) (lf 1144046259834699888) (lf 137452107808836) (lf 14698143883)) (node (lf 16980091037) (lf 7527046293573482151976) (lf 16980091037) (lf 16980091037)) (node (lf 5973401685) (lf 93461307203606) (lf 5973401685) (lf 5973401685)) (node (lf 69827243728991) (lf 7453367389375915655182) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 9002956945263654748180) (lf 11208351879)) (node (lf 97318121824393) (lf 6346382606463792283672) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 7822320302841473335342) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114587295) (lf 945866983227408458) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293049477) (lf 3408225) (lf 7231871364596804927524) (lf 95118293049477)) (node (lf 12819226791) (lf 7527091320773662916632) (lf 12819226791) (lf 12819226791)) (node (lf 43435743043599) (lf 9372062994310682837068) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554573095084) (lf 111059801817096) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 5704687637) (lf 878294296514854936) (lf 115459861659686) (lf 5704687637)) (node (lf 3825541145) (lf 7822320292945868685340) (lf 3825541145) (lf 3825541145)) (node (lf 64327135043605) (lf 1157506477624295438) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393817) (lf 9002902897670079692812) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12684861589) (lf 9150269686876188377104) (lf 9076897071433748742214) (lf 12684861589)) (node (lf 12819226783) (lf 7527091329569755938856) (lf 12819226783) (lf 12819226783)) (node (lf 16711885001) (lf 747687700647411745) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 9002956941965119864846) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110511187370119) (lf 3375425) (lf 1098968476816801814) (lf 110511187370119)) (node (lf 102816082649227) (lf 7526983234382605828120) (lf 102816082649227) (lf 102816082649227)) (node (lf 119310502125705) (lf 7379535397975390371892) (lf 119310502125705) (lf 119310502125705)) (node (lf 1826977) (lf 17248977012) (lf 1826977) (lf 1826977))) (node (node (lf 1216014783430770703) (lf 3457393) (lf 7305793448880598712356) (lf 1216014783430770703)) (node (lf 11879702673) (lf 7822347312344609701912) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 9298239996915272777818) (lf 122609439662223) (lf 122609439662223)) (node (lf 139653413453998) (lf 7748272099076415275020) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 954862087519273109) (lf 981891931620196380) (lf 7453376411968333201450) (lf 954862087519273109)) (node (lf 12685107371) (lf 8043555122140730982430) (lf 12685107371) (lf 12685107371)) (node (lf 134704470204565) (lf 9530515470) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827377979483) (lf 9224470992137856385036) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270367) (lf 6346391609265000529936) (lf 9076897078030818508882) (lf 270367)) (node (lf 1564849) (lf 8043735271623384268840) (lf 1564849) (lf 1564849)) (node (lf 138003676356819) (lf 765703206922960934) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211529) (lf 9932292116) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454317793767399556) (lf 3260743) (lf 1098971775351734294) (lf 7379454317793767399556)) (node (lf 11879686315) (lf 7600815246673852039192) (lf 11879686315) (lf 11879686315)) (node (lf 1486246157188972619) (lf 8043708256622689763380) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1876163) (lf 78074452492296) (lf 1876163) (lf 1876163))) (node (node (lf 6420178585566483398790) (lf 3473785) (lf 9076707901557701165092) (lf 6420178585566483398790)) (node (lf 64325524299813) (lf 7526983236581629083676) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948559) (lf 1157516372826439688) (lf 16174948559) (lf 16174948559)) (node (lf 64329148440629) (lf 765688905285681164) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 84628054252200188107210760) (lf 900827139401121836) (lf 9076897056040585953322) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 7822320294045380313118) (lf 8389107771) (lf 8389107771)) (node (lf 65427317907479) (lf 882794047583322132) (lf 65427317907479) (lf 65427317907479)) (node (lf 139654822838458) (lf 9529638926) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 99517413499013) (lf 6715389541134645952528) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 7822230229749414133804) (lf 1663171) (lf 1663171)) (node (lf 8389369933) (lf 945849391041364010) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 7453232284685629177876) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 10000343173) (lf 3211559) (lf 7453376399873705295892) (lf 10000343173)) (node (lf 1035927981128999046) (lf 9371846788543219826704) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 47834058006599) (lf 9372026947921477763116) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604047) (lf 909835981346619425) (lf 8523604047) (lf 8523604047))) (node (node (lf 86321394720907) (lf 3539279) (lf 1126010965704917014) (lf 86321394720907)) (node (lf 97318524510375) (lf 7822203197156533583896) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849485) (lf 9372026955618059157562) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255266859) (lf 93467615510536) (lf 8255266859) (lf 8255266859))) (node (node (lf 97316510998665) (lf 878285499884830736) (lf 107763280150566) (lf 97316510998665)) (node (lf 135802102669479) (lf 7822203199355556839452) (lf 135802102669479) (lf 135802102669479)) (node (lf 981902380739748034) (lf 882782497342234636) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 66528440148023) (lf 7748398199865981878284) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 119857371906186) (lf 5829855753602429288464) (lf 7748542346939895201862) (lf 119857371906186)) (node (lf 4228309023) (lf 6715398561528040243240) (lf 4228309023) (lf 4228309023)) (node (lf 8120901717) (lf 107762944606230) (lf 8120901717) (lf 8120901717)) (node (lf 17114816759) (lf 7453376396575170412558) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1122313) (lf 3440941) (lf 135249863294996) (lf 1122313)) (node (lf 6789194545579406164104) (lf 7379400274593406222360) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453701) (lf 7822347324439237607470) (lf 44535120453701) (lf 44535120453701)) (node (lf 761945) (lf 1157559258209747018) (lf 761945) (lf 761945))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 91270471270436) (lf 7526974222789667537028)) (node (lf 3288719405) (lf 7600896311467144855576) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720590862) (lf 9372062995410194464846) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17114734823) (lf 115457848393736) (lf 17114734823) (lf 17114734823))) (node (node (lf 46732801187861) (lf 878304192119652376) (lf 134151559610406) (lf 46732801187861)) (node (lf 12416639145) (lf 9372026939125384740892) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530437) (lf 738668406630522894) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070710259286072) (lf 111060070252556) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14832607389) (lf 6346382602065745772560) (lf 9002956974950468698186) (lf 14832607389)) (node (lf 516153) (lf 7600959370658021179432) (lf 516153) (lf 516153)) (node (lf 1794139) (lf 882795697723179044) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 135249460641806) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499205) (lf 3506497) (lf 882796790993436694) (lf 110510650499205)) (node (lf 102266125508746) (lf 8043492068447412797464) (lf 102266125508746) (lf 102266125508746)) (node (lf 7969930299079227113608) (lf 7527172400960118521908) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810593) (lf 1157562559563251828) (lf 1810593) (lf 1810593))) (node (node (lf 87420906365063) (lf 3178869) (lf 9002893903664964468772) (lf 87420906365063)) (node (lf 16174686381) (lf 9371900836136794882072) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 9372081028500401651824) (lf 5436465229) (lf 5436465229)) (node (lf 1657395039200477232) (lf 9224011624975863758860) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 3691192343) (lf 878297595452440606) (lf 9224263843047671382058) (lf 3691192343)) (node (lf 12819325099) (lf 7379481342685233922078) (lf 12819325099) (lf 12819325099)) (node (lf 9002984002601856041108) (lf 1107974028549603342) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69827243696187) (lf 7231790287708884205582) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 1319071) (lf 7379409277394614468624) (lf 137455463252086) (lf 1319071)) (node (lf 1548465) (lf 9372026945722454507560) (lf 1548465) (lf 1548465)) (node (lf 138003407855819) (lf 891803996489564198) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178765) (lf 6272631656766815633428) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624254603) (lf 3408201) (lf 909834881834975254) (lf 13624254603)) (node (lf 11611234445) (lf 6420241640352802766872) (lf 11611234445) (lf 11611234445)) (node (lf 981897982156300482) (lf 9371900851529957670964) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1876165) (lf 7231790284410349322248) (lf 1876165) (lf 1876165))) (node (node (lf 7600842271574581174406) (lf 3244411) (lf 9076743930354720194596) (lf 7600842271574581174406)) (node (lf 93091568025198314593222676) (lf 9150296715071022415900) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432081) (lf 945844441561317384) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 945832893064855564) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119309428007049) (lf 900827139937992756) (lf 7748524331441874059332) (lf 119309428007049)) (node (lf 4094009373) (lf 9298059819944828796958) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415303) (lf 945844442366623764) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025499227619420) (lf 90169483231246) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1026915284316102788) (lf 7895981161854204739600) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1459212463857270853) (lf 7822257251347178405932) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853197) (lf 1157559256062263338) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 9076545763175022510100) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 11074117765) (lf 3375401) (lf 9076689878363098628116) (lf 11074117765)) (node (lf 31338833174565) (lf 9371864802941729341456) (lf 31338833174565) (lf 31338833174565)) (node (lf 1468229559387750471) (lf 7600869301964008489006) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 14967070927) (lf 945864782056669254) (lf 14967070927) (lf 14967070927))) (node (node (lf 112710479093899) (lf 3293523) (lf 1126015363751493654) (lf 112710479093899)) (node (lf 11879702695) (lf 9371729699350954491928) (lf 11879702695) (lf 11879702695)) (node (lf 14027432077) (lf 9371873840927309676616) (lf 14027432077) (lf 14027432077)) (node (lf 16175112365) (lf 107761266884616) (lf 16175112365) (lf 16175112365))) (node (node (lf 7674638256168252833928) (lf 878296495001272336) (lf 7453376409769309945894) (lf 7674638256168252833928)) (node (lf 135802505322663) (lf 7822230220953321111580) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 909815644810723340) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 7453367388276404027404) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1286173) (lf 6641512492847125954576) (lf 9224281872839343685702) (lf 1286173)) (node (lf 8523341855) (lf 7822203205952626606120) (lf 8523341855) (lf 8523341855)) (node (lf 8120901657) (lf 111061479538710) (lf 8120901657) (lf 8120901657)) (node (lf 17114783967) (lf 9076689875064563744782) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 40134926082057) (lf 3522863) (lf 9224480003735157653524) (lf 40134926082057)) (node (lf 1400875) (lf 8855139800492854706200) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 9371900848231422787630) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1056857) (lf 17248698450) (lf 1056857) (lf 1056857))) (node (node (lf 7527046286980976582788) (lf 3228003) (lf 7231889378995314442276) (lf 7527046286980976582788)) (node (lf 3288703017) (lf 7600959361861928157208) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 9371909876321398472788) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734767) (lf 134149546344456) (lf 17114734767) (lf 17114734767))) (node (node (lf 99516071190661) (lf 878288799225069596) (lf 9224471006431507546150) (lf 99516071190661)) (node (lf 12416622745) (lf 7379454321087469649950) (lf 12416622745) (lf 12416622745)) (node (lf 134705007206611) (lf 891790796242821134) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775325369) (lf 115458116829196) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 34636696838159) (lf 7379400270195359711248) (lf 135253487173706) (lf 34636696838159)) (node (lf 466993) (lf 7822338313941447966760) (lf 466993) (lf 466993)) (node (lf 12765570287955625001034) (lf 909817295487451172) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3350935) (lf 9224480000436622770190) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187435657) (lf 3195205) (lf 11140382742) (lf 110511187435657)) (node (lf 33538124898317) (lf 9371657641756916432920) (lf 33538124898317) (lf 33538124898317)) (node (lf 972891882211803272) (lf 9371846808334429126708) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105553) (lf 7305541231908302716936) (lf 2105553) (lf 2105553))) (node (node (lf 113810124972175) (lf 3211639) (lf 7748524313849688014884) (lf 113810124972175)) (node (lf 12550856885) (lf 9372062965723380514840) (lf 12550856885) (lf 12550856885)) (node (lf 5436448841) (lf 141303619682337) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 7231790286609372577804) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447000599) (lf 954870333990141982) (lf 9076707904856236048426) (lf 47832447000599)) (node (lf 1532075) (lf 7527082316872943042590) (lf 1532075) (lf 1532075)) (node (lf 48934106587159) (lf 738678859507204116) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204713140443) (lf 81373390077966) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1351717) (lf 7895918111459421437968) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 7379481350381815316524) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029675210) (lf 11140382753) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 7748371182666264117268) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1400971) (lf 3539273) (lf 1107993268392067094) (lf 1400971)) (node (lf 103915460010125) (lf 7527046284777389129752) (lf 103915460010125) (lf 103915460010125)) (node (lf 981897982089117834) (lf 9372062981116543303732) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15369543845) (lf 882780298318888968) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898505) (lf 3375485) (lf 137449960325156) (lf 44531361898505)) (node (lf 12685058213) (lf 7379454319987958022172) (lf 12685058213) (lf 12685058213)) (node (lf 1728595) (lf 17248092168) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 7231862344203410636812) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7969822190145161560200) (lf 1144021519950659638) (lf 111063828348996) (lf 7969822190145161560200)) (node (lf 12685107373) (lf 8855364983772758523934) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068487) (lf 1098966829697499156) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980599029) (lf 9002758783581515202574) (lf 16980599029) (lf 16980599029))) (node (node (lf 30239724216359) (lf 7379481334988652527632) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 9371846803936382615596) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 891820489163980868) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 7453250299084138692628) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1138821) (lf 3490079) (lf 7305793440084505690132) (lf 1138821)) (node (lf 100617059377319) (lf 7527091316375616405520) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907571875973) (lf 7822347323339725979692) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826911) (lf 13153894433) (lf 1826911) (lf 1826911))) (node (node (lf 42333143965709) (lf 3293515) (lf 1098987168514752534) (lf 42333143965709)) (node (lf 1433647) (lf 9371720692151699734552) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493458444) (lf 9371909859828724056118) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2023655) (lf 7453223270889304653832) (lf 2023655) (lf 2023655))) (node (node (lf 82209907429036952849072136) (lf 3359103) (lf 7305676356389798494246) (lf 82209907429036952849072136)) (node (lf 16443154581) (lf 7600833263271384809500) (lf 16443154581) (lf 16443154581)) (node (lf 7718215763) (lf 725160913262510092) (lf 7718215763) (lf 7718215763)) (node (lf 1135043461982748852) (lf 9224110704167666089996) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14698127499) (lf 954875284275494988) (lf 9224317900536851087428) (lf 14698127499)) (node (lf 16980091061) (lf 9372062969021915398174) (lf 16980091061) (lf 16980091061)) (node (lf 1108007568621101254) (lf 90170758299670) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16980549821) (lf 93468018163726) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9597689991) (lf 3522857) (lf 9076707892761608142868) (lf 9597689991)) (node (lf 97318121824421) (lf 9372080975723843518480) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211393151111) (lf 7822257252446690033710) (lf 118211393151111) (lf 118211393151111)) (node (lf 14967038111) (lf 1157559257941311558) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293082253) (lf 3490139) (lf 1126034055449444374) (lf 95118293082253)) (node (lf 105015105904783) (lf 7822230218754297856024) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 9372026963314640552008) (lf 1695823) (lf 1695823)) (node (lf 15369609389) (lf 9002902895471056437256) (lf 15369609389) (lf 15369609389))) (node (node (lf 1946361877) (lf 954870333050617872) (lf 7748542329347709157414) (lf 1946361877)) (node (lf 3825639465) (lf 7379535384781250838556) (lf 3825639465) (lf 3825639465)) (node (lf 64327672045637) (lf 17248124940) (lf 64327672045637) (lf 64327672045637)) (node (lf 1117028512710705334) (lf 7453376395475658784780) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10478164998020239958028) (lf 7822104113566684741648) (lf 134153707094086) (lf 10478164998020239958028)) (node (lf 12819292335) (lf 7600869298665473605672) (lf 12819292335) (lf 12819292335)) (node (lf 14564368585) (lf 2105366) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 9076707889463073259534) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92918464454791) (lf 3506491) (lf 909817289648668694) (lf 92918464454791)) (node (lf 1342130966965370923) (lf 6715326495137909162008) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 119310502125765) (lf 9372080992216517935150) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827033) (lf 1126015366369067090) (lf 1827033) (lf 1827033))) (node (node (lf 43433863667727) (lf 3375473) (lf 9002776810074652622884) (lf 43433863667727)) (node (lf 7583703057) (lf 7600977376260437671960) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 9372026971011221946454) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654084739246) (lf 639588114377064460) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 117110136283269) (lf 927848736091652124) (lf 107763548586026) (lf 117110136283269)) (node (lf 1414164371881812010) (lf 7527046288075924013086) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 134704738771141) (lf 945844441963970574) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153058410315055288) (lf 135249326424076) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14966579343) (lf 8043483056850111528976) (lf 134154512400466) (lf 14966579343)) (node (lf 96718788214909369626001440) (lf 7896134297435675148328) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853203) (lf 17248321572) (lf 14832853203) (lf 14832853203)) (node (lf 3547567) (lf 891794094777614356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454313395251101828) (lf 3162439) (lf 909820588183601174) (lf 7379454313395251101828)) (node (lf 11068316686594672459788) (lf 6862945483724127797272) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486237360290627659) (lf 9371864822732938641460) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 942187) (lf 6272532570977943535624) (lf 942187) (lf 942187))) (node (node (lf 113810124955783) (lf 3408249) (lf 7748542328248197529636) (lf 113810124955783)) (node (lf 31339638464533) (lf 6641539521041959993372) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965201) (lf 1157506477221642248) (lf 7583965201) (lf 7583965201)) (node (lf 8255332435) (lf 9224038646573628030988) (lf 8255332435) (lf 8255332435))) (node (node (lf 1253401) (lf 918841537642201128) (lf 134151828045866) (lf 1253401)) (node (lf 4094124085) (lf 7527109338470707314718) (lf 4094124085) (lf 4094124085)) (node (lf 47834326425623) (lf 765700457271476244) (lf 47834326425623) (lf 47834326425623)) (node (lf 139654890217658) (lf 891790796242731022) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 160532187676709) (lf 7895963147455695224848) (lf 160532187676709) (lf 160532187676709)) (node (lf 9445588753034933305504) (lf 7379508371979579588652) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820749) (lf 891806195512819754) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 6272640663966070390804) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 9002893894868871446548) (lf 1597579)) (node (lf 819750800968704134) (lf 7822320286348798918672) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8412670170696942895236) (lf 9371900847131911159852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087583) (lf 1157559257807093828) (lf 6376087583) (lf 6376087583))) (node (node (lf 1207006483456327693) (lf 3440975) (lf 13556596758) (lf 1207006483456327693)) (node (lf 34637770743823) (lf 7379481339386699038744) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980293) (lf 8043735281518988918842) (lf 13758980293) (lf 13758980293)) (node (lf 16577781927) (lf 9224110701968642834440) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059469) (lf 3473791) (lf 9224137740059081523238) (lf 114908697059469)) (node (lf 65424633159703) (lf 7379481341585722294300) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718264915) (lf 1157515273583230988) (lf 7718264915) (lf 7718264915)) (node (lf 2023543) (lf 91268860657676) (lf 2023543) (lf 2023543))) (node (node (lf 14698373279) (lf 1144050657881211000) (lf 9076897070334237114436) (lf 14698373279)) (node (lf 4228341791) (lf 7600833269868454576168) (lf 4228341791) (lf 4228341791)) (node (lf 8120901719) (lf 93469293232150) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634616894) (lf 7748515294555805351950) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 9076743921558627172372) (lf 13355835527)) (node (lf 101716168335497) (lf 6420169582758764707864) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 9371846805035894243374) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 778329) (lf 13557309514) (lf 778329) (lf 778329))) (node (node (lf 112711552835717) (lf 3440993) (lf 7305658340891777351716) (lf 112711552835717)) (node (lf 11745419407) (lf 7822239225953552613400) (lf 11745419407) (lf 11745419407)) (node (lf 52232104501263) (lf 9372081008709192351820) (lf 52232104501263) (lf 52232104501263)) (node (lf 131956697825452) (lf 9002920909869565952008) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 29139004497941) (lf 878296495538143256) (lf 9002956955159259398182) (lf 29139004497941)) (node (lf 8120639529) (lf 9371846795140289593372) (lf 8120639529) (lf 8120639529)) (node (lf 102762089264516544363790356) (lf 78067540344846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440393785) (lf 9076689873965052117004) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14832345237) (lf 9297843639466133225488) (lf 9224471024023693590598) (lf 14832345237)) (node (lf 17114325167) (lf 7822239234749645635624) (lf 17114325167) (lf 17114325167)) (node (lf 14564270233) (lf 747687708901818404) (lf 14564270233) (lf 14564270233)) (node (lf 2105597) (lf 9076743918260092289038) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261111943) (lf 3408193) (lf 1107975676205760534) (lf 110512261111943)) (node (lf 837765199746654346) (lf 7600770210677578252312) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912455598217) (lf 7527109350565335220276) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810649) (lf 17248993398) (lf 1810649) (lf 1810649))) (node (node (lf 87420906365067) (lf 3482023) (lf 7453367401470543560740) (lf 87420906365067)) (node (lf 16174686383) (lf 7896134288639582126104) (lf 16174686383) (lf 16174686383)) (node (lf 13893165199) (lf 9372026973210245202010) (lf 13893165199) (lf 13893165199)) (node (lf 202318730371152) (lf 78074720927756) (lf 202318730371152) (lf 202318730371152))) (node (node (lf 954862087250813060) (lf 1135014318951071772) (lf 7748524317148222898218) (lf 954862087250813060)) (node (lf 1548475) (lf 8855211861385427648542) (lf 1548475) (lf 1548475)) (node (lf 9003002018649834406084) (lf 17248141326) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827377979451) (lf 9224479999337111142412) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270365) (lf 6420178585559972954128) (lf 9224471030620763357266) (lf 270365)) (node (lf 1564833) (lf 9371900844932887904296) (lf 1564833) (lf 1564833)) (node (lf 14967070931) (lf 1157518573862993958) (lf 14967070931) (lf 14967070931)) (node (lf 3227913) (lf 1107966880112623636) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597722763) (lf 3293511) (lf 1107978974740693014) (lf 9597722763)) (node (lf 95119232770189) (lf 7822176175558769311768) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416455883) (lf 9371873829932193398836) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892547) (lf 9002650693891923230728) (lf 1892547) (lf 1892547))) (node (node (lf 7600770206283894702214) (lf 3506553) (lf 9224281854147646013476) (lf 7600770206283894702214)) (node (lf 64324987297813) (lf 7600770212876601507868) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448465) (lf 765700456466169864) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 882782497342144524) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107194376) (lf 918841537910636588) (lf 9224471008630530801706) (lf 84628054252200188107194376)) (node (lf 4094074925) (lf 7896107270340352737310) (lf 4094074925) (lf 4094074925)) (node (lf 65426780905495) (lf 891801246838079508) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 1107963581577740302) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 7379472327789397770256) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9371756731943835041836) (lf 1728707) (lf 1728707)) (node (lf 6241755165) (lf 11408850977) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 7748380189865518874644) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 11074084997) (lf 3227943) (lf 7748524305053594992660) (lf 11074084997)) (node (lf 1035927981531652230) (lf 7600977371862391160848) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 56630687899719) (lf 9372080991117006307372) (lf 56630687899719) (lf 56630687899719)) (node (lf 6375989279) (lf 909835987185123398) (lf 6375989279) (lf 6375989279))) (node (node (lf 95117487743115) (lf 3162451) (lf 14093533206) (lf 95117487743115)) (node (lf 97318524510351) (lf 7895990173451506008088) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980237) (lf 9372062984415078187066) (lf 13758980237) (lf 13758980237)) (node (lf 7181262891) (lf 9076563770976462258184) (lf 7181262891) (lf 7181262891))) (node (node (lf 114910844559501) (lf 878287698908119056) (lf 9002893904764476096550) (lf 114910844559501)) (node (lf 12819292327) (lf 7379508363183486566428) (lf 12819292327) (lf 12819292327)) (node (lf 117661972979906) (lf 882794047046451212) (lf 117661972979906) (lf 117661972979906)) (node (lf 69826975260759) (lf 93467883945996) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 119859250970780) (lf 6198790635077291409424) (lf 111063962566726) (lf 119859250970780)) (node (lf 8523341879) (lf 7379481348182792060968) (lf 8523341879) (lf 8523341879)) (node (lf 5973385241) (lf 108856349040662) (lf 5973385241) (lf 5973385241)) (node (lf 140204578889919) (lf 7748524301755060109326) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 22541666230281) (lf 3457325) (lf 137448886583316) (lf 22541666230281)) (node (lf 828759099802173604) (lf 7526974227183351070744) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 48933166964805) (lf 8855364992568851546158) (lf 48933166964805) (lf 48933166964805)) (node (lf 761937) (lf 1126010968322555978) (lf 761937) (lf 761937))) (node (node (lf 7527046280383705464964) (lf 3539297) (lf 9002758795676143108132) (lf 7527046280383705464964)) (node (lf 3288719401) (lf 7896044216647034552344) (lf 3288719401) (lf 3288719401)) (node (lf 14027448523) (lf 9372081009808703979598) (lf 14027448523) (lf 14027448523)) (node (lf 16175128783) (lf 9002956938666584981512) (lf 16175128783) (lf 16175128783))) (node (node (lf 86321931657349) (lf 900827138058944536) (lf 135251071254566) (lf 86321931657349)) (node (lf 12416639129) (lf 9372062967922403770396) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771155) (lf 738678859104550926) (lf 134704738771155) (lf 134704738771155)) (node (lf 13872528070710125068344) (lf 9002920912068589207564) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 121506572181645) (lf 6420169578360718196752) (lf 9076743951245441122378) (lf 121506572181645)) (node (lf 516145) (lf 7822320299542938452008) (lf 516145) (lf 516145)) (node (lf 67626206978123) (lf 882795695575695396) (lf 67626206978123) (lf 67626206978123)) (node (lf 3219847) (lf 137448483930126) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92919001325701) (lf 3522881) (lf 891803990382395414) (lf 92919001325701)) (node (lf 102266259726474) (lf 8855148807692109463576) (lf 102266259726474) (lf 102266259726474)) (node (lf 936859236700815496) (lf 7600959377255090946100) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1777873) (lf 5460866824533992112136) (lf 1777873) (lf 1777873))) (node (node (lf 96216999387271) (lf 3277173) (lf 9076680879959936892964) (lf 96216999387271)) (node (lf 11879653521) (lf 8043744270026546003992) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 9372081032898448162936) (lf 5436465225) (lf 5436465225)) (node (lf 1974481) (lf 666609712141336588) (lf 1974481) (lf 1974481))) (node (node (lf 5838675991) (lf 878304192522305566) (lf 7748542331546732412970) (lf 5838675991)) (node (lf 1564859) (lf 7527055295275178770462) (lf 1564859) (lf 1564859)) (node (lf 9003002017000365523092) (lf 1125977980355747854) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827243499579) (lf 7305577264003856629774) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319069) (lf 7526983229984559317008) (lf 9224480056511715786868) (lf 1319069)) (node (lf 1548449) (lf 9372062974519473537064) (lf 1548449) (lf 1548449)) (node (lf 14698569931) (lf 909818394999078950) (lf 14698569931) (lf 14698569931)) (node (lf 3244301) (lf 7231862348601457147924) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171595) (lf 3424585) (lf 945863679390810134) (lf 1171595)) (node (lf 97318390243469) (lf 6641602569237720039448) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 8043744285419708792884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876133) (lf 7748299118475156291592) (lf 1876133) (lf 1876133))) (node (node (lf 7600842271574514024582) (lf 3277179) (lf 9224317882944665042980) (lf 7600842271574514024582)) (node (lf 12416622757) (lf 9297870667660967264284) (lf 12416622757) (lf 12416622757)) (node (lf 16174948553) (lf 1157540562082611208) (lf 16174948553) (lf 16174948553)) (node (lf 13724918087124272185396) (lf 9395421196) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 828750302635262088) (lf 918841538447507508) (lf 108864805060676) (lf 828750302635262088)) (node (lf 8389107757) (lf 9371846796239801221150) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631495) (lf 10805739540) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658288700) (lf 7231871352502177021966) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1026919682362613892) (lf 8043555114444149587984) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 178125984563269) (lf 7527172396562072010796) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353243) (lf 1125993373518610465) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 9224119715764967358484) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 13221601413) (lf 3408169) (lf 9224263830953043476500) (lf 13221601413)) (node (lf 22542605918217) (lf 8043744265628499492880) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468229559387799623) (lf 7822230230848925761582) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 17114587355) (lf 1157540566243360838) (lf 17114587355) (lf 17114587355))) (node (node (lf 112711552835723) (lf 3391829) (lf 16375513110) (lf 112711552835723)) (node (lf 11879702671) (lf 6862999526919656341528) (lf 11879702671) (lf 11879702671)) (node (lf 121509793800333) (lf 7896161336625625464904) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517069) (lf 9076680864566774104072) (lf 16980517069) (lf 16980517069))) (node (node (lf 188437) (lf 878297594512916496) (lf 7748524314949199642662) (lf 188437)) (node (lf 1107989974287311014) (lf 9371756723147742019612) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48933972369477) (lf 945844441829752844) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775308983) (lf 7748515293456293724172) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237020685) (lf 6862873421732043227152) (lf 115462009143366) (lf 51129237020685)) (node (lf 12819325111) (lf 7895990182247599030312) (lf 12819325111) (lf 12819325111)) (node (lf 14564384981) (lf 115459526115350) (lf 14564384981) (lf 14564384981)) (node (lf 17114783935) (lf 9224263827654508593166) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1188972293469110281) (lf 3391797) (lf 747687700647411734) (lf 1188972293469110281)) (node (lf 32438747504683) (lf 6198817661073102192664) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101424440460528091144) (lf 9150548926545760272430) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 729121) (lf 1098993765584617505) (lf 729121) (lf 729121))) (node (node (lf 1171471) (lf 3260771) (lf 7305676355290286866468) (lf 1171471)) (node (lf 3288702993) (lf 7822320290746845429784) (lf 3288702993) (lf 3288702993)) (node (lf 14027448463) (lf 9298140914424935563348) (lf 14027448463) (lf 14027448463)) (node (lf 16174932143) (lf 135249057988616) (lf 16174932143) (lf 16174932143))) (node (node (lf 117110136316053) (lf 878294296783290396) (lf 9224480013630762303526) (lf 117110136316053)) (node (lf 16711622837) (lf 7527028273677414498334) (lf 16711622837) (lf 16711622837)) (node (lf 121510330785941) (lf 891801246435426318) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641107641) (lf 9002956940865608237068) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 52228882882575) (lf 7526974222785304559632) (lf 137452510462026) (lf 52228882882575)) (node (lf 466977) (lf 7896125290236420390952) (lf 466977) (lf 466977)) (node (lf 12765696389844770185298) (lf 945846087204503585) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3416479) (lf 738671705165316116) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261177481) (lf 3227973) (lf 1107976775717404694) (lf 110512261177481)) (node (lf 33538124849165) (lf 6346436649659320827928) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 7600977391653600460852) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 7748263089678137262088) (lf 1712289) (lf 1712289))) (node (node (lf 113811198713999) (lf 3252619) (lf 108862657576996) (lf 113811198713999)) (node (lf 1491124) (lf 9372080980121890029592) (lf 1491124) (lf 1491124)) (node (lf 7583965261) (lf 1157502079175065608) (lf 7583965261) (lf 7583965261)) (node (lf 8255348851) (lf 7305577262904345001996) (lf 8255348851) (lf 8255348851))) (node (node (lf 3691241495) (lf 878296496611885096) (lf 9224281857446180896810) (lf 3691241495)) (node (lf 16845856939) (lf 7822230222052832739358) (lf 16845856939) (lf 16845856939)) (node (lf 65426915254343) (lf 1157515274120101908) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204713140411) (lf 9002677718788222386190) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 29140078370853) (lf 8043492064049366286352) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105529) (lf 7527055302971760164908) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 11141390374) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 90169885884436) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1663115) (lf 3162443) (lf 1126007667169984534) (lf 1663115)) (node (lf 12684992677) (lf 7600833261072361553944) (lf 12684992677) (lf 12684992677)) (node (lf 1679437) (lf 9372080995515052818484) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 909801896485765128) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 3391869) (lf 9076897052742051069988) (lf 44531361882121)) (node (lf 12685058197) (lf 7527028272577902870556) (lf 12685058197) (lf 12685058197)) (node (lf 50033618231379) (lf 1157559253780561928) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 7748371178268217606156) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671595659) (lf 927851487487967304) (lf 9002920942854914785348) (lf 10671595659)) (node (lf 12685107357) (lf 9298086841542593069086) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061571270) (lf 1157559254585868308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245789) (lf 7231889366900686536718) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1324087980348211239) (lf 7527055287578597376016) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125907840344261) (lf 7600977387255553949740) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 891820487016497220) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 7748398204264028389396) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 1597573) (lf 3178789) (lf 7453367392674450538516) (lf 1597573)) (node (lf 96218610196615) (lf 9371765723749927010320) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172896167502018) (lf 8043708252224643252268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087639) (lf 13154394180) (lf 6376087639) (lf 6376087639))) (node (node (lf 42334217707533) (lf 3342667) (lf 1107994367903711254) (lf 42334217707533)) (node (lf 26941189316623) (lf 6641611576436974796824) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052440094493409292) (lf 9372026953419035902006) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1892551) (lf 90169080578056) (lf 1892551) (lf 1892551))) (node (node (lf 82209907429036952849055752) (lf 3383707) (lf 7748398214159633039398) (lf 82209907429036952849055752)) (node (lf 134702322458773) (lf 7822194192156302082076) (lf 134702322458773) (lf 134702322458773)) (node (lf 63228026216531) (lf 1157506477490077708) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982617780) (lf 7231871351402665394188) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14698373277) (lf 963886881576763476) (lf 134153572876356) (lf 14698373277)) (node (lf 12684992669) (lf 9372080983420424912926) (lf 12684992669) (lf 12684992669)) (node (lf 1108007568553951430) (lf 91270269943830) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345000124) (lf 9076563774274997141518) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 9224281845351552991252) (lf 11208302727)) (node (lf 101716168335525) (lf 5829873772398985314328) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466157489772093634) (lf 7527172397661583638574) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17114587343) (lf 1157560357452955718) (lf 17114587343) (lf 17114587343))) (node (node (lf 112710479126669) (lf 3318163) (lf 1126035154961088534) (lf 112710479126669)) (node (lf 11745452175) (lf 9371756720948718764056) (lf 11745452175) (lf 11745452175)) (node (lf 44535523139655) (lf 9372062992111659581512) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980222125) (lf 9224263824355973709832) (lf 16980222125) (lf 16980222125))) (node (node (lf 3557007381) (lf 878287699444989976) (lf 111061815083046) (lf 3557007381)) (node (lf 3825639449) (lf 7822257242551085383708) (lf 3825639449) (lf 3825639449)) (node (lf 51132995510293) (lf 1157559254048997388) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144050110474928310) (lf 7748524300655548481548) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 85837127663781805736230924) (lf 7895891089861657165840) (lf 135253218738246) (lf 85837127663781805736230924)) (node (lf 12819292319) (lf 7822230227550390878248) (lf 12819292319) (lf 12819292319)) (node (lf 16711885013) (lf 141303619682326) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 9224281842053018107918) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110510650499207) (lf 3522875) (lf 945846087204503574) (lf 110510650499207)) (node (lf 102816082665643) (lf 6862900447727854010392) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 7527091336166825705524) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827025) (lf 1126015364221583442) (lf 1827025) (lf 1827025))) (node (node (lf 1216014782356914191) (lf 3408241) (lf 9076563786369625047076) (lf 1216014782356914191)) (node (lf 11879702701) (lf 7896125281440327368728) (lf 11879702701) (lf 11879702701)) (node (lf 13893197967) (lf 9372062999808240975958) (lf 13893197967) (lf 13893197967)) (node (lf 131956832059566) (lf 6272532573176966791180) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 810733705035423876) (lf 954870333855924252) (lf 9076680883258471776298) (lf 810733705035423876)) (node (lf 1414197357364871227) (lf 7822194193255813709854) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 119311307415701) (lf 9529729038) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410180837560) (lf 137448349712396) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 999903581619609742) (lf 9371648630159615164432) (lf 135254024044626) (lf 999903581619609742)) (node (lf 1564861) (lf 9371873823335123632168) (lf 1564861) (lf 1564861)) (node (lf 14832853195) (lf 1098968476816801825) (lf 14832853195) (lf 14832853195)) (node (lf 3383707) (lf 909808493555531796) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7379454317793297612932) (lf 3211591) (lf 945849385739436054) (lf 7379454317793297612932)) (node (lf 97318390292645) (lf 7379454317788934766616) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486246156383649867) (lf 7822347327737772490804) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 194621209395302) (lf 7453124191697502322696) (lf 194621209395302) (lf 194621209395302))) (node (node (lf 113811198697607) (lf 3424633) (lf 111061680865316) (lf 113811198697607)) (node (lf 64325255864357) (lf 6862900449926877265948) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448525) (lf 88519813021704) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 738667307118805004) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 954870334661230632) (lf 135251339690026) (lf 13745439023113)) (node (lf 4094124077) (lf 7822257243650597011486) (lf 4094124077) (lf 4094124077)) (node (lf 65426781003799) (lf 1157518572655034388) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052860663316666) (lf 909805195020648462) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 99517413531813) (lf 9371702673355143708688) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 7527082324569524437036) (lf 1614019) (lf 1614019)) (node (lf 8389369941) (lf 909820594022334506) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 7231871355800711905300) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 106661890015364) (lf 3326245) (lf 9076680871163843870740) (lf 106661890015364)) (node (lf 1035927981531660455) (lf 9150485859658302554128) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8412670172895966150788) (lf 8043744281021662281772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376054863) (lf 1107993268392067105) (lf 6376054863) (lf 6376054863))) (node (node (lf 1207006484530069517) (lf 3457359) (lf 1098989367538040854) (lf 1207006484530069517)) (node (lf 11142112670088899674126) (lf 7527055291976643887128) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 112713566560397) (lf 9371900854828492554298) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 91268592222216) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015049) (lf 3506559) (lf 7305793449980110340134) (lf 97316511015049)) (node (lf 12416639143) (lf 7527055294175667142684) (lf 12416639143) (lf 12416639143)) (node (lf 12470512453668972429395) (lf 747686058225090572) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 69827109511255) (lf 9076545758776975998988) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14698373259) (lf 1144052856904466556) (lf 9224471022924181962820) (lf 14698373259)) (node (lf 8523341883) (lf 7822194198753371848744) (lf 8523341883) (lf 8523341883)) (node (lf 5973401625) (lf 93467145748502) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577273406) (lf 107761669537806) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 9224317874148572020756) (lf 13356032135)) (node (lf 97318121808009) (lf 6641530511643681980440) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 7600977388355065577518) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 778321) (lf 17248632906) (lf 778321) (lf 778321))) (node (node (lf 112711552966797) (lf 3473761) (lf 7453232293481722200100) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 9371765728147973521432) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322848423588720623686) (lf 9371900865823608832078) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 138554572898476) (lf 9076707886164538376200) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 46731190542357) (lf 878297595049787416) (lf 9076743931454231822374) (lf 46731190542357)) (node (lf 8120639513) (lf 7600977378459460927516) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400632852) (lf 88520215674894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872528070710259515448) (lf 9224263826554996965388) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12684861581) (lf 9371630615761105649680) (lf 9224480031222948347974) (lf 12684861581)) (node (lf 17114325151) (lf 9371765736944066543656) (lf 17114325151) (lf 17114325151)) (node (lf 16711884953) (lf 765702107411333156) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 9224317870850037137422) (lf 2105593) (lf 2105593)))) (node (node (node (lf 84122371432581) (lf 3440961) (lf 1125990074983677974) (lf 84122371432581)) (node (lf 102266259734699) (lf 7822131139562495524888) (lf 102266259734699) (lf 102266259734699)) (node (lf 119310502109321) (lf 7600896326860307644468) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810641) (lf 17249026170) (lf 1810641) (lf 1810641))) (node (node (lf 96216999387275) (lf 3506545) (lf 7748515306650433257508) (lf 96216999387275)) (node (lf 11879686313) (lf 9371873814539030609944) (lf 11879686313) (lf 11879686313)) (node (lf 14966972559) (lf 9372063002007264231514) (lf 14966972559) (lf 14966972559)) (node (lf 1657395039200477232) (lf 9002650696090946486284) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 954862087519248516) (lf 1144021518205829148) (lf 108863060230186) (lf 954862087519248516)) (node (lf 16845873339) (lf 9297933719155262193694) (lf 16845873339) (lf 16845873339)) (node (lf 8117540287063797563540) (lf 1098966829294845966) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727732068411) (lf 6124985643284297842702) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 270361) (lf 6641539514444890226704) (lf 9224480037820018114642) (lf 270361)) (node (lf 2105535) (lf 9371909852132142661672) (lf 2105535) (lf 2105535)) (node (lf 14967070923) (lf 882796797234806822) (lf 14967070923) (lf 14967070923)) (node (lf 3293449) (lf 1125981278890541076) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155211) (lf 3342663) (lf 1125993373518610454) (lf 1155211)) (node (lf 11611234469) (lf 7895963151853741735960) (lf 11611234469) (lf 11611234469)) (node (lf 113813212455051) (lf 7896161325630509187124) (lf 113813212455051) (lf 113813212455051)) (node (lf 15436906690) (lf 666607513118081032) (lf 15436906690) (lf 15436906690))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 115459727441956) (lf 7600842263877932630150)) (node (lf 11363464596172608667668) (lf 7895918118056491204636) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027432137) (lf 1157533965012746248) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 891789696731103244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101715094446217) (lf 954870334929666092) (lf 9224480015829785559082) (lf 101715094446217)) (node (lf 4094074909) (lf 8043681222930297585694) (lf 4094074909) (lf 4094074909)) (node (lf 119311441748167) (lf 909815645347594260) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084797) (lf 1125977980355657742) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 810742502202318980) (lf 7527046280379342618640) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1613893) (lf 7527109346167288709164) (lf 1613893) (lf 1613893)) (node (lf 8389369885) (lf 17248370730) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 91269397528596) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 13221568645) (lf 3309863) (lf 108861583835156) (lf 13221568645)) (node (lf 1384489) (lf 7896125277042280857616) (lf 1384489) (lf 1384489)) (node (lf 1468220762757857351) (lf 7379508373079091216430) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 945864778902454305) (lf 8523603999) (lf 8523603999))) (node (node (lf 112709673787531) (lf 3195219) (lf 1098993765584617494) (lf 112709673787531)) (node (lf 11879702699) (lf 8043564126041450856472) (lf 11879702699) (lf 11879702699)) (node (lf 14027432133) (lf 7822338331533634011208) (lf 14027432133) (lf 14027432133)) (node (lf 16980517093) (lf 9224137723566407106568) (lf 16980517093) (lf 16980517093))) (node (node (lf 7674638256168252850316) (lf 878288798419763216) (lf 9076680881059448520742) (lf 7674638256168252850316)) (node (lf 16577454263) (lf 7527082315773431414812) (lf 16577454263) (lf 16577454263)) (node (lf 119860996235458) (lf 882782501436162060) (lf 119860996235458) (lf 119860996235458)) (node (lf 69826975031351) (lf 9076563773175485513740) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119859250954378) (lf 6346364587667236257808) (lf 9002920943954426413126) (lf 119859250954378)) (node (lf 4228243487) (lf 7527055300772736909352) (lf 4228243487) (lf 4228243487)) (node (lf 8120901705) (lf 108862456250390) (lf 8120901705) (lf 8120901705)) (node (lf 17114816735) (lf 108861181181966) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 40133852274697) (lf 3506477) (lf 9076897043945958047764) (lf 40133852274697)) (node (lf 828759099802173576) (lf 7600761203478323494936) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 40136939708425) (lf 9298086850338686091310) (lf 40136939708425) (lf 40136939708425)) (node (lf 761889) (lf 14093533217) (lf 761889) (lf 761889))) (node (node (lf 7527046286980976582794) (lf 3162467) (lf 9076545771971115532324) (lf 7527046286980976582794)) (node (lf 3288719377) (lf 8855274908481676066840) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 8855401042256591503444) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175128751) (lf 9076743914961557405704) (lf 16175128751) (lf 16175128751))) (node (node (lf 99516339658901) (lf 954870333587488792) (lf 137450094542886) (lf 99516339658901)) (node (lf 16711622839) (lf 9372080982320913285148) (lf 16711622839) (lf 16711622839)) (node (lf 119311307530389) (lf 765700456868823054) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775554777) (lf 9076707888363561631756) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8117414157133615890572) (lf 6715317483540607893520) (lf 9224317903835385970762) (lf 8117414157133615890572)) (node (lf 516129) (lf 9371846801737359360040) (lf 516129) (lf 516129)) (node (lf 52232909905995) (lf 891802890870751265) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 9076897040647423164430) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187370117) (lf 3547567) (lf 909818389160312854) (lf 110511187370117)) (node (lf 1417261) (lf 9150296712871999160344) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 7822320306140008218676) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2105561) (lf 630578716099051528) (lf 2105561) (lf 2105561))) (node (node (lf 113809185431687) (lf 3309941) (lf 9224254832549881741348) (lf 113809185431687)) (node (lf 16174686377) (lf 9371909843336049639448) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 88520619204628) (lf 7583965263) (lf 7583965263)) (node (lf 1974449) (lf 6051198665889813790732) (lf 1974449) (lf 1974449))) (node (node (lf 30238650343447) (lf 900827138461597726) (lf 111062083518506) (lf 30238650343447)) (node (lf 16845889723) (lf 7822203200455068467230) (lf 16845889723) (lf 16845889723)) (node (lf 9003002018649834291348) (lf 88520618328084) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 114248065300118170422165562) (lf 7453151216593801478158) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1319065) (lf 7600770206279531741200) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 9372080988917983051816) (lf 2105533) (lf 2105533)) (node (lf 16846119123) (lf 945847192018108454) (lf 16846119123) (lf 16846119123)) (node (lf 3293453) (lf 7305649324896429572116) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11476787339) (lf 3457353) (lf 13153894422) (lf 11476787339)) (node (lf 11879686309) (lf 6862963498122637312024) (lf 11879686309) (lf 11879686309)) (node (lf 927853687049044106) (lf 9371909858729212428340) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16443547845) (lf 81372987424776) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3309947) (lf 134151425392676) (lf 1187857)) (node (lf 12416622741) (lf 9371657643955939688476) (lf 12416622741) (lf 12416622741)) (node (lf 14027399313) (lf 9127075848) (lf 14027399313) (lf 14027399313)) (node (lf 13724936101522781667380) (lf 1107962482066112524) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 972878685320454292) (lf 954870335466537012) (lf 9076689904751377694788) (lf 972878685320454292)) (node (lf 8389107741) (lf 7600977379558972555294) (lf 8389107741) (lf 8389107741)) (node (lf 135804653068499) (lf 17248190484) (lf 135804653068499) (lf 135804653068499)) (node (lf 14020102025499227422780) (lf 7748380186566983991310) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1026919682631049348) (lf 9150359758868735950864) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 178126521434181) (lf 7600959372857044434988) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853149) (lf 1125993376136511530) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 7231889370199221420052) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 11074183301) (lf 3424553) (lf 7748542319452104507412) (lf 11074183301)) (node (lf 89462576903014139050622984) (lf 9371909838938003128336) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 118211393167559) (lf 9371756733043346669614) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 13288128545) (lf 14967070879) (lf 14967070879))) (node (node (lf 86321394720901) (lf 3424597) (lf 16509747222) (lf 86321394720901)) (node (lf 105015105904807) (lf 7379508360984463310872) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758931085) (lf 8043735289215570313288) (lf 13758931085) (lf 13758931085)) (node (lf 16980517037) (lf 7453376393276635529224) (lf 16980517037) (lf 16980517037))) (node (node (lf 679957) (lf 878304191582781456) (lf 108862791794726) (lf 679957)) (node (lf 1515577) (lf 7379517370382741323804) (lf 1515577) (lf 1515577)) (node (lf 64327135158341) (lf 1157540562351046668) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310192311) (lf 107761535320076) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478020867438799912972) (lf 7379382255796850196496) (lf 9002956972751445442630) (lf 10478020867438799912972)) (node (lf 12819325103) (lf 9371729708147047514152) (lf 12819325103) (lf 12819325103)) (node (lf 14564384969) (lf 141301337702422) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 7748542316153569624078) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1188989886728896521) (lf 3424565) (lf 765702099425329174) (lf 1188989886728896521)) (node (lf 58827026571307) (lf 6346391613663047041048) (lf 58827026571307) (lf 58827026571307)) (node (lf 12101460473106039095304) (lf 9371909855430677545006) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 663585) (lf 1157559258746617938) (lf 663585) (lf 663585))) (node (node (lf 25840603766799) (lf 3309923) (lf 7453250307880231714852) (lf 25840603766799)) (node (lf 7583703085) (lf 7896107267041817853976) (lf 7583703085) (lf 7583703085)) (node (lf 13893198023) (lf 9371927890719907987540) (lf 13893198023) (lf 13893198023)) (node (lf 15503843503) (lf 137448081276936) (lf 15503843503) (lf 15503843503))) (node (node (lf 99516339626117) (lf 878296495806578716) (lf 7305793452179133595690) (lf 99516339626117)) (node (lf 16711622825) (lf 9371702681051725103134) (lf 16711622825) (lf 16711622825)) (node (lf 134704470319301) (lf 909805195020738574) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410315284696) (lf 9076743917160580661260) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10551960982613844549654) (lf 7600761199080276983824) (lf 9076897073632771997770) (lf 10551960982613844549654)) (node (lf 1056825) (lf 8043699242826365239336) (lf 1056825) (lf 1056825)) (node (lf 12765696389844770185290) (lf 945846092506480676) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3449251) (lf 747678904554274836) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261243017) (lf 3260741) (lf 1125991174495322134) (lf 110512261243017)) (node (lf 90671650296583557193433100) (lf 6420223625954293252120) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 50033081294923) (lf 7822338320538517733428) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 76974940848136) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113810124955787) (lf 3277175) (lf 9002902910864219226148) (lf 113810124955787)) (node (lf 1523892) (lf 6198817663272125448220) (lf 1523892) (lf 1523892)) (node (lf 5436448785) (lf 725157614459142152) (lf 5436448785) (lf 5436448785)) (node (lf 7852679251) (lf 7453151215494289850380) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838725143) (lf 878300894658461736) (lf 115460130095146) (lf 5838725143)) (node (lf 2056379) (lf 7379517371482252951582) (lf 2056379) (lf 2056379)) (node (lf 48934106488855) (lf 747686058761961492) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105067032763) (lf 9076464695083194810382) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1315079681447624741) (lf 9297870661063897497616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1450145) (lf 7600842279266732589100) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 17248337958) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 9002749779680795328532) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13624500363) (lf 3195211) (lf 909835981346619414) (lf 13624500363)) (node (lf 11611185293) (lf 7822194189957278826520) (lf 11611185293) (lf 11611185293)) (node (lf 42336231399437) (lf 9371846809433940754486) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798663) (lf 945830694041600008) (lf 7986798663) (lf 7986798663))) (node (node (lf 82208726765350394861289480) (lf 3416479) (lf 9224471005331995918372) (lf 82208726765350394861289480)) (node (lf 16443220149) (lf 6641602571436743295004) (lf 16443220149) (lf 16443220149)) (node (lf 63227757764691) (lf 1157560353292206088) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104664330421) (lf 90169349013516) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12550660253) (lf 954873085252239432) (lf 9224281871739832057924) (lf 12550660253)) (node (lf 16980091067) (lf 9371900839435329765406) (lf 16980091067) (lf 16980091067)) (node (lf 999917878962176198) (lf 1107974028952256532) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16980599005) (lf 7305676343195658960910) (lf 16980599005) (lf 16980599005))) (node (node (lf 1324114368627277863) (lf 7600842263873569800208) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 112713432342661) (lf 7822338316140471222316) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353229) (lf 909834887673495620) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 93468420816916) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 1138823) (lf 3195173) (lf 7748515297854340235284) (lf 1138823)) (node (lf 127005875314855) (lf 7527172381168909221904) (lf 127005875314855) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 9371873825534146887724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376087631) (lf 17248583748) (lf 6376087631) (lf 6376087631))) (node (node (lf 42334217805837) (lf 3391821) (lf 1126008766681628694) (lf 42334217805837)) (node (lf 34637770743847) (lf 6715398552731947221016) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432139) (lf 9372062982216054931510) (lf 14027432139) (lf 14027432139)) (node (lf 1892519) (lf 9002749773083725561864) (lf 1892519) (lf 1892519))) (node (node (lf 79724190736521) (lf 3408255) (lf 93469628776486) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 9371720694350722990108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107619411) (lf 88520081457164) (lf 6107619411) (lf 6107619411)) (node (lf 1117027413064843444) (lf 7305658327697637818380) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12550660235) (lf 1144031966183538774) (lf 135253084520516) (lf 12550660235)) (node (lf 16980091053) (lf 7379472340983537303592) (lf 16980091053) (lf 16980091053)) (node (lf 1777753) (lf 141298384551958) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 9224137726864941989902) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 115458653700116) (lf 13355786375)) (node (lf 92919941079177) (lf 6198808653873847435288) (lf 92919941079177) (lf 92919941079177)) (node (lf 7896134315035445444742) (lf 7600959373956556062766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14966972575) (lf 1126008766681628705) (lf 14966972575) (lf 14966972575))) (node (node (lf 112711552868493) (lf 3375457) (lf 6272640672762163413028) (lf 112711552868493)) (node (lf 105015105872015) (lf 7379517368183718068248) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534087) (lf 9372081006510169096264) (lf 52232104534087) (lf 52232104534087)) (node (lf 138554573095116) (lf 7748542312855034740744) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 5704491029) (lf 878288798956634136) (lf 9076707902657212792870) (lf 5704491029)) (node (lf 8120639541) (lf 7527172387765978988572) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045589) (lf 725160913396727822) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 108861046964236) (lf 2039929) (lf 2039929))) (node (node (lf 10537312397) (lf 8043465042451602014224) (lf 137452242026566) (lf 10537312397)) (node (lf 17114325175) (lf 7896017203845363302440) (lf 17114325175) (lf 17114325175)) (node (lf 14564368537) (lf 141303753916438) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 115458251046926) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92919001325703) (lf 3350935) (lf 11006148630) (lf 92919001325703)) (node (lf 96218878664843) (lf 7379409281792660979736) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455614601) (lf 9371765743541136310324) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105567) (lf 16375881844) (lf 2105567) (lf 2105567))) (node (node (lf 1216014783430656015) (lf 3441009) (lf 9224137738959569895460) (lf 1216014783430656015)) (node (lf 11879702697) (lf 9371864807339775852568) (lf 11879702697) (lf 11879702697)) (node (lf 14966972615) (lf 9372081014206750490710) (lf 14966972615) (lf 14966972615)) (node (lf 139654084542638) (lf 7453124193896525578252) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 954848893111279748) (lf 963877533110681628) (lf 9224254835848416624682) (lf 954848893111279748)) (node (lf 11585104751533025091626) (lf 7895981169550786134046) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 134705007206597) (lf 10805690382) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 9076897039547911536652) (lf 2056315) (lf 2056315))) (node (node (lf 1318945) (lf 6198817656675055681552) (lf 137453047332946) (lf 1318945)) (node (lf 1564857) (lf 7896161319033439420456) (lf 1564857) (lf 1564857)) (node (lf 122610245066955) (lf 1157559255659610148) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 945837291111366676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454317793767399558) (lf 3227975) (lf 11408850966) (lf 7379454317793767399558)) (node (lf 97318390292621) (lf 7527028270378879615000) (lf 97318390292621) (lf 97318390292621)) (node (lf 1486246157188956235) (lf 7896134304032744914996) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1892581) (lf 7748272096877392019464) (lf 1892581) (lf 1892581))) (node (node (lf 113811198828687) (lf 3449251) (lf 9002920925262728740900) (lf 113811198828687)) (node (lf 33538661720085) (lf 7379409283991684235292) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448521) (lf 738678858701897736) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867123) (lf 747674506507763724) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 84628054252200188107210772) (lf 878300894926897196) (lf 137450362978346) (lf 84628054252200188107210772)) (node (lf 4094124061) (lf 7600959365160463040542) (lf 4094124061) (lf 4094124061)) (node (lf 52232641372183) (lf 882786895388745748) (lf 52232641372183) (lf 52232641372183)) (node (lf 138555311210682) (lf 945833992576483342) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 125906229469349) (lf 6420241635954756255760) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 7600869300864496861228) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 945849385739436065) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 7305658332095684329492) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 9463472261) (lf 3162407) (lf 9224254823753788719124) (lf 9463472261)) (node (lf 1035923583082487942) (lf 9298059812248247402512) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 1126007669787672644) (lf 8523604055) (lf 8523604055))) (node (node (lf 1207006484530167821) (lf 3490127) (lf 1107996566926999574) (lf 1207006484530167821)) (node (lf 11142112670088899641358) (lf 7600842268271616311320) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832738507) (lf 8855419042361449857082) (lf 14832738507) (lf 14832738507)) (node (lf 8255266891) (lf 7453250292487068925960) (lf 8255266891) (lf 8255266891))) (node (node (lf 114908697059465) (lf 3539327) (lf 7748515307749944885286) (lf 114908697059465)) (node (lf 16577405111) (lf 7600842270470639566876) (lf 16577405111) (lf 16577405111)) (node (lf 120410953392339) (lf 765700456734605324) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511223) (lf 7453250294686092181516) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 102265185861770) (lf 5756068777307456864272) (lf 9224480030123436720196) (lf 102265185861770)) (node (lf 4228309039) (lf 7895981175048344272936) (lf 4228309039) (lf 4228309039)) (node (lf 5973385289) (lf 107756703195158) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893308837950) (lf 9224254820455253835790) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 891803995215036551) (lf 3391789) (lf 134150351650836) (lf 891803995215036551)) (node (lf 101716168319113) (lf 6862891440528599253016) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 7822338317239982850094) (lf 1646665) (lf 1646665)) (node (lf 778273) (lf 1098989367538040865) (lf 778273) (lf 778273))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 7748380198661611896868) (lf 6346382602072256233604)) (node (lf 1450033) (lf 7379535382582227583000) (lf 1450033) (lf 1450033)) (node (lf 12322848423588720623630) (lf 9372026966613175435342) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 138553767592108) (lf 9224281838754483224584) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 46732801155093) (lf 878300893584719896) (lf 9224317884044176670758) (lf 46732801155093)) (node (lf 12416639157) (lf 8043744272225569259548) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400518164) (lf 141296773808142) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950812216) (lf 7748542315054057996300) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14832345229) (lf 5829873768000938803216) (lf 115462277578826) (lf 14832345229)) (node (lf 516157) (lf 7527172394363048755240) (lf 516157) (lf 516157)) (node (lf 9150562459341049888920) (lf 882795691481792545) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105585) (lf 134149948997646) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92918464454789) (lf 3473729) (lf 765703198936973334) (lf 92918464454789)) (node (lf 95669055742090) (lf 7895918115857467949080) (lf 95669055742090) (lf 95669055742090)) (node (lf 972891882211819716) (lf 7822257255745224917044) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2105565) (lf 1126034055449444385) (lf 2105565) (lf 2105565))) (node (node (lf 113809185431691) (lf 3539313) (lf 107763145932836) (lf 113809185431691)) (node (lf 11879686289) (lf 7896161310237346398232) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 9372063014101892137072) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657395039200477232) (lf 9076437672385918910476) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 2080579607) (lf 878296495940796446) (lf 9076689890457726533674) (lf 2080579607)) (node (lf 16845873339) (lf 9371720695450234617886) (lf 16845873339) (lf 16845873339)) (node (lf 9003002018649834406036) (lf 1157559254183215118) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727731871803) (lf 6272559595874242691086) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270353) (lf 6862900443329807499280) (lf 135256305746036) (lf 270353)) (node (lf 1548473) (lf 8855419032465845207080) (lf 1548473) (lf 1548473)) (node (lf 16846151899) (lf 891803990382395425) (lf 16846151899) (lf 16846151899)) (node (lf 3326217) (lf 6125057704176870785044) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11476770955) (lf 3375433) (lf 891820483057057814) (lf 11476770955)) (node (lf 12684992683) (lf 9371702677753190219800) (lf 12684992683) (lf 12684992683)) (node (lf 120410282221707) (lf 8043735278220454035508) (lf 120410282221707) (lf 120410282221707)) (node (lf 2007269) (lf 6051198663690790535176) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574581174410) (lf 3219847) (lf 9002956954059747770404) (lf 7600842271574581174410)) (node (lf 11363716799950966136852) (lf 8855148809891132719132) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16174948557) (lf 909815644542287880) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 909804095509020684) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119307280490633) (lf 981891932693938220) (lf 7453376426261984362564) (lf 119307280490633)) (node (lf 8389107765) (lf 9150485867354883948574) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415315) (lf 945837291111456788) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329235005) (lf 7748371179367729233934) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1026919682631073957) (lf 7600833256674315042832) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 46734412161093) (lf 7600896322462261133356) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 1098971775351734305) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 9002758786880050085908) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 10000375941) (lf 3326247) (lf 9002902902068126203924) (lf 10000375941)) (node (lf 26940786663461) (lf 9150503874056812068880) (lf 26940786663461) (lf 26940786663461)) (node (lf 1468229558850879559) (lf 7527082325669036064814) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 14967070935) (lf 945864784204152902) (lf 14967070935) (lf 14967070935))) (node (node (lf 95118293049483) (lf 3277139) (lf 1108000964973576214) (lf 95118293049483)) (node (lf 97318524477583) (lf 8855220865286147522584) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 9371864833728054919240) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175112397) (lf 7748515291257270468616) (lf 16175112397) (lf 16175112397))) (node (node (lf 7674638256168252850312) (lf 878294295977984016) (lf 9224254833649393369126) (lf 7674638256168252850312)) (node (lf 16577388711) (lf 7600869292068403839004) (lf 16577388711) (lf 16577388711)) (node (lf 119861130453186) (lf 891801246301208588) (lf 119861130453186) (lf 119861130453186)) (node (lf 113039213249465437307715638) (lf 9224137725765430362124) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 119859250970762) (lf 6420151563962208682000) (lf 9076707920249398837318) (lf 119859250970762)) (node (lf 8523341871) (lf 7600842277067709333544) (lf 8523341871) (lf 8523341871)) (node (lf 5973286937) (lf 141300532297750) (lf 5973286937) (lf 5973286937)) (node (lf 17114816703) (lf 9002902898769591320590) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 40134926016521) (lf 3359023) (lf 9224470996535902896148) (lf 40134926016521)) (node (lf 828759099802157192) (lf 7895909108658213191704) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12101460473106039095364) (lf 8043735274921919152174) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 729169) (lf 14094180434) (lf 729169) (lf 729169))) (node (node (lf 7527046286980775231620) (lf 3195235) (lf 9224119724561060380708) (lf 7527046286980775231620)) (node (lf 7583703087) (lf 7527172385566955733016) (lf 7583703087) (lf 7583703087)) (node (lf 14027448519) (lf 9298122900026426048596) (lf 14027448519) (lf 14027448519)) (node (lf 17114734799) (lf 9224317867551502254088) (lf 17114734799) (lf 17114734799))) (node (node (lf 117108525703317) (lf 963877532842246168) (lf 9076897053841562697766) (lf 117108525703317)) (node (lf 12416622761) (lf 6346436652957855711262) (lf 12416622761) (lf 12416622761)) (node (lf 121510330785989) (lf 882794047180668942) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554745) (lf 9224281840953506480140) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1302559) (lf 6862891436130552741904) (lf 134153975529546) (lf 1302559)) (node (lf 499745) (lf 7600977385056530694184) (lf 499745) (lf 499745)) (node (lf 67626072694859) (lf 891802896977936420) (lf 67626072694859) (lf 67626072694859)) (node (lf 3318163) (lf 9224470993237368012814) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001391241) (lf 3178821) (lf 945847186716147734) (lf 92919001391241)) (node (lf 24741897609229) (lf 9297870665461944008728) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211819656) (lf 8043681235024925491252) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1777825) (lf 6051162634893771505672) (lf 1777825) (lf 1777825))) (node (node (lf 96217938927759) (lf 3162487) (lf 7453376408669798318116) (lf 96217938927759)) (node (lf 16174686353) (lf 9372026936926361485336) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 2105377) (lf 5436465169) (lf 5436465169)) (node (lf 16174948529) (lf 6124985642184786214924) (lf 16174948529) (lf 16174948529))) (node (node (lf 47830836387863) (lf 918841536971112478) (lf 9002920928561263624234) (lf 47830836387863)) (node (lf 16845889723) (lf 9371729702649489375262) (lf 16845889723) (lf 16845889723)) (node (lf 1761367) (lf 738671705165406228) (lf 1761367) (lf 1761367)) (node (lf 114248139087094465260372026) (lf 7748299121773691174926) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1319057) (lf 7822131135164449013776) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 6641611587432091074604) (lf 1515697) (lf 1515697)) (node (lf 16846119115) (lf 1157540564095877158) (lf 16846119115) (lf 16846119115)) (node (lf 3326221) (lf 7453223277486374420500) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13624270987) (lf 3490121) (lf 1098986069003108374) (lf 13624270987)) (node (lf 11879686285) (lf 7379472332187444281368) (lf 11879686285) (lf 11879686285)) (node (lf 981896882577490058) (lf 9372026952319524274228) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16443547813) (lf 738665108095549448) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3342715) (lf 135250937036836) (lf 9346855575561)) (node (lf 16443187381) (lf 6641584557038233780252) (lf 16443187381) (lf 16443187381)) (node (lf 16174948497) (lf 10805641224) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 1125976880844029964) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 972878685320454280) (lf 981891933230809140) (lf 9224263857341322543172) (lf 972878685320454280)) (node (lf 12685107381) (lf 7896125284738862252062) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164807) (lf 1098959680723755028) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025498824769596) (lf 91268994875406) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1368103) (lf 9371720687753653223440) (lf 1368103) (lf 1368103)) (node (lf 178126521466949) (lf 7822320301741961707564) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832804045) (lf 891820483057057825) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 7305676346494193844244) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 13221666949) (lf 3457321) (lf 111060607123476) (lf 13221666949)) (node (lf 10920724719606218145800) (lf 9372026932528314974224) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 113812943986823) (lf 7896026214343152943150) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967038159) (lf 13288874054) (lf 14967038159) (lf 14967038159))) (node (node (lf 95117487743109) (lf 3359067) (lf 16778215446) (lf 95117487743109)) (node (lf 96218744414351) (lf 7527082313574408159256) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738445) (lf 9371900862525073948744) (lf 14832738445) (lf 14832738445)) (node (lf 16174915757) (lf 7748524298456525225992) (lf 16174915757) (lf 16174915757))) (node (node (lf 679959) (lf 900827137522073616) (lf 9076689888258703278118) (lf 679959)) (node (lf 3825655861) (lf 7822239228152575868956) (lf 3825655861) (lf 3825655861)) (node (lf 46734814781461) (lf 9395511308) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371723990) (lf 9076680866765797359628) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10478164982626875768844) (lf 7526956208386795044880) (lf 9076743949046417866822) (lf 10478164982626875768844)) (node (lf 12819325087) (lf 7379508369780556333096) (lf 12819325087) (lf 12819325087)) (node (lf 16711885015) (lf 270358) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 111060204470286) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188989886728962057) (lf 3359035) (lf 882795691481792534) (lf 1188989886728962057)) (node (lf 1342130966160048171) (lf 6420178589958019465240) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 12101460473106039078920) (lf 9372026949020989390894) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 106390194915959185433296928) (lf 1157560358258262098) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43432789811215) (lf 3342691) (lf 7748398213060121411620) (lf 43432789811215)) (node (lf 3288670225) (lf 9298059816646293913624) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 9372026969911710318676) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114456239) (lf 9224470989938833129480) (lf 17114456239) (lf 17114456239))) (node (node (lf 117108525670533) (lf 878300893853155356) (lf 7453367404769078444074) (lf 117108525670533)) (node (lf 16711622809) (lf 6862963501421172195358) (lf 16711622809) (lf 16711622809)) (node (lf 117112149942421) (lf 909815644944941070) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284664) (lf 9224317869750525509644) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10551960982613844549646) (lf 7822122127965194256400) (lf 9224471026222716846154) (lf 10551960982613844549646)) (node (lf 401441) (lf 9371864816135868874792) (lf 401441) (lf 401441)) (node (lf 121510733439179) (lf 11006148641) (lf 121510733439179) (lf 121510733439179)) (node (lf 3482023) (lf 765693303332192276) (lf 3482023) (lf 3482023)))) (node (node (node (lf 6198790635083801870468) (lf 3293509) (lf 882798990016725014) (lf 6198790635083801870468)) (node (lf 11068316686594672508964) (lf 6641584554839210524696) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 58829174317131) (lf 7896125296833490157620) (lf 58829174317131) (lf 58829174317131)) (node (lf 876647) (lf 9076428662987640897544) (lf 876647) (lf 876647))) (node (node (lf 113811198697611) (lf 3309943) (lf 9076689887159191650340) (lf 113811198697611)) (node (lf 1523894) (lf 6346391615862070296604) (lf 1523894) (lf 1523894)) (node (lf 7583965257) (lf 1157503178686709768) (lf 7583965257) (lf 7583965257)) (node (lf 8255365235) (lf 7748299120674179547148) (lf 8255365235) (lf 8255365235))) (node (node (lf 5838921751) (lf 878301994170105896) (lf 9076743933653255077930) (lf 5838921751)) (node (lf 16845856939) (lf 7527091324072197799966) (lf 16845856939) (lf 16845856939)) (node (lf 52232641470487) (lf 1157516373631746068) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204578660539) (lf 9224038647673139658766) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 160531650773029) (lf 9371657637358869921808) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105521) (lf 7822203208151649861676) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 1125991174495322145) (lf 8389369947) (lf 8389369947)) (node (lf 3293455) (lf 9076536755975767752724) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1155085) (lf 3244363) (lf 945864778902454294) (lf 1155085)) (node (lf 12684992653) (lf 7895981166252251250712) (lf 12684992653) (lf 12684992653)) (node (lf 44535388872717) (lf 9371900852629469298742) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798631) (lf 9126985736) (lf 7986798631) (lf 7986798631))) (node (node (lf 82209907356971112272592904) (lf 3441021) (lf 9224480012531250675748) (lf 82209907356971112272592904)) (node (lf 12148056213) (lf 7379472334386467536924) (lf 12148056213) (lf 12148056213)) (node (lf 5839167571) (lf 639588115115261964) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 9002749775282748817420) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14698143901) (lf 1080973874818842696) (lf 115461874925636) (lf 14698143901)) (node (lf 12685058221) (lf 8043744273325080887326) (lf 12685058221) (lf 12685058221)) (node (lf 1108007568621101266) (lf 1125988427461771284) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16980598973) (lf 7453250295785603809294) (lf 16980598973) (lf 16980598973))) (node (node (lf 1324114369164148775) (lf 7379508356586416799760) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 125908377215173) (lf 8043699245025388494892) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832738461) (lf 945863679390810145) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 9076563777573532024852) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p33545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9e2c581210f5e1eac35482550d4e1ea43d68c87191225e432a864f07b60f5437286eb0dce1bb463f8c470aaa0c1c24582df247619b41a08ded1c5a19ec34991e5a3ca09022c5c7a90f5a321c0ee8bad065613e43d787ab0d4e1aa4644879f0caa0f841ed931718fe4c5498d858b0e661bb4623931d19f24c645028033155a04ec0bc53198cb20f841ef9318a63b1ea43d78c8505821eb4643832b0f3e00c4110881d103e1ef43df88c70fe21b4431e84df09c605ac63e8a0500b22ab22c5c79f0f561ea464487ad190e13e40ee8bad06564c5c98a8c7f0f5e321416086a712f2196432a86370b1616543688c8318fa231c1fc87bd0cda207421082210062114298dc7a90f5e321416087ad190e0cac3d586a70d521e7c32c83e107be239447487bd0f7e231c40f86d10442138c0188a052633029c08c53178dd616442f287330a5a4a9c47153158f5e1eac353847b0d5209543d487ad190e322463f8d750a8214fc7248e070dda203640683f6a6271ec440281e2901b218492181e283bb1ebc3d586a708f61aa412a87ad042a203438087030a3214f417081e503b94c4692e81fea4b7202c42fc8a510bd20363d487ad190e1ebc10a87ab0d4e11ec354825519120f6c1ea9311188e07941838e490dd631fc29f81dd9b86381c0ee880d24b60fda988c7a90f5a321c3d58c89261f1bb4724530d8d1a19b2985c16b26131fbc3de88c70d9920f641e88e711fd1fd63e187f4a60f06d4590530587f21c02981c459046e31f401c8bac90af199442b930191da22d297fc2810d514bf63d787ab25f719cc35452f98caa0f841ed8174a5ef0d7416f52f58dbe199290ec67724394bce0398196a5e31a0c36052ef86ba063a976c68508594bae036800ca42f11f490b52e98cb2195400d800f08b1492e01e880f0f8f23b43e34817902e492c20c52e787be0f34016802b05594b96039800ca5c70bac0f152e18f5e1eac353442d87ce10b2968c4ed25a14b7e3d486c2a5bb139c00692b907ca114296dc18100194b6603680b2a55318fc954852ea5af18fc9378903114d4b3e0e985f5259d4a8e951878ea5ab074c1bd839b07c54b4e06080bf147d4b461fc8450a59f186432e52bb87ca139c30c92c92576197423585a308194b36323864907c54b2e1fc85f709414b262f785f10819356e6ad8d5907c54b1e23584cea58b292c05e8a8ea587212c1e151e38cca478c11f52bb89ce4aec32e52c1800e002c03d84cf0d0a10aa5b3cb67018202fc5a84b6796ce02f461352bf87ca102a951d2a307854af60f28236a577110c26752b987ce107c00652b780da02ba95ac7c311654ace3de88e4a56318fc3fc88fd11512e465d6839717214aae2ed92aaa51b4a340ce52af90964ab647e882ea55718142c484fb0c7e14ac954c8a9254f23f444d48af8f8222bc31f52a5863e1c541e1926f25472124481c905120520ee47e883aa54308d40168456a53f0bc41e1883b11fa212a94ec35525370c4c16f529994ae1bb452a4d0b859a0dfc0f28d0b1a120f8a94bc2cd06fe0794140529583aa49f432a83e2a527239c41e529186fe0b341f1417383aa05ca947c5a309da0fe422c528d8ffe0f0c3e088509abf35746af83e29b9707440ea8a3a9b9337246e583e2a5170ccc0a25289805a0032934c3e524d14a1e2d3927ca50b0bfc0a24d659ac635941f1528388ca484e9098240a50319c4336527f83aa16ac0bb527d83aa05da3ecc7d911de21f293dc8a511e948de332923703f949e6342866c9e330f941f48f18a4db0dd493652778d0619b2409c0c910261f6e46d87da8abf0fa423c45598abe156431f52758f221a0c3925273920a20fa938c35b04a510961f384248f1f1e84308878ea4df1e843c7526d8f4617b41e181a5109649ae47e87f8a4d314fc28a48f191b623c2933c6830e451fae46087eaa3df19641f083df014e0452435c8a510d51ed63da91eea4cb0a0c12152638512090a930c02301d5497e0fe81e124bb48ac407523380d648ca3dbc82b0f6e220c233847b0d4d1ee63dc882ca4b71ee4430525984aa1aa292bc69324ab11a4929d213048549469038416a49f1ee440b524d902e106c925c7b910d9492647787d8a48f004c0f8486590ca106a44ac01523f1219643288ef1129486e90d8664a48b236c43f52438f72203291ac7af0f5648d2920c1e3247f48ac4124893a402224a91dc7af0f5648ea44cc8a51131225e4608896a47b1ebc3d687ab0f52333c3768cd0a47709b435452398cca48de40888ef116d48d624586a6a467006c0065231825e35ea917c6550c9e00740108554a45b14f4380522b91da2012914c8ed0fa1489e9078466a3c3478443f5225808a045a911c1070046488603580eca43f1c54620521d8f5a1eac1808702a43722f490cd21108d1485e2339215a4060fca909c82b24232294441520f910619943db88bca41b01ac905c02b0019482620d9207a3e221f2902c46707ee480e43d920191da215a8ffc7ad0f5215dc38f47b3904e1ecc40881fca3fb0c2c0ff51fb80d647e6011800ca3ef477c12151f58cca106c8f9c8b723e323bc43251ef905209028f6c66523c6090a8f5c8db105147a645c8664a3cf15f438f51e58cca478e41491e191b622e28efc82723bb23bc40851db8f5e1ea415086c2a3b30c5c8ebc68b0e41475626f82c10d9d) (ReplayFast.packedGroup 6 0x1eb43d5879f0dd61644297889b113a1eec3de88a911fe1ddc3b883b706ea0dcc380879f1c4638c4692868f094e119443d87b10fa2023a253c4a5094e18fa4f2c51913ca4cc61f2933293cb261c0f589e52662381a999c671003e1032998c7ad0f52196432a83ed07de113c65248d982d60c840d2483d91de2362177c83d05dd4cbe038800c969f0c0c5a7532d8232287a995c67703e54ca63d687ab026e04d438253278cb2195422c87a9263a2b02992c03719f14c8e3d587a90cb2195422c8ca7264300d467c531f8f561ea432383cd07c207145c287ad19a61e7c32c8655089e352c7038e211b46329c0dd84330c7e1ccc95988aaa63b33e470384351c414c3e3d686550cb211443d48ca515b24c3c5e953198f5e1ea456b8bd119464c3e01c8cf8a4631bb491852fd87ee496e92d81e0a543143c0cb47c38f861fa291ec03319f148be007800ca3e747cc332483b8f5a1eac38142f185e220ec3f651e18b3205aa67ec6590caa0f7c1ed804b254132a633291e108c907ae4c38cfd05c21eac3d786ad04aa1ea43d68ca91956392437581eb25c219c46e1880d1c0d07ae3d58cfd0f5e1ab40f592e099fb1eac3d487ad195232ac6318b4f261d33a6014800c98870fcc620d25b03bd2d3e3d687ab13bf19bc38149878cde4b82190c7f911fa1fb215ec7bf119107a60ee81550eda048419087af0f5a1eac3d4879f0c9e0f841ea81e90dca261c5c28b8117061b9c3998af511ca06d43de88c70da20af41618b4f0146277a4c3c1e90dca07740aa876d02b2261c09083210caa191c1f083df07b60f340e28073167a0b6c37f921d05be0d640c58c431882145c2c1802b001a48bc67e830b19d21a3411b8210a45f0f7c1ea800f05021ebc3d586a898871eb43d486830e4131063d687a90f3e195432786470a9a15fc1f68cc516fb1ccc21f88e916af232c43a4b3d8f5a1eac500c66f0e010ade13e86a883d307740aa876d02b2048432383e1079a0adc50081e9038928063d687ab0f522e145c18b7d13cb1bac72441e980e607740908159130e0f6c1ea82db060e07a4006802319f1261e3d486550c8e0f9c1f5857d130d07a60f492fc8edb1ebc3d4864707c20f3426f84e109a62e0450f8caf01b2071215bc6550c9e15541f2854f06421ebc3d486590c8e0f841ef83cd0eda0adc0e28b81057a0b041618b4f167a277c08b81150126003c437c04300190ade32a864f0aaa0f943d787a90cb20f841ef886f17020adc1618b5713be034c066800d2466005408c486f8caa193c2aa83ed0f5e1eb43d4843f10ea1efc474886f199e0adc1618c4101ae2882437c6550c9e191c039855507ca1ebc3d4879f07b60f5439987310e1621bc661923d0b0631dc0158307245e0032437c7ab0f520adc15e82c1058621bc3768a2301ae310a437c7a907b60f5443780d7140227dc64289e490df1ea41ed83d5183a2f846428b9c8edb0fb432383e1079a21bc3b681c490df1ebc3d4879f170210fc368876f90e6239c463476d817613e41f68321039a1ebc3d687ab0f521e7c21f886f10e621d43e287bd0f7e227c3f188c711d2040c3688a1f19a2333c661931901b21ccc287876d0ede32bc66586070b754c6e1ef83db046608d400991f8a63302ec19081cd0f5e1ea43cf87e3109a040c1e18a1f071e035c61f53158f86208a983c13b25f14c0e06980d50d8d321e9198116990b07941834c83802e0032623c07b00192eb604c800c96431064395c3f50e53480443144378caa0f6c93e41dd8f521eb464387ab1912195432781dd0cce19c4337872119ae392c724872b0dd61bb43948c7f188e15540a0812102762c8455685ed06ea10dc502c16b175a1fb24bcc4a10d5910de3d487ab19121eb464381dd0cde39243758c7f0dda311c33886550c9e155409d8aad0ce619641ef83db00624c0a0eec7a90f5a321c3d787ab0caa193c35381dd086e16442ca859918fe31f455683f90a96153409d8702886f07743d787ab0d4e1ea43d68c871912195432789790242281437286eb0dda31fc623854b027605041f683f9155a2c8463e81cd0bda0dd421b8bad8f761fe40d044378f521ebc64284df0f5a321c19681cd0f3e195432387ed10e2238c0b384370e6215ac385857f190528164bc81210f521eb464387af190a1eac644879f0cb20f841ef93071642072c2f683750dce1ddc1dc832b065a23ec4808bad155a1eec3e088c50ffe1b440d284df09c601fc63e8a0500ba0462983c97902421ebc3d586a70d521ea43d68c87190a1e7c983873311c6239447587bb0f7a1f0447d88c70fe64c5455681cd02d600c498c8a05262f0b0c27186d0a62b1eac3d48c890f3e04dc09a8c7f188e17941b7c36f0eed4c1e1968327155a04d4623497983ba1ebc3d586a70d521ea432783e107aa25e49838b21015a06d2983c7a90f5a321c3d78c850f5632243cf865507c20f6c2f683750eee1b9c47d83b906560cb43dd8bad155a23140bc86d100ba137c63e49798f521eb464387ab1912195432786e50dd6153c63f46e786ea17b4399877711c6162e47e88fa83bb1ebc3d586a70d521ea43d68c87190a32243cf864f07c20f540ee8bad06560b042c581210dce25e439988e311ca1eec3de88fb118e1b4431984e30eee28141ba80a7260d25e62c581210f521eb4643865507c20f6c2cc81751559)) (q (ReplayFast.packedGroup 6 0xf6c016823481331ea43d78a1f000e00040498ad7039a01fc5e88033057e137498c898b0f7a1f8c08280fd09ae02ec65792b90131262e15f80330f521eb43d78ccf065a16640e6879f0fde207447281691302087c39881f70e1603fa4c0c00700021ebc3d4864707c20f3495c802b195e337c0e280bf170113763d487af143e2f4415f809315ae00cc00087ad199e0cb42cc81cd00fe1e7c0118027004a01a426e81050fc61ef43f788e5130205a226ec7a90f5e196432a864709ba135c0f58caf099e1234227498181fe1c2c398489b99fa2f42425c1cd02d6041440dc7ef11ce1f8a1cac02b004600a41b74391997e050463b436f8cb219541ef83db046a115c98c40ff8f5e1ea432a864707b60f342c1831b198605640ee40998f521ebc32c83df07c2045c50f86550c8e135c27084dd195e328c0f584cf091a114204bc7ab0f521ebc66887ad199e1bac3768cbf027631da049c3df07b60f541e69295001e01fc3d787a90f5633444c487ad199e19541f083db02ea0484049800d008e226c020802317a22e0450f832b19ae368c6a582bf037249b40d38b3081270f841ed865502ea04843d587a90f5e191c1e6806b038a2e040498b310132025c3564093839201ac037803100fe1eac3d487af19a21eb4667879f07be0f342f6837506de1fe43dd881b1096024c60880ff17a20cac15c83c3072a0e441c58c3f03ba324415681f705b208740ed8c7681ff1ea43d7805d00ae328c50f82bb1301024e3d587a90f5e33442f681c900fe0dbc3fc87bb10e21f84038806b00621eb466786590c8e024c04d8a1f03d6137408280ff057e02fc5e88caf00ba133c651840f0b2a10f24c0c7af0f5213840e587e10caa0f6c0828031006a229e93e8ad690034ac40d147d18cb2193c59947bf9c4636943d787a90caa191c71e857d0ee3158c66146cd865a1cbc0b588eb028722c43f940df99f610d470540d38caa196406f8451169e037409087af0f5a1ea41f083df263a26046518ca5193e335c72486ed18b2050409d814316564c9c19686cd176a0b0491e8a110232045c03f806b24da003406880d316e60e5461546cd81be4c7432a865908a21ea43d68ca5169e39243768c590f5e1eac1ef83db046e04e497d461380ee33a206fc7af0f5a1ea432c86550c8e0f841ef83db07ca007c33884570812122c24e811901be3294510932517a608d434385e5099e1b0206fc671003e0f9432c865508ae102c29f8409093a122c5a786470c26133c1ed83df0bca08d432c83e10232195422b87a919f2392437680df14222ed462c923d02762b022f2c7af0f521a1c15586c281bf1ebc3d485e50d061b0c06f80e50019179671c8e210f521954323857b1c9615842f246138cb20f7c1f083e50ce2007c32a84570812127408c840b0a7e1ebc3d4864707b61b0434186870af608d47108cf91c72392c2b08ca10bcb287401b8bcc894f11ec970436f86ea0692104c6ed06dd037606e86eb0fa1081611a8209040a4b7a09cc3df07b64af206ec0dd13ca179428c87ad0f52129c09c8ad90b2620040008147034e1dc400387ad0f52262c3cf86590c9e0f841ef84a1188e1b3408a8479196228840bf81851706324c30980bf071618fc0df852b114d1b363d487ad0f5e333c3cf864707c20f342358ccd175a288416186cd11921efc456863f0c1607145c14c47800e1eb43d4898b004600a498d930e975b19641f083df17591dc63d487ad0f5e333c32c83e107be13542718771196228842498bad81aa0452400c9e5175a004440087a90f5a262c32c864f188e12825d6c7a90f5a2b6432c865507c20f7c2288ca5100204649908a2090031eb43d4898b13ca005c5d687b18a32051a09cc7ad0f52262c06e89e50cb2193c3d887d10de231e409c8801001a01ec250809b012a4ada599c07b09411f963df87e490030f7c1ed83d5079a4a543d487ad11362e0c00386590c8e008c4008cb1099e280623581909137195432383e107b60f3493e8023038920063d487ad0082008c51080bf1a951f463d685190f56280472447b18f5a1ea4994813518f21bc472444a78f5a1ea40e581cd16662b64994813519b21bc463c40dd93ca14643d687a90cb20f841ef83e5003e19c424e840b094e03740e681cf15b2288402c811881bb1eb43d484a7003e0f9428c86710816279424585e50242196432a864707b6037431585890b26331456c857d24fa012402c8515001a288444d8183031a01cc5c18b331926133c1c58375034232c43fb80bf0f8a20040df452b920a200206ec7ad0f52129c3d78ccf13ca122c00f83ed07ca1794090879f0cb2191c3d8852b01ba1f4431f40dd93ca0f9400f848b094e1464338840b0f5a1ea432c86550c8e0374666889b1706184c65884cf00e638c6006802308ad226e32a83db031205fc0068147009249f206ec7ad0f52196432386070c1632c45c184cf01c6037400647d189aa138c3b88cb11442133c067c0cf001914ae2f281210f5a1ea43cf86550c9e191c45487bb113623ec295877509f21d1c2ec8ccd09f615f466247b18f5a1ea42f2879f0caa191c1ba83691666324c0c2817d25b633345c1860b0ee218fc95588a9198a1eec44d852b09f215f23b8c7a90f5a1ebc66786590c8e13542718cb11442035426744a78a3219c44f2849d09160fb423d85e50242) (ReplayFast.packedGroup 6 0x33444c487ad199e195409c8c770dda33ec69280f71a9e01cc069802b001a007c22c409781261eac3d487af19a21eb4667865907c20f7c1ed83d5079a07a408c9295143e2b5c04b81eb0106336c0198bd1130e34943768c7702721ab204bc7a90f5a1ebc66783df079a0f541ed81e9252a2b5c19685990cb20f840498119143e025c3d58cd106ea17b407d82b50dd61bb465f8c772596328c98c803519b616440408121190a304215ac7a90f5a1ebc66783df079a0f541ed81e9252a2b5c19685990f5633443cf86e681f7196404980970c9e128433887a90f5a1ebc66783df079a0f541ed8da303d24a5456b832d0b320f8408c8a1f0f5633441ba85ed03961e7c32a86470dca08143bb88fb0f7622a4471872f0e1615fc66185650ad2347467980fb0c7d07a63d587a90f5e33443d68ccf0f3e0dbc56b8599065a07a437286e683d31eac3d487af19a217b41ba8031056a32fc1b78ad70f5a333c2cc832d0b2204ac63b81210caa193c1ed83d50aaa0c1c33c92e10f561ea43d78cd10bda0dd401882b5197e0dbc56b87ad199e1664196859102421954327812b18ee0f6c1ea8555002a0c1c0e581e90346024c4c4865907c20f7c1fc881f143e0454253c02325c907a63d487af00620ad465f836f15ae1eac66885ed06ea1eb46678599065a16440958c770242368c3cf86550c9e1fe43ff87bb0f8221c448085b90dca153c2aa83ed094e07ac1fc8ca303d21dd416c8c910e9e332c2878cc302ae1db421f44a78f561ea43d78cd10bda0dd401882b5197e0dbc56b87ad199e166419685910242195432785b90dca04ac63b83db07aa0c1c2aa8679094d16e63ff87c112021ea43d787ee8b23072c502436f8f561ea43d78cd106ea17b40e5879f0caa0f844c542b58f521eb43d78ccf0f56334437583750bda072c3cf865507c20f6c2c88ad702ea048447040978f561ea43d78cd106ea17b43d68ccf0caa0f841ed836f0062025c65f859115ae0ad40ba45918b22072c196812d14090ad63d487ad0f5e333c04b8cbf0b221eac66886eb06de01ec1ba85ed039606644c4879f024200440d0800d028e1fe402387bb17a2238c1958732812f0dbc3d787a9056a332c2e9807b1b461eac66883750bda072c3cf86550c9e025c2a6854b02421b9447040978f5e1ea44c486550c8e0f841ed83cd002a00340118027038a15f45c08cc302ae2b5c0ba80970a921efa1b7c7af0f5216e41b78cbe8b731ea43d687af199e0f7c1e683d507b64a5456b832d0b321eac668879f0dd61f843dd88e30e650dbe3d487af07be0f341ea83db1b464a5456b865907c2024c08c8a1f056a332c2e9807b13120dbc00685b90c0a00cc44d46058f521ebc32c83df07c2024c08c8a1f0caa336c4c0808325a207aa2dcc7a90f5e0f7c1e683d507b64a5456b865907c2024c08c8a1f0caa191c6519319006a03f4679857d0ee233b21b7c7a90f5e0f7c1e683d507b6368c94a8ad70cb20f840498119143e0ad466585d306de328c01a811f19e50dbe32c86550802116215ac07b0f521ebc4c486550c8e0f841ef83db07aa0f342d885b90c5618b4303860b0c0a32bc5c08cc3038a02ec06c80e701c612fc50f8c3f0afa160c15a870b001a14541b986ff252a0dba37fc1cb0f521eb43d78ccf0f3e195432783e107b600c40088015020605d42aa87e315ae1b943de832d11ca1cba2dcc5b100f606640ca85b100f6024c3d787a913121eac32a864f07c20f7c1ed83d506b216e40ba89e515ae04ac0968c77197e11dc24585550dfe487497f45b98b62116c3d587a90f5e33441ba85ed039604840d087f70ffe1f143e0889f120216e427c807b0f561ea43d78cd106ea17b44c487ad199e1e7c32a864f0eee11dc37286eb0916152c65f49e581261ebc3d4865507c20f6c0ba8d0515ae1ea43d687af199e0cb42cc87ab19a20dd42f681cb01261e7c32c83e107be06843fc87bb0fda22a40b5863f006203ec996498b87b605d4090809711c306843ff87c112021dda46cc50f0a9921363d787ab0d5920fe03a800c905f19e4205481f8f5e1ea407a80811822004c0f2930700d11fbe3d58cd106ea17b43cf87768fc31ea43d788fb0f5633441ba85ed0f5a333c3cf86eb0eed1376661871103b90dce3d687a923b10da63f883439196207a135c1cd11b108163d687ab2459026647387ee812702643d787a9131201b4006801700da02643d487af1312003400d801901262b5c3d58cd10f5a333c32a864f07b60f54102921d00da026404987af0f5226241ef83db001a003c97482372631037e06f8e2284bb21341e142058aaa0c1c65f923118ed03fe95783c281331ea43d7809315ae026498187a90f5a1ebc667832d0b321e7c32c864707c20f7c1e68117004e00940e28b811b46352c6ee80ff03721c2c39888e10f8a20fc10282ad1bda0a2461f42058f561ea43d78cd104720d646488369068502663d487af143e0264102804b194613843238023079a0f840e28b81004a009c018809315ae0f7c1ed823304ba0ab461f80bd04d634bc34180fe84d71ebc3d48205004a0f7c1e68023143e00c404c804b194613841ed823304ba0ab426b425d83b21ea43d7809315ae073403f87ab19a208e41358c1106e60aec12e8105105e23f43f044d78f5e4b7a102c0990f5e0f7c1ed8204857f1ea436040fd87be))) (q (q (ReplayFast.packedGroup 6 0x13562aa8cc083371c2c2b5819a886f1eac3d4804b194e0f8432c865507be0f6c08b8a2302ee4c8456d441f9c5a133c2548cb28097196432a84d5083e115c26a841f01261ea43d585251446138c16181cf0f5a334c3cf83e10caa191c1e68031009601240e28bd515b62e1419585990d9e232446588e90fe21cc40b4870b086d16463d487af0d8d13563d587a9196613542928a2307c2195432383db079a05dc0e28adb170a02fc66f803319fa2f5226ac09309aa1ea43d5852514460b0c0e7879f07c2191c1e68031038a2e1405f86cf020615a6466855991621f9a292c3e10cb20f7c91244dd9162233498b443782ae066e2c18cc6812b0254006409d969e1eac3d4898d07c2195432783db07aa066c0da806d086e13740bc8adb0a4a329c67c80351446027400645258f561ea41f08b4f086e0f54327819b036a01b44c692e90019137621b83d5169e193c1f0819b036a01b43d587a9131a48ba21bc3d5169e193c1f0819b036a01b433786e50f561ea43d68cd301261e7c32383cd25f22b6c0e6832d0ab200c40138023038a2e1421b8ca709be15a46ba8da307da055c0aa883b263e13746638c890a4a330416c92a0886f156401387ab0f52196432a8647089e08142be84368ab31ea43d58b4f25f22b6c1f086590caa0f7c3668ca719fa115c5ea802b247a045c511419b969e1eac3d483e10cb20f7c0cd92f915b615643668591194e046467e86e7944648f45ea45598f561ea43d68cd3169e066c97c8adb065a001c59a86e501261e7c1f08647079a00c40138023038a2e142ac8ca70ad235d46d183ed025a055c26e8cc1198e1b4628781908ab3196432a8559089d16463d487ab169e066c97c8adb0002001c1f086590caa0f7c2dc86cd194e115c2c8802b022e02c2366c7a90f562d3c97c8adb0b720fb43d68cd3065a1b94049879f0ad235d4316c1651b4516e63d587a907c2196432a83df08b24c8c6538a23263a00ac08b419b8f521eac32c86550b72066c22c8ca703d24c720cdc7ab0f5226340cd8605801e4baa0cdc62d0f561ea43d68cd30c0a16641968031166a072c372879f0e6623ac45887f302d2239447388ab169e16e47038d75131a196432a864703d2348c2278e210336329c218863f263e159c039931b198e47642c1462d8f561ea43d68cd30dca181419685990f3e1ccc47288e7118e16e470380930cb219545ea82c103d2113c7108ca708621b42302c7ab0f522d3c1f0865507b618b226ec7ab0f521954327854d09ba33022dcc7a90f562d3c37287ad19a6024c3cf83e10caa0f6c1f685b9194e18140188569065a18b60ba8ada8c0b1eac3d4898d07c2196432a83df07b605e467c8adb006a288c64381188b731ea43d58b350cb219542ac81e908ad164633787ad0f564c122acc7ab0f521eb4669855906560cb45ea805d15b515663d587a90f5a334c2c88adb0b321114018820503962d3c37280930f3e19543238d751c721ccc09688e511d6330447388b107f222ac3f98cab02d2136c2f585590afa331a2c8c445006208140e5866f0dca1eac3d487ad19a6024c3cf805914460b0c2718e391c42164439688e50e02239c1fc87e31956020c08245918f561ea432a86470e1615842bd8cc68ad3137c2ca8b7c89bb35d4703851f1c7110de7108e391b460e562b18cc687230044006436f97aa4c9465342058cea081215ac8b10ffd07ae337866c83d30f9c3379278827b1eac3d4876282671ebc3d580fd8cde1aa207dc44500c503763d787a901a71a143604097812e271404389f6812f020c0428b0681271ebc3d486590c9e0f841ef83d51312024c04b8b31036a034c00880fb2652261c06e8027001a01cc3e88115088a018206ec3d50126193c1f087a90f5e025c59881b501f6261c06980110f5633444c480fd001a1f442a480dd197d03f63d487ad0f5e333c1ea80930c9e0f8404b8b31036a04840f480fb26522b5c0e680d300621e7c2cc86cd0e16195432383db079a009418d858309b903ee06981e901260f843d487af0cb2191c1ef83cd01f6001c0118025004e04546a787bf038a287c5c080bf017a32bc61f82ad099e0d642e9819681f70f54049864f07c21ea43d78097166206d4069801103d21eac6688989001a4b6c0c18c9119961d3c3b28e5081a707a404980d302663492069c0fb01261ea43d7809716620f5432783e1036a1eac66889890f5a4ca409e81eb0e0a15243e880d301fa00320f5c7a90f5e025c59883d50126193c1f081b502822cf207ec7a90f5e2b5c32c83df07c2024c08c8a1f01fa2f4498c8033130104f63d687ab027a04fc382413381f61ea43d7865907be0f840498119143e07a432783d5012e2cc40da89890caa33ec07b8d4f00e610dc56b8035194604cc000801f0942114425f847902fe03aa099c7a90f5e01cc21b8989072a003207dc7a90f5e19641ef83e10126046450f81e90caa0f6c4c38cfb01f62f4401988a681f70f54049864f07c21ea43d78097166206d44c381e91a4a1eac66880fb194604cc06941e987aa024c32783e10f521ebc04b8b31036a1eac66887ad199e1bac376839082671ea43d7865907be0f840498119143e193c1ea8097166206d44c48cfb006a03dc56b8d4f026604e6039920a81f71ea43d7865907be0f840498119143e21341ea864f012e2cc40da89870f56) (ReplayFast.packedGroup 6 0x2b6c32c83df00ba046451181052645017602580dd00ea1eac3d4898d00ba0034082804b0f561ea432c865507290376082804b0f561ea432c865501ba008c1cac02b0a49037606e805d083d05e602e804b00d61eac3d4898d23f20f6c3d487ab0caa04141f0817915b60174025806b131a16e4006405d820a003c00c801700b90376082809d0f561ea41ef83d501ba0e540098011050210dc6098dc71a4a095c6f843958c9e196408283950942012c03b80dd00461eac3d4898d00190e563d587af07be0f541ca40dd8f561ebc1ef83d501ba0e564268281058319cc35340dd8cb20414025864f09420b0425f80dc85831ea43d58659020a18ca135c681102e07fa082c40b04d61eac3d4898d020a35d400f800d00961eac3d483e10cb219541ef83db004600a467c8457046a05dc6538bd500722b6a082c7a90f560b04205826b0096263432c8655024204140108e31105d0b06205804b0f561ea44c68395020a35d4010800d00464be41608cf8872b09ac71087ab0f521954323853f1c72368c2be8394881701cc02543698ce2102a195c29f04a50c9e660812d166909ae025802b04d600843d587a9131a4b92160c62d15b509ae02587ab0f5226341ef83d51b86041400f800d246601d469182811bda095c609404b8096352a0cdcc4107e9037e00b92ea812b005c0a5405d813a1eac3d483e10caa193c1ed83d5060e05e421b855518f62b6c04a8d7a809701740258104812b04bc660404b8242012c3d587a907c219541ed809515b6037c0bb40958f561ea43d68cd30b32025206fc04b00ba037c3d587a90f5e0f8432c864f0c8e0f7c1ea83cd088a004402c8a23038a2e1405f8cb3257201b403c807b014f0a044bc409581be066c0188445014e02520cdc05d0f561ea41f0865907be0f6c08b82370dcd02563d587a90f5a334c1968cd701261e7c67c816b05824c22025c05d01be103c3d587a90f5a334c0498ca709be165404a843d10ea232c3f88cd7020a04840258adb065a05aa025c7a90f56012c63d805d01261eb46698ca7012a041466b84df0b2a037c207843d10e6239c455879f07c2191c1e6813b026a07146d18cc1166a2e140dd85e70c7d012e04a80930f561ea43d68cd3194e33e402e81050022335c04e8e491b86137c2ca80df081e10f443b88b110a2012c4c6879f07c2196432383df079a0c9c174800d038a368c0368b85037204541e182c31445041604e8e491b861eac3d483db07aa149a04ac7ab0f52329c1f086590caa0f7c1ed8031022e288c01a817715b5017608287a90f5619641ef83e100ba045c5118095003a037c025898d0caa191c1ed83cd02ee071456d8b85006a00cc6538bd5033610746598591017e34bc0aa8c8904060bfc156800d04920b720cdc7ab0f52331c0ab8da2820b01743d587a907c219541ed817715b6024c3d487ab0cb20f7c1f0805d022e288c16180950242058c135405d812a04840ec87ab0f521eb46698031020a0b0402e805b00b22f5456d832b033607342cc836902d51356339923a80bb1ea43d58a23039e041406f8445014e0b040188095024207643d68cd301261e7c36788c9119e232c42a87f11046066c5ea805d15b60cb48f0419b86560882082c03101be103c3d587a90f5a334c049879f194e137c2ca843d10ee22c4466810514460b0c367410587c219641ef819b0229025606f804b013a1eac3d4898d07c219641ef81051446045c08a80130d9a392426a8679012a1022082c0df013a041426d87ab0f520414018809309c6037c20787ad19a61e7c6538595087a137443b46cd813a136e2228e4909ab35d426a8e0686df1a248ff4105820a066e00c804b083d04163d487ab07c20f6c32a817915b6076404e864f07aa06d426d8b35025a04ac6608c7b0aaa04140408083182632ac0f283f906dd04161f687ab0f521eb4669809307b60f3466d81050066329c5ea83f91a16213206fc0df0f521eac32c83df07c2066c08b8a231a9633e407b8d228c671954292c451263a329a26dcd0519c603dc69440df8336012c3d587a9131a01b49758c8301bd12362468071016104162cc84e30586073c01a8105087e1fa442a887881bf02743d587a90cb2195400d801908a210dc06f8ca6883f1eac3d4898d25d509ae04984e30f561ea43d68cd315b6166419681cd0f3e4c2a053c031013a1eac3d487ad19a6024c1f086590caa193c1ef86370c66138c26d8a231956045402d8059014e029403f8bd515b6304c59a832b06e209ac09685248337196432a841f089e00540cd45279aea0c1c1758c7a8583024c3d587a905820b0c5ea805b1445135604e87ab0f52195432783ed0a52135221bc09d0f561ea43d68cd30caa193c1ed83d5060e155463d86ef1981107e3d587a9194e00c404e83e10c8e0f340e28b85083e2b6c7248d4b1b4606ec293441f87c219541ed81750022066e3d587a90c8e012c4c686591a963884006807b083d012e04e87ab0f521eb466980930f3e0f8432a8647079a012c65384df0b2a10dc0188027038a2e147248d4b1c42368c0dd852715b601040238a2317aa0b0c19586cf1192232c474819b0e61149e0e487ab0f521eb466985950126137c04e879f0caa193c323832d02ae331c2c1870b0e62239447488eb11ce232c45888ab10ea1fcc31f843f02d6149c1f685258242)) (q (ReplayFast.packedGroup 6 0x1e363d0878c8203073c08046cb8f4e1b2a0b5c1cd02d5059e0e6816682d307340b447738f461dca3bbc7a30eed1dd63d18774908b2154422483990aa20e2447c8b1114521de458888e908f22c443b48039162200a3ebc8470fad1f3e42387ce8fab22943ea47cd914a1f32446c8cb1119222646588889067232c419489d91ce2272439c8e710e5228647e88a0910f23f4443489f920a227a456c8c111a51f4e46d87d28f9323bc3e448ab91da2342332c8bd0cc918fe459863e915322b431f48a7915618fa428c8a90c7d0f0e42883c2909f213c1e142bf8f5e012c15f44db87ca48ca0dec1c9037906fe0e481be8207073c081413f8c46136a054c0a9027d226e340820088731eac21c459583ae1652242c1d70909123600d848c883b0f9420e409d87d20272205c3e5081505e62f0817891071e9c98b44d78096135a43fc3e5259104660eb8118822f075c08b440987ca102208ac1d7022911d61f48474838b07440e2440787ca101a206c3e50819144e1f585128a230fac28848798d26119a43ac7a723a910161f2840488570f9c215442787ce109a214c3e7085114561f5851488e30fa4238417583aa05d2239c3e908e511de1f484768e8b1eb43a247438f5a1d0a3a0c7ad0e811cfe3d6873e8e7b1eb439e479d8f521e723c2c7ab0f092016037880488ab075c22a405d83aa0172438c68723b52076473881c90a7128c362484d878618fc95a8852909321241e1483b8786215442948378d0a132c015842c905f01ac08380b2905b14641fa482985b20512411c905106d207e3d587a90ec11efe3df81de902f22d43324813803e0032195c07506551ffe90784690b621ffc28bc3eb0a2d20463ab927b1105201613882508fff155c8fa47f9a40e11a2397c29f0052084a2c6c72b082d04f61af813c87c3012c3d487af0d860a9432c86c10c8e133c397807d07c20f342e983590b191cbe39787df80961eb43d486550c8e479a3e8c51d07e91cbe025835923b61cba396c04b0f5a1ea4390871f0612155c29346cd90260802316c8a50fbd149e340872c83bb15ac20d404b8d0a149c02580bb03ba195432386830e2218b2293c6871bba149c14186cd0cf61fe412882df05ba095418482e104022044477880709aa1f423fcc6670f5e1eac12286a88a4f1a143d787a90caa191c34186c70b06077402580bb0cd6199c323852688f3174c23c47f38f561ea42e887608e23160c38847ef91822372293c5170a4e4b823f4c8c111e5077634281dc8fcf009c00641dd8d0e07723f1c0250019077634181dd1c951bfe1ac82de83bb1bfc32a86470af60f6c1e6831b07be0f3402580bb055a07746ee82891bd91bfe36686ff0f8b0d6412846ff87b60f343e282450dfd1f860f187bf8cca4c0440240938f5e1eac0498cc90e96323a025c04b0f7e352a3e8c1e31b851f1636687bc8f8323b440281de8f7f1b3415287bd86b2094a3ddc85707ed1e7e3cf87bd1c491e7e3dd879e8f7b386c2b28d968f7715842b58d9c8097012c3d487ab0f6f0d743b1479f9c7e158c6d3477190d6106a388c66b0ba6145a386c82d0eae211c47b404b9bda1a1c341804b0d9a19ac3d787a91a96131436384790506174c39783410e1a375c08f8d868e1f22ec332470d8cf63934725869123ee08041858da28b2348e40ff404b809637b20eec7ad0f5216440ee870f0e1a307a0eec7a90f5a16440ee871118791db625184688e5b4934100404b9c5a012c14186850d061a1c33d86670f5e1eac3498e4d0eda1cb4121882b1052229446d888311721a9c23d84670b6e4bd433586550c8e38fc2c185168edb012c14186930d061a1c33387af0f5616c439687b704851d9645f86648097012c7164751916e1992396c3db079a0d0437f404b8f5e1ea436384a31c9a012c396474d8aae106a396c6670f5e1eac35386a908f60954367404b8d261cb43a9874f00951cbe1ed83cd0dfd1cb6234887f11b622e4349867b0cce1ebc3d586a70d5211ec12a86cf0cca1d443a6804a8dff0c6c16f46cf8d264a0a366c6cf0d991b9e4fd8a130186274a367c0750cb201f433387af0f561ea43238685099e1b1c123c2470d511b363d786670f561a9c366848b00e618b632c86470c591b3632c86470d9a01c4035862d8c5a1a1426746cd8cce1ebc3d586590c9e1b3425086a68d9b01dc31686670f5e1eac23686a68c672d9c504462d8f5e1ea41ef83cd0d8e1b04034c6870559019e034800100cd16e60e5812d065205aa09fc13f070a10da0dac6570c960e040da4595859e04522c8cc21243e30ea2c6c3eb032e145c31181c488ab13dc16b811688a7114c32984548a4f1394963452589da17c432e44dd8f4e1b3a26dc1d50389121627a811488731bf42fc8784886f074c0da441f87c60bcc140405d8666017220ec6710811102e338840c872b167430f84e70cb90c9e1f784d9090906962c783ef087105e60e58367034105de2c6815702cd04160e583710102069206ec3eb0a82145204ec07108e501762d0817480971ea43d5809d15b64be43d487ab0096017401180dd00ea26341c8409d8096017401180dd00ea1eac3d4898d02ee0e44025805d0046037403a8105013a1eac3d4898d1af60034009843682ef041404e87ab0f520f8432a864f07aa04842aa8179036a0c9a02ec7a90f560f841ed865502ee) (ReplayFast.packedGroup 6 0xf8209ec3e106de193c323813d0bb1482e28e88568f4f1a4c3d351e3a4ba07f265bc4d705061ebc3d586930eca32a43dc926c996b0fac0f54c9b86120b8416d4c3b86e6196432792a509421fce1af88048fbf11ec12a87a7987611921fdc30705b909261f083e706e6135c3d787ab0cb219543278249048a1ab435483fb08b212843cfc027245d177e23d88f6856f1ebc3d58673056d0b061b987af0f56196432784a10582029a2bdc67107ce4aaa1e6c04b0f5e1ea425186c086e74ad41f083730f4e1a446f6437386e64ae432a865924164ad422792af0dca193c32383cd1c9a1fcc2a5857b0f3e48f464d43cda56a388490592af256a4ae41b982bf098a191c32a8e4d0fe615ec32786e50a96128c3ef845b09ae0a0c3d787ab0f5210c46a5879f1c7248f465c8cb7196a106c365886710d2230c3ed8897113e032494a86150bbe16f21b9c4d7256a0f841b9804b0f5e1ea41ef83cd055a131436047df9c42393433e87f30fbe392a3d3d2b50f4e388433e86811c960dcc6ee47a7a55e1b6c95a84d705061ebc3d587a70ce61aa412a920e8f4f4abc36d92b509ae0a0c3d787ab23c61ab424987a71a46370c12b920ea3c74abc36d92b509ae1e9c12a828323c54ae69058e06a56b012c3d787a9097a1b02958c21504aa077a386c70d04854abe724866f07d24aae025866ca54b135c3d787ab0f521ab41228762a5431fa43ab52958dba14742865291804e10aa946c02707214a0e138806f049d49ee08e8d7491f723ec120526d847e48c612a923090af215c1fa5251a4a21c5a90cd219105549463f7870ea49b01e4938523d9c721474724523ba622077a3e0c2570f8148d69288464a46700a426d523188f61ab2916c2bd121548961139214814f1ebc3d586590c9e0f7c1ea80a6a43f0a04356521d80e2124c23a5215804a083a907d1e923d608fc3d347bf84ae1efa905c6712469481e3948416a3ff19cc3364cf999f2086c6ee51f7866a1d0a8fac2c9022a181408b43b9839e22a445387e50132040c1dc816aa3cf00b410951e18b46166c21251db823641428ecc3410d9d47562b0841aa23b414408d8fe49fdf004c0fa4da39b4636841f14cdb8a32336a728c5150a2e166c2aa86410b0538fe06081029c7b0bfc16e4e318aae389628c851290870d142dd888f1085388e28c85109c37175428b4e0b9db2046c7754df19b8e3b2c6ebc3eb25d5371e1f592e49b4f0dfc16283e29b4b1a142144d9d8b6221e26cbc6fd0ecd361e28e86f49af714747f74d4f85f22b62697c5a702e934a6002866c9a4b4acc3994d1d8d0e19b2685c11d1eb134162b08418944309545104cfd86020b6a67dc199011d30ee61d888499e7155c38b4bd386162f4a642c4a90cfa321205ccfd3023640fa05ac0b9000602d2676c5150a2615b46604ce9896e3082671c11b20151d0619a874099bf11a466dc5b10a2914e629c851491a310bc10a8c428ab712a42ad47b58f6a20222adc8d1082d10ce33f84330ab6106266cc47b10f1335e8f48665248a217c2338cd38b62145428c83f693170a0c4c54cd1a092046c7ee4ccf8baa1452666c53b0a29237621788dc999709041a082dc920b20ac8f5885f242247a41f984650cf62412664cf69198f046c7ac4cc5a0a6046c7f34cc38aae323a660c5c10b92197265fc59d0a2532ce33e911c9963006c2044caf8cfe4442655c5370a29329e33f9128994b48ac60f4ca3a21e0a247c54ca18a7a144a649c4a3192311a4647c5b10a2d2cce8f48665248a217c5994c898a020fda643c109015d32168f981dc98f719943b8c4a90ee131e63ea808e98ef0d744654c47823e4102620c11f20dd30fe0c881d3035e197261ec62d10551f5e3eb886098771ee411f4c21888210a260fc21b03bd304e08f903e982300ac7b04bd5861608025e9c67f0401263641e898d0835200e1a281bd1006210a5e8c28904012eb644688a8970b047c81d4b838682063a5c0c01100c92df69018464969f47a41448b3da3d608fa59ac34106120b7a599c3f70a02119a598c289047d2cae322857e960f12a4904846495b30d3416e434f869e2b6256dc4f1022d2b661ab83e295af16b40a54a238c020e2421b4a2186820902471c8e30b161dca50fc6870532088c107449b8936103250ec299041d28161d281c493f703dc04649f78606236a4f2c5610aca41024c6c4a30e2e262e3c386c891bb237421449899b5e21324c3c11f2101260608f904692f30aac1074905885e128c21448fd847e23ee91f81de8ef71dec3b348ef901620ac47748f7a42a1192479c7b911df077c11f88ed842a0a0c10748eb87ca0032473c8af1219239633c840c91c30c0446d48dd8946119246dc35d05b9234e01081f491a31194217847b0811232e03681a703292326222802700c122de1208341116d1db636485b10ed923068f491eb04821f8445dc341117522fe197831a917b047c82c48bb85c20b7245cd22b116f0b7417081e2916b12a420d48b3834e005c0a648b187264a9220fc37f083d22960e5928c86d30f941b448a380e64b0242ad2d325891e9e1f08dec88f301ec23c45b98b2616e20d2c4d9034903ee00a80fa82ef07340bb43278bc60c9a104c7a504111e8e19b92908e671e9439947318f4a1cc20d1c1cb034506860e581a0833b072c0ce419f8396067a3c5c7a10f15)))) (q (q (q (ReplayFast.packedGroup 6 0x4c96346802d1c9610b42ce845892f300a43438978a647131423a53218b3e1cf298fc019092609f4059531d88b210aa98dc24f0006001c107866703e1036e16480db02291d7e30d875f0f394c661d1839b04094c5e312930f874e1e72967c617259d4c2e23e83f2a6131a143624b7d88fa2df41fb53078bfe10da982c5fb086d4c0e0fa833703e14c0628b85150b36160a725c02d1c954bd6009822725e94bfe01486870556084a97cc5f70cb94bd60f8837f03e54bae016842ca5d301f423a52e78e421c942cf8744a5c710d41f951e78d1a479a970c6190c3e145a962c075053e00a434392c506554b7e2e88516a5ab094c1bc824ea5a70a4416a82d1041e001c12752d18542093a967c59d0a494b1e346802d258d4b2e19a81eb0e894b262f884a0a58f083c9608252a58b083c960c24f07364aee1989284a573094c942824ea56b0e94957c62303894aae1d2862703891f663ec80c8a54b0e7c0e25285859a0de41f1527b8a520fd2936c4f308ad49660eb81d5004a004c92c525b83a2074c1ac818ea4b3089c02f522f83ae0744917523d803a074c0ea9284a45f0a7c0744ca5994a203a90fc01f028d483e33e8418a3df074c0ea814691cb00841c1869b08722392726c6a90d560e0c2fe87849c971a342144e498b3638e630f865c9c5b1a0c3c8871e9c43174423b47418e361d02703c59f0e85029e2cd80a69bdb0dfc1bc82dc9bbb0cf43a24da78c42369a6e1c07301d9369e1d3871d0f3935d624584749a97352c041808713d5352e57f808513710ec616b8118875f004400784368643005c0a2419d87620ebc0ce832102cd348e2d6874495ef297c5d2812d15ed33e62e88514996312746584ced80de093c1ce8250998317ec28a4cbd8be217dc28a4cbb816e02c41678116996f192c0d9853b195305340a3833924f930fe038849108e9012e0258da6987b012c61f4c3b809633b25e7c04b19810d3e025834e8a4b012c292439580960e5220fc04b083d21c602592ba9097012c96747a380961e8a417c04b25a91976025865c87c7012c1f142698096093c107821304d20cc41f1481f88f6128c23a48018f6a078a3efc3f710be23523e2c51905c21ebe92d83f48f5b128c20b47ab8baa06423d4c0bf017a1e9a396c10700c119661af82508cab1f943fe464f857a23a2323c02103e1179647887548af7003c6eb426b8ad60c2c13544d78d0207f20eec67d03b9135636f8664887701e40cb43fd80f21f121f0c00f105d0f7e908880a87b711f465443d5a566229a1e6c06d034e02da1b9c3f708f602da1b7c21505064852160c0231b8d0afe03d85d308ed09261218c3d0191091e03e8250840b01f4129413d806a212a099c02d085503ee1f5866c81cb004c12440a78a1e15fa049c1cb06e2021c400404b86e638b402580a701ca0afc2518ded0126091c32787a9040a3922049c0e5057e132c0538ded10e2377426a83df07b608cc6e1804b0946135c14187af0f5619c497086a908f647bc1ea887d23ba07f467c802701f5012e05380e5057e132c251840f00960dcc26b82830f5e1eac32f83cd1bda352c26a88710caa04f42328dc31bba0dbc40f887d10f638e47269249245648042db80c701ea138404986cb119a211c09983ed0ce210ec3548255183d04ce32782c0812713541ef83db0466370c26b87af01262f3c1228cf90266009c07d82c0879b029c23d92e10ce2091e6f68c3b1c0d029e26b80e5057e128c1f383730f5e1eac11c8cbd25ce202442d82470ce619c433780a71c0e370c7248e4b07ee11ec356825525c63882160ce07247a0fda123c2bf094632ea102ccb71951039602583e1040a19cc338931d0582003c15f804b085e0dcc26b86590c8e0f7c1ed84cf01b6091c072823300c5092611381f0848f0dcc32c86470bca133a102c4d705061ebc3d583cc8097092433887ad0f56012c1028e390e02152493d404b849219c426b87af0f563924025824706e638b412486711bda1a4c15f92e1094611ec1fe846480970dcc71682490ce2135c14187af0f56012c1e6c3e1079a37b434992e10fbe1aa2025c04b0af609221eac3731c5a1194231868f0b62207c726404b86e638b412483e509ae37b4973804b094632f440483d500190ff61b98e2d0d26092433884d705061ebc3d588850f72496411f43d58042006c00f8dc31a4635d415bc25725c5012e26b92e70492012c3d787ab07be0f5421482b700424ba41fe921e856f23ac124c3cd06e638b41248ded197a216c404872d09ae4b9c70387af0f5a1eac16082b71b860fcc1fa847b0a321ab412a81e305c2392c3828e489c970f9c2948e2181be35d265ec69309ae0a0c3d787ab23d6491411f923108c932de36c86dd1c960dbc71c472d849237b41b98e2d09ae0a0c32c86471c420f3465e866f1c920afc26782ab1bba1cb43408e4b0db232da65ec2491bda0dcc7168cbb8d26135c14187af0f561aa43ef86a6993b480441242498c9e0924724464f86e61ebc3d586590c9e19bc09986a7191709c425042499c0e30ec1f992010f52092472586550db2205a61dc3731c5a1ebc3d5847b08fa1ab41388d228f530dcc716868f1876393232ace4b0cfe21c46ee42498dca381c1b98e2d07c21eac3d486550c9e0dbc09e8e39247a30ec2a58e4d0b6e32f465d8c9d0e960924645457b8af6) (ReplayFast.packedGroup 6 0x4b1c8f34cb7802e32da2b4c6dd1b0d138e272856885870b0c271536f8cfa4dba996c33126591c36245870c8e5b003c3964d058cfa34129b6c6f926d933560148cd4a6fb19d400f8549257d0f3600b83cca63f01c498f537b866605d2962d2c525fd029e30b80a6a45f01d4917443b86b210ea232c69308c91ef603c87bca6f31a0420c4cb38cfe32ca23cc3eb08f14d96339936498870e1462146fb8b4a1bea1d9c07707654bae34692eaa67f19cc99f48d9875a2362992c3ad264904ce3468132a4b701e492d4d23867e348a3a0c59f0e810ec627b83b0996319c4658537780f219623afc3a10ebd02a62fd80a8a6eb0fa4336537389d604529b8c07d08ed4c361f3930ca6a34d0416d45698c9a194c2738409080e19d42a744e389c604042b49350a6df15ac20c536d87060cec3c2864b0e894dae2f98784a6d30b141565367839a0c949615365803209f40f85363858e0e8c10182ac825b04b49b0c16b0a5e4a9c3f6535f84da09329aec1d103a6064a9adc07108ed4d663c8876896df01d45b753578f3a4d5634181eaa6a715dc28b406987ba0f2c03453518586137298ec3e91a394aee038849308ed4a4629e8514a4c349cc1a252558b6e489a909c4a905121e9a2c5c58b0ee9238e4718732a3f70c5c97b51e385320f8a868c68103fd1dee2f8877a9c9339247ee851f21a1392628e85211fa537661a582dc9afb116427984ed0d59356e12b81de9a0f2da498e4ae78396073c0e489af00b22b9a044c1cb039e022267accf50436376266ac29f041d310e05693068df70cec37d874496e70b3c08c45478a86151c32e4b71891611da5b7c2a504a52db697692cf1b492dae33e841a96d310ac273842c9003198c400472b8e5610525aec47709ca157a59cc7790ecd2c7617c82dc95f3005420348e584fa19cc99f849d0d5623943574abf87d647fa55ec4452521283e1ac8e3c941b14640a648d98c521e72151c5d30a2d0a4e151829307c5126e00d849a914b0b7419782de91270e6c0fa92bb26551ff62728cbd0a2e392428a47fb8cbe0fcc22f84168fef0d543f2c31505bd1e2600791fa8e1b35d430c84768dfb00ac075463783ae074c00c80b08c631a046ed462b8f224bc230ac301265514b60eb81d5001e0414030451b8a3a224c94a44bf83ae074493043b383ae074401584bf01d50e662e98d42820b009c32b81d70cb60754227810500cd0cb610d91e3183d0aee21a82318436310a0dfc017016106f600492768347378c21a8cea833f21e43499212833b06840de852b0fed04161ec83dd046e009411940f98cae075c0e9865103aa341c690801701f226e44ce8105025a04ac50589ff0aaa1bec37e86e5141a283c196859906ea17b40d18d250ff5041669080171aaa03e4082419b8c2a0e640df410583ae07444e881d5029e267207ccd21001e005c00c8d070002000c1ec83d307ba0f2c9a78ce119aa35a46ad83b30066067c07c86310bc2179c3d7819b064a0db415d8105029e0674452410583a22db45b488d916d6054c6aa40f9800600046908019002e003c9a783b3033e338401983d307b20f741e58d5b1a0e07440e98231020a03e40c8410583a235a432b86510b2616643d7819b16d22dbc1b681050aaa1bdc15a86e516e224043bb42319a42005c9a7852d0765067e670803307b207440e983dd15ce2be4118819f04062c740aa8d54833f074c0e88ae703ae03a428d8b0a81f3348400b800f269e33841d9803307b200641ee80010006075c0e8852d167208c4315820301d2349c07c8d5519aa07440e3811f02a635c45b5819f0baa0c5c9358d7f1b4e35f4428878916e518ae0e88b5d02a23552296c14f1aa9146e05e8d26876707540e98a311a42005c9a78d07000607440c8851b0bce0eca28dc1d503a2291c55d88d9157a05746aa43b383a2074c0018d21002e064428d85d500320f641e9865103aa0ecc37283070f0a2a743788abe87674d3c0ea81d31462067c3fe87e50ff622743fb852b0a3613e4690801703a2291c001852d0c5618dc38681bf07660402386c1d103a606442ea8d7f0ba635b4347818f068216c40ea8a47017a02fc92a925b1ac5146e00181d303a2348400b934f031e06440ea8a471462341c6b486570c92075c3288d710a9a2aec2f3851d033e0ad4480870d0bb24d4428d80bd017e358c5458ab9048a11ac05a470d8e8e1d7455f83750ee5146e9a781d503a628c46838d21002e195c328854d1576179c0cf926b1ae235a428d800303a2063c1a081910b62291c66a800f19c2071c2eb8d7f0d221b8c9a880bd01f21c3430a8850a6a307440018d21002e4d3c00081d71a4e1314075534f8236368e1ec83d307ba0f2c6d14d91823636429a6c25503c54d2e900922b07ea04bc0f053498236340a9a3c5190291236632b865111b14d1605e8d009a0f006c00f8d030236341a9a1c34d0ec5036e27580daa6830cdc1978210a67f006413e81f481e310d413540ef81de001c078533d86960f8a99dc18f267317d421b533780be019427a8594a66b0b6c999c37705bd4cb6197881b8ce607ca2c2c81b020516062c286430b014ca61f283e70c8a190c22753258c520712928c6d924a12cae2d1859b085509ee725842d264a1674595427984f609d41f1427384e609e41f1489391260fd221cc38308714c9e03b84bf08e9)) (q (ReplayFast.packedGroup 6 0xa567ca85190a26155c28a85d11ee201c41708493243a3d5c2518faf0a52106c43191f124561d440f182551a8e3ecc7ac8691002e3e0c05b8ced052a0e0421843739f2a025417083731ee23d5c7bb93971f3e39a43f983d58f76205c23d922b03c60954036800f016e3da40d38cc686e702545ea84f905c201c47b884931c423ebc7bb93971a9235146a38fb31cd2003c7b483d50d2221947c18271100a0a54676837306ee10c617a83e286e71a0403882e10cce0dcc218825506fe078c183880b061e324c2ab8722886301c4333824f048e0b6439187210c4215bc35f8c3e87ab1a043dd88170cca48ac90088ab192607841fa86f30dea15ac2ae8567043210c439885e907a91fce34786931f661fcc7c14f579f2a1a047bb4e3988f64bf2685c3a30095235668587279eae046c7b3437385c21c9c19d86f3060e23541c0837f10be0dca3acc667096e1b4c36087590d5906ce00b849f036602da425cfaf0a523d62248c39b07c512262448490827f10d49074095812a2f5409f884b1c71478e1cd91e29ca3199c72851e3873a479a71cc095027e2f5416d82dd00da00b471c864b0ca6190c9d24e39861a0c4c334802d001a351c7bc800f07da4e2c71c8cbd270e1ab48f1877d1b4d4e1e22a86d5105e02d28f1c66723c61b0a71cc3ed2716351c9c3937f04ee1b5c9c58573274a155424c85150d5a1d7471c53a58cce351c32e8e518ada2cac2894e3986fa1e1209fcbd5012a394409f85130a6a0b6c1868017034e15ec9d2413f9166143c00b806d034e06540c88145073e04fa5aec55f16ba38e29dbc39d04254ed632086430aa94ece32686530aa94ec63c88760a75f199c36086950ec14eb633381c5264a0ea436453ab8cce1b5414c86c4a59719a433386430f321c94965871e8af700942bd53818f0a1ab2728c09517aa0fb416e82db061a34f4728875f27024eac9c553819a7a0b6c18683ed1ca20b743af93812757194c32b85d325064dfc33386d50d812d6e551815716b54e861d481c4a70334f49c08e509097005c42585730ada4e649d0865d05ba0b6c1cd830d0cce12dc369939d0d820a646d3834d07c54e8600b853b036605329cec4b70da64c229ccc1d503a60512425c02d0cce144c9758b690a2e14ec5958619109619740ea8144a3c71ab41be91e2a717144c28b85ef0aa94e1e2b9856d0cba4d6e69692e18236349a7aecf5d07e94b5615092d4a5074b8426752038f3a1b027bcc27f04ee0f8a7aecf951eb710d47344b6d897a157c5b684749a7b0c5c16d4261886a0fd207fc0ff04c110ce39386f2873317bc2fb8476812b0e647b88433012a3e545ea8fb11eee3da433f830b1f3e37c469e87649be3493c0ff821b1cd2003c0138df09e9b169439e4d418d2611a2648c3f5240611a25ead38d1f4d1ff62b6851288670254219938f1a7601c42e987fd08ed10ce219938f1f2510ce08f938f1ec502561cc84331a823d347ae8c911f5e14647ad85290a3202545ea4f759eaa1a4c7a74095881e144c28a86170b06168404a8f5897ab3e745ea868f0d263eb43f98f8097ab2f547b34c91881e32427aecfaf0a3214a49cc8f5d1e9a487495d84c11f4e3d642df80170a2619742d0814a9ebb01c4259848908e93d6e2ab856b0a263d9a648c5191f6a3eac2948c911eb93d3628c88b31eb5350628c840f1ef214742948f751e9a324600b93870a2510ce7bb843310ca3ec47d78f9f1a7a1a04332885f24220fd47cf8fa719222f547b4486580e2124c90e84a31f623ebc7d38e211f663da4185856b0a4e2f54141869125063e0a219c68110ca3ec46a084328e530fd43948d049a833e7c69ec68f11b63eca432c49310ca15847d84c918aae10446484bad86b60b72219c5610d021c3c33287bb112e21ac28684331a0a106c2ee843108ba181c2578d411a7a2eb2432c07126b611d42d884a310ca14329c3c14b0a2a16849c0c6170b0549462e88e210ffb1ff42af4bd5861619fc33386650eca4944435924f0f0e106c9c58bd4992721ac42f938687330e649ce938d19263e5428c93a11f4d324e9c693811f2a324c7cf53a9a5964e9e2d2851299273e9c6498f82a74717bc32e4c938aee1a4c64987b90a2e16c49d3885b248a4e8c43c53a7a7460fda649c667110a21841fa842f192610929d2d27d0289154e1ac82dc8aa3154c3258550a74315dc289539d9f5e0e649c68f7727024e7428c852927424e9434786931f0e333c7c053a58d021d943dc85191f4e3e0c28a85b1244e4e8e23d93a2a73b1a047cf939d0eca1eec3dc847b1f064e8e16e8f690682046c120939f1eb14e0603782951a8e4e029d0c8b31ea94e7e12a83cca73b1a4c7c1539b8d1e1a4c7c34c3f88ea30fc244865ca73307540e981491a4d4e5e21a821b0f5d4e2e25182830d911246248865c87334e3416d82dd00e2124c9ad84750c3212cc9c585c5030a0e647b3865d02363d5c00b814502de32ea9cad1e10a954e4e93e927f27231684212538f897a48729c6c11f1ed14a1e0a2928702993d6e28e851f1eb54e2e03885d308f22d7428b84c1256a15bc61e5389a6d61ab29c3c41b103e0fda9c2c30f05b54e0e08f8f6ca7030b7416d835106920c3c1f1429584ce0a5412748b18f4222c2096c59302594dfe1cd933ca58f00ac98040938bd6024a61ec06d1879224e33b88929b0f) (ReplayFast.packedGroup 6 0x6140a4886586662192726c0110396073c0e4818d030a062c0068145008226ba248c32f0921342e36a8e4c8cb30cbc32c8d0b24e1504e18782f505b5504616d82dd066220baa07c7cd10be00fc1fa8163281b14640a5540b82364242a04c5ef0c36197292ec21b03c2497426b5407827605d214ec07d06a20a7412954058626082a5aec39916b9500e1799384a8030c0433b81eea2570c5c345872490830b7c45f82dc857b0af44204d7b9af6443c88985211fc935ee8958d7b1fd544ae294851f22554ffe0c793fd874a0b7a148c223052121261b18848a7f718043c2484986462122125c35900f2092a98dc2d702290a4613282912635224e44982dca7f31f1c10d934ba69600fa9fbc513000219d495f53f587460b2c1f153f3816213ac06a8cba870f1aac35383870bf21e125aec59b16b94b3e2f7859b0c2e197295fd2cf257d4fc62a085d8a7df11f423353c3834e02c2967c40d259e145297cd2bf0812166c97c532b861207ea182c30526554b1633793c2857f069c15f409580fe0252458c60f116133563428cd4825b179c0965225804a4892224c689089109fe343827e8e5b008c39648c9802a232223bc07b08ed3d7603d8f5ca45f4b14014922ea723003c083802300c535760ea81d3028e35722acc5ab272104062ac8100a7db069c0c752b1a5620f829f5cf43002e40c2906c3e724194fa61508687041d4e96016868d27494c36337930ca7cf1de43b053e58cde42ca976c4bd25d94f8e2518470853f00a4917829ea7c3439c34990c2a51b0f9c94653df802607ca14fc075053d4f762d8855e8c270fa430952738ef21aba3b7d273068d1b2e2cd872289bf137c21e876f0d9545469ee91990d2645429eec6910d1e45229edd0610d22421a9ecc7790d4d4f5e1698116a74b132c41b82ab274a10a42ce939d08b14f5627a8458a7a71a4c347906ca7871de49e153d18d26448a9e1c7090e060e649e153cf8ef21c229e6c47d1df94f2e9e591530d1e45829e5c6910d2646d29e4c47d04ae067a9e3cff30d1e3fa29e2c69121214f0e2d2854ca78347dc3835259905a1b848525225a4b248926c3c2a11b0d4efe23d8472a5eb46d436f91b2a44b4bd4912822701ca08440f982c507464d041f153bd8e121c0419d8e06905b425c36f9098893f10bc41644998932127a477c8dd11dd4eee33791629f5f19bc7d751a38cde468a264c4c909721972965c80b11bb217c90888dd07e515e62bc92ca88ef175c23b53b9820e02c266ac4cb055625e49d28cd51b854e9626582ab12f2370c02d8428889315c4224842aa7370ab4362539787460ab29c7c55f08ea11ac72592cf25d54e1e19a87448ff312a43fc88b49eaf19c47ab52e38ce619bc87a52c18cde426a907c66f2261481e33791c2a05f19bc81751b78cde46da8f7c7d510151eb63d692228faf1f5c04751858cde3d023a6c4a30e9924068e1867522fd223e44789009eeb19cc8234f67a62a233a7aec5d70abd37c621a8df09eaf19bc8c24e218d02444266ac2d31a911cbe08380ae86570b840f0429f8cce0a7c3978cd525820caa6f8d20725c535261078213066208da683c435082d234603088d100bd32de34090b0943b080c3d7c27b00bd1e7e21a8eb08eb310d42c646d785920f8a29dc56308350f5618b92fe852b0c34109427f8542084a13dc17302ea16ac03141138c82192c2be4095812a0a541ea827b04fe005c29d8667005a4d0417082fb02261b5a29dc02d1ca20b841f6866702664bac289851716d2341c21785190a7604ec30c865d03ae34cc02f82150f5d1b5e00b802d07da479c10882df042a0b1c11b91e307c614b469991ef085e14643d7411384f615dc333802d268209fc00b82fb06260b643cf8f7907c615cc0168e510cce287465b865d0932044c36b86ad016a1e140a087590a2928761148a1c8f3f4d7405391ee84ff00b4333934104f639441f6830727160f441c1827f0ae601b43cf449f893e19723cfc02d1ca2199c3cf8d7d046e392c10786bb096e1ab424f93a484f701b4016866726820fb4334879f001a005c18383c507020ddc16f831704f6131c0e2818e87ab0a545ea938f07aa146428985771ee21fcc7bb85130aee14546a38f9f1f623da41858df10eca1a3c3498fb31f0630ec13884990eb11fce7bb867f1f610f5604a829517aa4e3c1708f711a923ddc3f9879f00de3e7c7c1869307a9352617086671eee19fc7d88d470aee144c37d871f0e4638b43cd832f08723de4036879f15b61ebc97e842f08f610ac0008c928fe72b6c0f0922b102e1fcc7cf4adb843639a23cfc6690f3d212e1a882df0746094a15fc0af15b602da14ac095052a212c5ea82bf0a32144c03680170cd200340128c3f19db069c0a34cc986761d12649c6ad08aa02ca425c84b057d30fe19c88658b4249f215fc06d057d1bce7a9811b1ec50afe5ea82bf0de51bd69cd8fa50d223dfa379c2e10cd23dc46648017001a00947ae88612486078c12a81a7079a4adc24c92832756045a15fcbd509260afa2f4c30d0419157628a85170863166c2aa4373862e083214ac09517aa0dcc7ca8faf1eee0a5428c85290862144c28a86170cd215747ba801700da170c0d380df028e07542d0802f0cba01042b3c499016115761ac880488631a0428c85150b62144c2ab86651f3e21ac9bc83ef244d))) (q (q (ReplayFast.packedGroup 6 0x6043824369802219cc39942ef80a604d40e481cf139a0da44ee813713ae1bc4090863507760edc177877686d3073c02981c906d204d448a81a903560044199874b073606043f1831b11b64d543c2474b9ade014a203c3bf077621d47b3822086d3014c09b8135035206ac0d380110666062411c81c70392015c02c840703da10fc36b874b03020da4402474b808200440c48705908a00341f483e50d410da60e4818100f60da43c586a10e951b5e1d186d6887f016402b8041026e06ac0d382390c7a18ec0e4803111fe01ec0398d61166e2d045a28b4b0e0a10fc42388cd10e91c161f683ef16861a8627884a0880f004416786a10e660a02029c4071446014c02b804d0082101c3b787750e0a206c4474705839217ec21b83d1070a1c1403981151ac2238e27886ac911f1dd43b7805300b201340208407031208e44478af91bb24c1a447c05d0392238c21b838506f6253c5a38b4d168a2cfc0c185111692223c29084fb0e9e13c42508e4100f64b12471c05d0bfe17d40d88511111e227e1678280911f07245a38b4116862d245728b448eeb101c0dac33303691dbe20383330ede06d60da81748edf37640298057009a09540f680590082101c0c481c9086e4c1c32685fb15f21e2c422800b030201cc8fa88050e971d2c1f7876e8b77498447c4053880e017419981cf039227644a987751396227c1c2837b07120e044e489cf1a5e07240e789cd13ba245431a83b713ae1bc4029818313b61d3c2dd888f0ee5060e0c1800c80a707240e789cd13ba275c378801300a6271c0ed8dc50cde1c222ddc6350c5e1d3c27d85ba913f0e8c0e38437260e4fd41f18601058a1ab23bac953080e01740c481cf0392238c44f89d100aa1dd244fc4370bf64c1c2178af9113d238e1c2837b139208ec4e7489f8392073c4ec8437267217ec4eb851115e51dd60e481cf00ba276448a8635076e18bc96d89cf0476238c4e48183070a276c21b85fb0c02275c4ee84fb0e9e16ec44f88f90ee9254e0e481cf00ba2764199802712a205d2203c05d0666073c0e48407004e01040ba89d912a3169c2d5c51315c5101e036800f11c60ccc20385ab035a06240e381c9022220bc1f183a30c0a254c11d89508b5701b400781cf039227244a79416880f003c02e8333039e072405680a313a627640ba85ab0b4e2744203851313ae0fbc6c78dff0aca158c7068df7004e1a2421548ff8392004409a870511c60e1416780a300ae206c14048e3839e072448a800c908b09540e4804d00ae01640f684070f16211447183ef12ae0032471c959001921164aa800c900b2d8411d8b508f17344412b8dae8edf2d9411d8b548e972d4c11d8b628e67015c09a81f283e319e40f84705929e0032375c7e30559193e0ed8d31051236a2104c23b147d06260c4807904110d1e08a82bd85921b1a137c05f06621bb2122c6ef0f15082610483a51ace06241db83b50c5e07340e381cf057a20141298251058a09bc1f18335065e0cc4327817f048a266c4d386eb0022017c0119325135a1d4c1a3878d0ddf211448746eb82fe07340e789a7135226646218437133e4dc432085fb0c02071438289a301ce1bbc4d0845d1c5d193e1d281cd0396073c4c7824581ae091215ec359031109162ca8645038908266b38189039a073c0e48991057a36240e68d6703960724512837b0312071c4178491066a0cc45208a3b0c9e28f412281cd03922954520863b0c6a0eec10481cd03960724512863d0c760efc1dd86010d3a294c92684dd0f0a231c3728d248c9f0efc1dd83b70062076c12f8831103a088215ec64f039e359c0e481cd1322071c0c481cb144a367c1298a450c7618d41dd83b7100a09446bb8335065e29543998747057a295c37588e28e6707240e68a4114aa073c4c880db0396289431d863507761ccc104ca570dd6082469288fe8e670e1430086a50f0a0ebc21b819725d2052c30d93f08c9f073c6b381c9039a26440e38189039628946cf8a450c7a18ec1df83bb14b209446bb8385066a0cbc52a8a410ede1d2c300869d0f0a294c37284dd0c9e1cca3a5c1c9039a0cd41978a570dd61d2c4ef8e4e8edf07340e48a450c6a0edc1da8747057a295c104876f11f10af60e681c90c7a0efc1db83b50d3a294c26e82bd068d367e1d1839b04a5359e0c48d6707460e6c03c82529acf062403c8d669b130b3c164824e9aef094c12882c9070a0f8a6b3cd67031135be09a82dc9acf071c19983590f7a0b7402582509ac313dc98d4af3839e07242ff85f513a6276c572c3ef09f637fa290c5211bfe35bc2948e3a8a432b946b385211c112b9628e851f1aed2b8e70e8d9f0ac638d20c4c1891b11224e18088928ddb0e141f182cd059e017a0c4c189023e379a0c4cd6100220fac0c482dd1bb2236c72680dd0a2e14546668def0e821e14376818723f24ad2376c1cb03921bac09b8ae315e61bb457846eb839a072494c8a40831335841f581cd03920bec18182d91bde507c2e585d526d637cc0c48ae5028204d42898a4d14ae1d043758a5495cb07340e581c9144a2b94579813b0e96144c6d38af4831300441d28189001a008c0e2541f85b2145c28a81410326065403992b4a83b0e0421b541b832650661c09304a82f01040064d619ac2046c6c45415839a072c0e781c9144a01344d752718a1e) (ReplayFast.packedGroup 6 0x20744818823108e231c21e84130396072456e84a3077e0ed431781cf10ea2bbc35d86b715c22bd4147878d24de1a4438980c50fb647a2023c047014b072c02980910392073c0528041026e0e9495a81c5128e190c06f937a814b26bc95a89c0808f003c0488053031208e40e581cf0392155c04e80a5000e00940248047008226bc4dc89bd015e0e9420893691a7206044d940a5814a04de029813683030a0c1448dcf02f71a1c90a41378396072449c8604814b155c04e80910666014c0e581c7039e0e940e293250c8618749bd88cb01be2534489894912860164088894107c60d3c208837d1c4e1d244a5409d81220ccc0298027084e10b4975842f0d122b9c1d2831a8123073402981cb0392289404883a503124ad451b809d264a07143228627014a01b40e7898f022228d44928239026e1bac5154137813a07340e581cf131e249400687e3004e011451884111a720a246e740a5839607340e7898f014735841a3409d839607340e7898f0c7a18ec018800f009e01446b08a27146228e404e8a29080e095c68f409d9ac228e41679373146a21d420888cd108e10f2048c053039607340e48a25039e263c06b8a2b021a0e940c481c7012228a411d8a2f267a072c0e68053065e28b40488a290662289c0ed81cf131e072451280cb004624940da800c8123072c0e681cf00a6263c0838189047202441e780a48123014c0e581cd039228940e7898f021a0e940e38ded07c5014e04e809100a60e940c4863b039a071c01880a3065e0e041f1817f05b206c416786d7021a0b5c95a817b030204dc02281c5264a1904313941d02820824137823b155e2ac45598245156909be31d81cd15162a3c5498a97048b104426f42098c6a0edc1da862f039a2a0453a8a7f14fa2a0c27d87531085060602983a501460e040e3832f07c606c408681808363082404e8053070205fc0e681cf134e062416c83a5038e0cbc1f183b7076a18bc0d882c727ea017c0128023038a4c9418d862725e106c64cd81b10dda008c99289ad0ea61e34377834484130274029838102fe07340e789a7065e18d41db83b5002600441d782d9060e18044cd86e513561d3c2dd877283030ebc32081c48147028c0294137826e060416482c700bd06060c0800c836b004c0088d57023636020d8c997132a08ec4cd41358cce1a9a052c3d70502004c996409d8122014c04e80a382fa0b7204ec1350369024602983a5038e0244199809d0222028a04ec05301220ccc04e800f074a06240e381cf014a07140be81ad034e1e2448e83e304f60b3416389190476246a052c0910c86069c9bd4091813a003c0e681cf0122041c03589110019024602983a5038e02940888091014706b41f14091831208e402980a5022205f404880a3256a027400783a5039a0cbc19881ed026e00346eb83e7126e24ac494892f0302076c1568db51b760c442b181ab93ca412a0c0c92b047624b209bc9310019029604e800f00a60e940c48239039a071c0e7826f00be26549b18997047605f44cd409d80a60e941db83b50c5e07340e780250046071499286430c3a05f40d3937b013a0f5c088831b134e266c4d6870b0ea609141a2409d80a60e9401181a7038a190c9bd81ad02fa189c30e92b5264a00940c482390c6a0ed431781cd039e4e5c966832f066202744d389a1133626b44cb875304761e344ca8907015a22844cf845d0b790276013800f039a028c052804503da02740d58137151a2a3c5498a9503022a2a0d5c1cd150229ec53f8a7914ee060622e84111c2104de0e6823b155e298c54d8ab31562076c1774053831208e40e681c7039e07240298991026e003c0d680a3020e044451e8181004a4e5c51f823b148a124402181c9039a290451e8a3b03da193a0c0c1cd00a6072409b806d001e249c0064137839e07240e680531322249c09b81d900264cb40c08a3d059e20bc21f81cd0392014c09b8013031208e499681cf1322060451e82cf038e0e141f183a714b220bc52286d7147e249c0219297044e060c528875311b64bcc6ef82891aa5060609b8013039e07240e680531322249c0c482390356010c96d8a45030208220d5c255026e004c0c4932d039e07240e680531322071c0f683810dae28fc11d82d9148904de09b83811bb10606021836926c504de0c480530392073411c8137035628f40c081cf1322249c0e38485105e124496d83311482011451d81db0362291a242c18900a607240e68239026e06ac51e8181039e264449381c7148a08ec51f86d7065e0cc45208a3b03b610fe0d88a47008a12141b4c18325e506c60e481cd1476073c4c88031085e101c0328a53004635820d5c385050106060e481cd039e26440278a3b00a2291c00880150002000c0e380310f1606040d8837b070229140cb8a410476076c51f8d57080e036c5298a4b09ee06ac52692cf149e109c177c4111b6906ae0e781c9039a26441f7851f149236ec2e986a0830307340e481cf132201445238011075e4c1c0c04137839e07240e68053132206241e882cf05920b4c16b8a3d147e28ec529823b148a04dc00a801100a20ebc3c59307148e06062fd8a4907de293209bc1cf039207340298991124e00c496d8045148e0b6420381db1481014e0c4823900a600440d381ab035204d409b82ef00820da444f843f05ba)) (q (ReplayFast.packedGroup 6 0x196c3288c8a868b047c68d431187d249da177c1d103a60642137c11f1a8502ae1f681d103a6196c32880ab094209bc235846d032109be1ee83d301560a04328865b07da128413782c38d0e0b3a137c2c303ae0744177800301d609ba13dc039134509be161826f0cb60fb432b845904f50bbe161826f0ca2196c1f680ab09420fa43518657001a01dc9ba84590d0e09ee13d8da504410b3e1f491fe858702ac328865b07da128400381d103a628046d0811f08f238da147c11b247a357a13dc3cb26d204166a381d703a20412137c6510cb60fb405584a107a60f74140826f00260fa432b81d70cb619440ea828f00c2003413d846f0a9a113c55f84210a2d0a3e351802703462afc0de81a30cae1924388427b80260fa4006846f0a2a068a138c28909ad09be1ee83d3247a0a02122d23d0347068c0948d54844333dc21a8e1e834704a408e8d9a8253047c08d8d70820b2d9c08289f901862742082c1d703a218ca055c0ab092638aa055c3ed04aa11ec324865b0ca2116c250827d04e21a8c34f80ab0136041411081291b5a36dc0d18d33099e12a43d382830d0e1b120d1c1d703a200a40d14129844201fc0eb81d11a3a0024122812903470aac07441298cb60fb432b84510cd6116c32481d703a2133c36282830252255448f897f12f602fc161412983461e9c6a384a91c3d0416328865b07da116c250869f0d4a1a8c138827d04aa11ec32483cb020a4da409484cf04630f9c93c412987da195c1ec865b0d8a19ec34186850e86113c296812904621a4c137824106824d742d88879240a489c43d851924561c040f186e91c8d09be415882523d6217c91591e907ee078c374851905c21c1c72341299b5636b469992131b6d0416328865b07da116c250809b015609c413e825508f6075c0e88105097e03bc0758283005604a46d58dad19ce36dc6c18693047e10d441391f123ba4de40af889a8253074c0ea82310d2608fc415882510be48ac1fb81e303be146409481471aba086c670410588f6196c32883ed08b6128413e82710156026c35182550946132c13782830f4e36b4082823084df132c251847b03ae07440748009004609bc6d58dad19ce36dc3498681086a48d2137c4a308f60f2c11886cf068249dc420423187b20f4c1ee83cb19d637240d18230820b0fb412a8105048b075c0ea88d084430f9c944421f9bc2067c6fe42118c0210da104c2f305b506d62d28ad683631a2c3914189860219dc383418788fa48120c0c39f27f905ee1a9807327fd0246048817482c30c5c9998d3c826f1a2c1b940d98a2e14542cd861f0b05035e34583170195033e30b8514819b1d0c70393a6819708441638212814b00b414c820f05aa4c22051c6c3098e1e7204ec33905b502462d085a70a2501768eb912b0b3e332202cc44f08ae0054205405785a6046202ac59b0bf21972029c3830f09013627284a10bfa1aa2023c05301220ccc023809d074a0154026831b0046072c0e78057002201749bd89c10b4e11242d54057813a024402381cf00a6072c0268913094d013601181cb009a016406c80cb001a0f9c1f589411286015c20889470c4616842be40579b26047c70a4055839e072c0298091008e027402b802300e600340088055009a01749bd89c10266254202bc0230cd6244c02b80d7041d0276023802300a6072c0e781c9135e505449c809d019a003204ec1cb00a6072404881cf135e015c0238ae712725054011863d0c5e033c44580a50e1604dc4bc80a3013904de49c80bb0962027206dc411096102960e481cb00a6011c0119415039e26bc49c809d019e222c48480530396072404881cf135e015c0238ae7017618f431d83bb076a18bc018817b014a23a43988af124de12c457a8719014502965ab843d014a10449378aed0e3a2bd2067c1c90396014c0188091008e008ca0a8ae7039e26bc02b863d0c760eec9598873019e2bac0bd8137014a2bd4385871901b5033e0e581c91272073c06789ae826f21cc95980530396072404881cf135e015c0238ae7017618f431d83bb076a18bc018817b014a1c2c937890b111a12c42088aed0e36036e3988af0814b10f4051c333081e104457685a10b06160418d861707361454a0382dc813b033c57540478122014c0c481cb039e07240188047013a26bc57380571ac22b7457780a315d64dcc06d82cf15c22b7c052881d118e21d2052c3bf0776087c110828904ae33fa051c1c9039618f431d83bf0776028c57a8875074e0ccc46688cf108e4c5421e821f082207dc576871d0635028e0e4863d0c760efc1dd83b50c5e073418480a309ba1a4446188cd119e240c423931524de10f410f867f0dbe104438787650fd6493c0b08bd11a550276023809100a6062431a83b7076a18bc0e581cf074a4ad40e293250c8a190c30e937b0022027405289b9122627044e289c3009200340c389b70ea604da051c63d077e0ed431784dd245a1e3204ec3a5038a189c3229325008e028c1d281c5256a189c04e80530396073c4e089bd0822387209bc9b706660b74a03884309f626fa052c04100b204542ca894105922bfc0068b0b0476061c5914047808e4aac0e58053039202440e789af00ae044457380a5008e062411c8031026e07dc9cb8ae10512351209bc1cb03922b7431e863b077e0eec10f88191042) (q (ReplayFast.packedGroup 6 0x368c08f87118c76350a26ec43509b91bb611c83d307ba1bb2382cda303ae074c0ea87cb0fb647ac06282410dde053c37ec087131d1bb6140923d0d411af603b932285170a2c1ddc6bd073f368c08f863b1a350a2e11c806903ae074c05a8d20837b368c145806d073e06f4684923d269106f61a0935d08da0b74145806d000601e431d863d0b620da41cf86ed00d206f4349847d0dfa34cc91e83010776481237ec1d103a61a8e37786a30dde368c0e981d5029e1ea4378c08114651bbe6d181d703a207544e9814f133d06f66d181bd1b711bb66d18db1247a147e08d8d68873f0d049ae85b108da0a2c001806d000e01e431d863d06d201a416f82dd0cae075c32d83dd03aa0e7c7078d131a6e37f434782570dda11a428f84a309524e5c1018df91c96017c22c46ed85c21bae989887a873f01b41708d210c7616c46d1825703c6202c90886e91a7e0e7c10f46e988fa21e21cfc25703c6202c42f863b000601e4324806d03a6196c0ea8147073e1464287847d07ea38cc217869111461ba21b4c1d303aa37846fa8d0f1bca1a3c23e846710f648041b482208dd30f4c1ee81d904ae0a040f180bd10120a0c59e46e7a4822cc2236d35d0c9207440e9865108da17620a8cda303a207540a88b5f029e2aa20a8cda303a207540ad8151149106fe0eb81d300e206fa36bc0110fc51b3e28c92048d7b075c0e980710162005c35046bb8d0e07aa35bc6570c9219b493b867b0d0a160c64792268d4b0d0440046a395d202045a146a1834618ee0e881d30c7518f60e881d30c790ade15b82570f69193e92d8069256d18f6039818e8c77174c03d81908c6f04ac55d4633803e4e62318c11b19c118be1ad8b6e86e70dcc6724615843617f692581fe8bdb36f491e8d708b7b086c0f045bb902a434207cc1d103a603e22d5c2570d9d16861ec83dd046a07b22c5cddb04363702147c28f24c514b612b8800833b27044f88087142902f60eb81d103a6067437380bd17b6020458640bd817a03045ba451f8d2616c443c84690946067227dc7b909bf2f4459a926289bb075c0e98d4b164e281c0408bf2897f01a405a44918d261fe2242c1d303aa14fc90f446f89161072236c07b031d06760eb81d1033a11b423780871392030c4f3446f83ae07440e989b3018626ba236c1d103a6021405f808315bd06762358083033911ae0eb81d313de021c4de443f8c9207440e9865100160fac1dbc5d9032103e6039819080d301a491e81a300d203e41bac3eb048b1a1c8ff423f8d2608fa07cc06901f20912091c35d0baa4d7207cc43f0c920f2c091868301f2195c2c18841031a145a110c2211b150d9e598828fa3be2f42091c06901f2002c8ff40f981f2361403483d907a60f741e5828e81f310fc07c8d9500d248f408d8d6a81f3048c1b3806906ea000400482ef01f2362c91e822081f307440e9818f068216c4034825503ae1a4c0cf824108f6209c41591dd242211a433984a301de0a0c26b8215076e1a9c35a80f8876f0f4c328875d0c2a1e121bac12303ae07440e980e901d61af40c881d103a6063c04d83eb01f10d9e0348d99037b48f410f41239c560dd421f86490cb6133c1e5936900d209540e881d30d26048c69d836708f618dc680867308fa34dc1f28021081210bc0de8b83048106f641391f1001a34b49b781bd1aa10d9e1ba825505de16c40cf828b868207440e9818e824709540eb81d103aa048c2548dd105120a2c4e58997029e3652145c693166220ac9088289095207440e980bf15c20a2c233847b010618dc68b428b8b620bba091c25503a2074c09183b7033a11ec31b80831a4106760e881d3161e02f457541238d2609540eb81d103a607544fe89d5134226f4144828b1ba211ac23d85eb0c6e3434339847d0c6237340108409085e105c43391eb248a09042348123029e0d9c305819c88d707440e983b686eb10fc324865b099e0f2c9b480691bca378c69a83751bc612a40eb81d5134207444ea814f1b150dd623584a90c9207440e983cb017a2bac13e8d0f01062dd4352869f16f61b1c362837516f111ae254827d03ae27f40e98b0f0c920f2c6878083185a1a9434f8c350d8e1b14619837586ea17b434188830f3a23143a3858a887f01a4210c3e708271a148ff43bf87ce1a248ff42218236358a10fc11b1ad904160eb81d109961bf207cd1ff00d1026e324865106ba1762034c3d307ba0a0404d806907ca19c4658866d01f21a1432b865b08ad03e60eb81d3003602c41f286710cda001c1ec83dd03aa017c343823280d3087c04d83dd07a60a0432b83d903ae074c32d81d501f20efc0588007001601ac336806900c2017c227868d046501a603486570c92196c22c86850442133c0824407a43208fa1dfc3dd07a60a0400b82eba69e35ca07cc21f01360f741e9828100fe195c1ec81d703a6196c32881d50cde0efc058800f002e08dc22c8555060e03e46e08e4719ee35cc1758529154600e457b43bf87ba0f4c0368280877735342948d26843f026c1ee83d3050201b40eb81d30162005c6c88d6881370f741e9828104aa11ec055809b093a07440e98191031e16c41a0821e876f47640c743b58c9207440e986510322063c1af85d8873f074c0ea9399028e0b8428c880c870b0b8497e40aba4b602aa1b9c11f19e10da63d883f6868f) (ReplayFast.packedGroup 6 0x6fc1778da301ee053c063c1d703aa08840de81508077103c04085b1016a01a40df81d103a6064c1a081d50156075c4648da31c5237a4678869301ee104c38280c705060a243428dd523ce00b41078215007605940c88d71000620a2177c1d50156075c46481291a02337426e8d430156368c0eb81d50c7612140348d2702ca0eea094c1d103a601cc0c886bd0c7a026c35e80690156368c0eb81d5090a046c68181bf029e0eea082c1d30b4211ac04280831605020609480ab1b46020408f811b1c2e12146b540819b46054c2ab82ef25d6128c082807b00f201a4039806d03ae07440e981d5073e28945288991147a06340408a451a02343c1b4823b0fb10bbe082807b00f201a4055807300da000c0ea81d711920f640e983dd07960ab411a81f105de0f4c10fc1531b4504166d1815303aa02ac0eb88c90aae0f9432b810524b60ecc10f8685068e00b409992dd080619b21a3c06907ba0f2c15681d50156075c46483d903a60f7411a8347256e07c417783d3944e264c52d8a5d1b9602049a24347815607440e98001085606440c784010a26026a10fc06903aa02ac0eb88c90aae0f741e592eb055a0f4c2898347043e00042008426843f02ac1ec81d703a2074c1ee81d5046a07c41778a271326296c42a821e88a31a2438f43d383a2074c0c7809b03210ece05584bd1ae90e7e0ae8da286e719e432343699a1e350468c41299b4604a41b4811f0e650da692d812900f618ec05581d303ae12346d181d511920ecc137839f06e60da407b81650156368c0eb81d103a60f4c1ee81d525de11b426e8de91ae217b400f8145247a095c16c828113d205544e4439f8156074c0eb848d073d0da631d83b304de03dc6d1811f0c76074c0ea81d7131e02ac2468de90dda2654043848b133d04a6094836901f104a607c81d103a604a403992ee825303e49a781230252137470b41298156368c0eb81d5119204a403480ab1b46075c0e881d303aa007c95b84dd1bd2350c68d8cf101ee17b412b8995029e272221fc5771c3503e607c934f015612146b943478156006c228421f8102340207cc1d50156075c3248657043e15f446486510bb2074432d925b01f230f403481a3024209bc26e8d1b1bd233c42f680f704ae27ca137c26f1b45087e32486510bb207545698da303a22dfc0aa8c8103a62cbc0eb8a1b26ba195c324865b05b2496c61e821f18e601a40958c0d0102340a177c58b19ed0bae8f9853a843f18cc055c0ab0c76368c08f8e36816b01ec17740ab85d6074c328865b016a128400b821f03ae02ac95b421f843e368c21f8d13068e005c28f4347816a0d1c21f8d1308a3075c0e992b6887f194432d80b500fe087c2504347868e01a21ddc22102a2020c0dec087132905460eb81d303aa08845148085131d02d60a880b51b46048c22840b582a211dc0de815106d201a409181d703a602d41dac3451b450da60e881d306d106f60a881d103a606f41b4c0790f560ed20dec06906d205440de81230cae07440e9865103aa152c0a3800325dd0da60a883bb06d106fe0df843e8443074c0ea822114650eee6d181d103a601cc3d5812886d34d6c9a7925b1ada01a43518d628443075c0ea8a790102267a0dfc1d703a2074c0df8ae90102274a0dfc1d703a2074c0438085135d06f6337927282a305441dd8151037a496c0eb81d3097e343a0a8c1bd0d42496c6fa8de50d1e06fc23e81d303aa1bf42d8846710f648041b4863d0442054416c934707ed0da60de86a124b637940df847d00fe34d41b4822100221bbc07b8cea8dfb496c6d183d903a2074c1e983dd079607549ae81910006046c0a888291ac91a860de8da324b618ec08f8de889bb047c6d1428b949226440418a24837f06f492d8de0837b368c0eb81d3047206f41458d13016a01a40df851e851706f411c828b00d2368c0eb81d5023635a491e8db104ae10fc0a787111329114608f8e00887f075c0e881d316862b7c04189c88827368c0eb81d303aa02fc377814f0dfa2652145c1bd043f368c08f863b1c0106f611c81bd03ae074414586a100d210fc3788731082634fc039845125ca03a41418243104a48ac10f84dd19dd087e6d18011043d13766d1811b1ada48f46dc8257183e0aac6e944518cae196c01580231c26114426e8cee88271bc411c806908fa1d2c3a784650b42221420987b924c91d3e0eb81d109461d3c07c80ef0b620a0c92986e88e9f095c6d18d33247a4b823a5cda303a2075453c814f168516860eb81d314262fec0408b2c882708e421f80691b46075c0e884a30b56104c31e807301d2000401480230236054416c93990b423562209c6490cb6133c2098d328e631a8411c806905161a8c715471384ae1ed46ad46a383a2074c23e86a28de31a4c3488e32818f368c0e981d504860924413814f2492031c38880850de11c460e981d51452020c53c46a1851601fc11c81bd1b460f741e581d507d21af438887310486209c924874909461c4c12480c70dda053c07b811f02361a8431d807b0bda33c412b86d7055a29c23a4c07b08e91cc63488da30c76047c721471185061af4145873100fe368c08f86ed017a1c42398c3e9051601fc6d186570cb612f438982890dda1cc408f86a10e6618ec03d86d708a2137467847338c76385a398cda3023e18ec6ea47138d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68a3d4c3031a7906c618b81b08f4b01ac64347a38ce64874249827d263e131422a86aa8f1f0c6c11180b48ebb0f2418982348d731e2c8e586df23910de610483ab0eba1ae414c80b506f20df497d478b8dc61b848e947778eee463437191808eef1b6c36e91828eeb45043b9c11f20bd1dbe808811b20f91d761d5820905322c7405a4209861a082227fc87d23e213fc20a40d7a826009469e868b062e035c16f837704251d5e00087538d1215dc3a7c5170a2610b45b486190bde2cac05e41f385720dac1e141a3873607d40f9833103451b2e2d286ca84170a5c105474b8122169c9bd809c8caf1b6432b46318d0618c2271c4a9082d091e16e824705bd0a8e31182a2809319d438383e5003e4df40a582dd029a0cfc02492da88174aec90e86190926006c237867109c6102c2d1887f01791cce12b823e89cf132c27383b12611091e1978205048e4c640254305803a0c12398c01f018e122c35e471188fa23da27bc4f711c51c3698881e08e0b19f484e46fd83224a940ca46f180da005c0d388cb241a4a940c846ef802e069c459857b09911bb6362858501a5060e334850f03051ade35b86648d9f12a43ff46b790d6217c20c85571c4a0fd2351c68f22d51a8628985b10d9d02a603c8ccf0baa4ddc1af80a903291976435885f082e207c1f9465180021942149c5d30526145a32dc299016919662e18ccc812f025c28b46578cfa19920c1c183028d0a4e2e9807b052519460d393f285270a4c28a464f85ba2294025464980f209e697b82790aa5191e364842d0f0e33ca31ec37d0c020ebc96d463b85aa0cc405a4633a6d6014c1c4814c8c631e44361411791b62362022c4f5008a045a06dc4d301b518861aa8769074e0b7a2f6c007000202da2c2c3ab0f390f061cd80b4877b0e6c0d14083810604ac729403b807633f21dcc3b9077a0f042c2816a8b431504289459987424d5a2c5c61109a622ba2a3c58f07de4aa215ec2d7057914fe34a866c8a770cfc2d6927c8093012493f44e18bee13b405e40db8c1a036a1fcc32507f104f6097813c82af055c0b4413d89c20c9409e45258aea145a1bbc377073a02d228fc6e324a90a5637185b72435094e3438294833b0a84129868704fe0e6c0ce44e78996370a110c079044113760a684c9987e051a25fc00103c20fd4170940c818f35d43388b71018e11ba257c5310179126633e86e123e63412100c20123be08fa145c53d0515015e2758056891b1d5c4c58242891318843604485843639b223bd05320b6158482b446d978e178c5dd446b8d024212230c5a3197d109e25b80bc883f127420644139f76047c7ec44039c92433487785291fb1100616686a887f304bc0b543e389a2117425742b587860ad40d04173867205ca1eec01f0a7e0d121ecc5d525ee507c46d43d38d1a4bac5b4861901790f2e21a84a919210eee2db93c8876b095c0f143b38c3a188c28b422b845208ac05a42ef8c3e102427282ee873f14f41a243958dba22d4431886923e2480444b875107ee118494a4345868a144a1b4c4e709e618aa1a7c2df05b6478c1bb80b4868f047c81e403b8076224a1a2c03b257d0bbe01d92f880ab00ec02a429380762d72145c03b27ed09e601d865884e700eca04426f80764b3a134c03b0931088601d8d86843f00ec9c74203807613220f8c03b24a1075e01d848883ab00ec5b641d380763de20e8c03b0a8d071e01d8272837f00ec9bf41bd807609e20ddc03b052506e601d92b8834700ec942419d807609a2025c03b0095059601d8c3a82ab00ec5e7412980760d3a091c03b0a49041601d839481f300ec20f40c7807621c205fc03b0f4502f601d865c816b00ec1f140ab8a3a481204bc03b0cce10b430c8b690a2639449d1408184ea0b540f8406980ee1c32030c66316f900ee0e981d7015600ec00d848d0c9d00ee034807b01560184091803b0a7a328428a85570b6203e201dcda3023602ac03084851af201840918da3023602ac2428d7f0db601a403c8d6300f61bc46b6803b0ce211ec04b40619b46046c08f806900e601e40038003010200ec23d80ab03ae074c0ea81a30bda37a46a18145028e095c17083f900c233c40f1809ba3de27ea034c03b015607440e98191031e01a4245809a80d307440e992ef031e0d640c885b10682368c08d8081007611ec055863b090a35b40348d631afe19c40cf869304ae356446983011af21b6c0558671090a368c08d863b1ada025e1f286b6810302046d1403ba4b602ac6d18129007609bc24292e081030d1405580811b4500ee01d80ab1b4602041da803b807604a432b864903ae07440e980970c7615f405a80bd043e2ddc576808313b102f60eb81d103a6075414540b583ae075405a839f134a074c0ea8a3701062b1205ac14f1b45025e6d186570c92075c0e381d30cb60f741e58069099e06fc08280bd037606e405f82ad018e055405a85830e1605944f689b113d213442f5871b0e3a27d404b87a50b32239c3c741658e1602d40df8da3018e05540eb81c703a605944dd8a0306e2080c38d871d13c2285c50c832905721e94951416583ae074c0438317136905461b5883a816b368c0df80c702ae075c0e9819c8077368c08f80ab1b4600ec68d8081890a4d2201dc2ef03aa02ac0eb88c91b4600ec2428631081e02042d880b500d2) (ReplayFast.packedGroup 6 0xc8c1b581db216207e40e7815115a22aac56487a1072e0cd4023883b2586381c44892ad01b62b3a0e7c1f903b60dac191833f158e2b0c55487a1072e0cd402382b12586381c43b92ad158a036e06d828904bd05462c7833f09b20fbc2f18daf219236cc0a88aad159a0cd42088e0715a905461cb88c5109a180c3088acb0b3e160a080c8cf0cce1a0c46486d50d3a07bc02c88cd0d36101434386b50d621acc066833f0cf61dac080803104220c8c0e78151151629dc55d8ac115722adc1b581db0bc61844268821d1b52011c1a1421d872e1e8419f825d109a20742c3821d23ee0d0e0fc8aa6839f0ae41598bd882a3073419f88c9119a00c4108832302a232545f98c97184a0bc41b5809904b905460e6833f1192233401882110646073c178809902a2309c64c8bf506d609720a8c2f10fea178c2c981cd09a2054418e8c2a82a30bc43f883430b2607341918151063a2fe40ed81c9043a1b940fc873f066a31f218ec7a10c2218fa0e7c06717ee073c03f8087022a2ca413dc023071218041d7806482a307343fa827b05e2327c5fb839702a10bc62c983f884f71e8431c83f9193d084662a8a9d182a31645f18c5318a2164c0e6832905660e5c3d084d10c22178c428863f109a221c3fa836106e20d940b58b1318920484108818500fe315c0b3c45d090504060808c55153a305462c8be318a631442c981cd06520acc1cb87a109a218442f192d710a218fc42688a9115e221c3e18365111a24343c686df02ce27fc1d8845500fe02ec24183e308be17948f44167856600cc71f41018202059c17882b904f50bc65fb89eb17f22f645fa8bf30b2604bc01980c109a218442f183b884f70dac0ed90cf1d0a0734191827b00660bc42c98a1113f2282450385230f420e5c26886111099059e1d8845500fe02ec0b382b9039d059e0e6832317ee2fe45ec8bf517e6164c09787a1072e134430885e3114e4b5c42888a9115e0264443888d121a059c24184b10f1a117c176d36f10d607420e7c32306d6076c1318835106220cc94981cf193e04bc17641cf839a1e8442783971852309461385930bc6134430888ae82030c8c5458a7715822ae455b82b3072e0dac0ed87a1020226741d8807f04c64ab46df92c2820313441598323039e0304042810103e50726191836b03b60722178c323006604bc50889f913d61e841cb836b03b64a7a171c1db1cde0b8c594812f14610b8e098863685630c8c5638a79151a0e5c0f9425d8f420e5c12e41c9825e0bc41fc40cd8daa033209ec0850bc6136409e832714de221c3d0860f10a105de5c78a6d174e227c4f140cd8d060cfc46688cf00b2231c46988c90cce1acc34d869d0d621ad4342840503de072432586430b3e0c740bb8bb9179629ac5cc8ba517822e345e384d90f420e5c30782b1064a10441b5883b1162231448788911756220c3c684ad066a1d1c22d80cd0bb105de19f88cd063a234c46482e317422e545338bb717122efc5dd8325025e0ac4269836b0f420e5c46288b104ba179c5d4809915f60cd40bb838916760b961d280b485c713642f182e305ca2f345c78b9b174e2f0c3d083970c22224a172c5e309b20b942088b8b178a2e5c5d1836b05620c9446242e587de45ca171c5e307de136452f8a6914b629bc52e8a6d0c220ac41b587a1072e1044453884d2192227417182e50a5d0c760e68a6914d6299c53683ef082237da0e4c33f119a234c46487430e7a47dc1e7831d0dca1e0405e88d109b2151c23681c9039a18d451d8a6114d629bc31183ef0e2a29b22a3c7a117960fbc702446d89b2180c469846d0bc6151c450812100fe10dc57b812f0262289a236c60311862f2c5cc8ba5171a0dac158846d1099234e2c7859714d511b62f188831756185c458846c91a3180c4618bb917422e545338bb717122ea45df858f039a134c158836b11621e844268bbb0c2e220a02cc683119a16a434d868500b1233e34188c90cce0b5434e86870465231e463869b175d231e341833f14ca23345d98593039a23242f186b30d3a1ac435a88c6919b1bdc7a648c986761be439f433f8b5a0cfc3a14233867a08d47f78232918f2e1c5d88bb517262e7c532861109a21e841cb889385620c9444948c58f420e5c307884c91872e441c9838f17390b9e26c858f0bc6151c173884c91470dac0ed89889143178c2c788a911120c9a44fc0850279224e1b5884c84f7224c13d8a0a912700dc0198aba911f2f2c0fc8c7e9117086c7484883910617742f18bc891072ef42ed8bb88e2b183c3d083930e2a383496b48758c8a194c2be4463a412118a438c66f279d208e4118e3c90d347dc16d474187d638b49aa92770e8249d242ac2db09ab215416f41d18cfa1352034c06900ee074425a8d748e8319a4333874127512156065821326820dda423c2fb15b10c860d38320908b143c0c281489087145c28a88298ae614dc05e4827803e19e4411c2ff0347068c16d48218cc22c8240fc53b0e0d206e29e801b0cea0d123cbc7970ec520662c99360900b0c2c2c840e78c4e039c9d04415886a1fec20a84690aae16c471183f48fd7004497244c78ca211d214ac68f0529109e26384268fc71a3c25482948fb30c0c16d42cb8c561b2416593968f970c0c3dac2dd05b60d04184828e8f631e6c18c92e68f570bfc16e82db0ce6)) (q (ReplayFast.packedGroup 6 0x404043864101261e1437280db00c602cc07f853b0296288c0418033025a04ac8fb412d8072257448b895f125224ec18f8035806a04b2095c0870c82030c1be80930f0a1cdc1cd86d500b1045648b813d02ed00e61f28e99006e00e448840ff8012001403183e507d6040429d80cf800a002c059800900c619a40fa814b1446020c01980cf01fe0fbc7428037124100ce002814b0012018c33481f512e225a44b0891f05c600cc49940db813221a416b80870c82030c1be80930f0a011c33587370f3201641cd839d0e4a187c36440938ef202643a2833505b5021e05e877d008e002c34e83e50d36001405e8601016e0fac0808099029a17cc06683e7089e024c06d896112ca258c4ad80cf127604c40438ed88127002c00280b707d60f944b8897512e6259c49f89770b1e13641f780871a2a3c6478d85b50125036e023800507ca0fac0808099017a18040a685f307ce113c1f4869b0d3a04544b6896901b625bc49e8131200a401c2db900e822b011c005869d07ca1a6c00280bd0c0202dc1f581010132053433481f503b604544c18945010e3b5408e8efa822b02f4300804707d6001433480990d3a07d40ed83e5020205343c0840282031bdc2fc854a819b1a7404c8047001219a4335833d05aa3774119874300b20aa4066821281ff033c06d81db12ea0fbc4b940db92da0fbc4b540cf92ca0fbc4b140cd866a0264023866905aa016434e83190465030e04c82dc810700240028065128a25f449a898312ea2594491803901050266023866b07060cec9b686f91192021497383150daa02d2042c7190eb60b7a02cc7830169011e29f86670d06232446688cf00b2033436a86b30d361a7435886b50d0a1a1c20281ef0202011c0e683290b2e00e404280cf01322f945f58be917ce13642f181f3063a01fc3fa85b902d6073c57e40999192233406d80390b2e0ca40e6809901fe1e841cb811517fa300c26c861101862134454836d06c622245828bf11446061403f81671811030e1cb87a10bba17ac6048b05030a2fc40bf8849168a14ac061819a822b1e842cb81cd05e2050c3fa83c306da0d8c0958bfb16022fb42698115063904ae09783ef0bc620641748fd281ff300460583ef025e402204cc597039a2334464833f024205240b587ed0fe202643fa92a716ae03fc6008c0718160fbc2f181a50a5e10443729321181d03fe12e836301fe04ac5f68bef09b2178c18e412b8f4204ac5fd84d90bc6229c3048185180904ae269831d0bc604562ed818517fd03fe5fe8c0317e2136418e85dd030a3022067c0851192233406d80390b2e0ca40e680cf03b60dac8588e8503f20454095825d01fe0264090816a825723344478cad066a381c39f8cb90f06104405a839b049a323411d90ba81ff0dac0e687a1072e09749b38099255a05ac131825f025601fc11d8a23164a2c7c1be83350781033e01c85970652073446688c9067e055c62e8c7118ca13643d083970c22056407f831d109a1fd41b8836502d22c6462780cf02fa2d6c63640ff8bba17ac6378b19030a288c627807f06ca08ec07f41598f420734090814902d6050c04c83c3114e0d942ee8c4f030a31ba0abc0390b2e0ca40e688cd11920cfc0ab87ed0fe202643fa8887254e2d5c0e481210292084412e8365043a056462d421d8f4213642f1831d114e3134304818518d108466318c6b07de178c0d2852f08221b949908c74839308446318327010e0722108c25d06e20d940e4832718b62c540accc4b09a60c740c285db18c1055e01c85970652073446688c90b7205ac09081c902ae31ac62d87a109b22284067860f18cd055e2cb8169039a233446482110712033c10e81f318be05640ab8c4516b20cd4172421d89a6318c63a83ef0c1a10446fd88a0819f167c2c180cf0b0107ce26981f28423134c58a8b1b03e71e8430888a0839301fc5118b1716362c541cb87a10bc60fbc26c8611063a229c454884d107221cc4448259034a1204254828c810b232446680db0072165c19481cd010a072460e8c1b182e30643d084d90bc6184445388a1013201fc043816b1612073e0908a22839300e42cb8329039a23340ed836b1d0a04546178c39186213643d08611039205ac090812b16220e24300843700fe098c41a92ad0b164b0c2ee838d186e061461141c98f42050c04c81f3114e0e342ee85eb184630dc0c28b10822b0cfc033836b03b60bc40e487ed0dca4ab439e82630b3e01fc08a80231702144c20140858b2e073404240db8072165c0e682b9056602165ef8bdb17ba2f5c5f082f109b2178c3fa831c808f0cfc02382b9056629c2023c8cd11920cfc0238a91150a2a645468a71151e163c19187a109b20fbc2f186111146380c4508393071a021c5438a8914560cd44174047919a232419f804702a233d404281db14f2036c53e40859546021454f4151a19e3a1421a90da810b13641f790cf1c06036c0ed8aa515421e8430888a100fe021408c899881b7178c26c858f14e62a0c53d83230f420e5c30882e705d22132023c8cd11920cfc033804714e629e453e8a8314f60c8c26c858f07de178c3d083970c22380c450884d00fe0db41b18115145229d4011863c808f2334464833f008e2a8c5528a9f15420fbc3d084d90c22036c70188a081b7019c03f8087022a09ec5164047867e) (ReplayFast.packedGroup 6 0xf4e1d891b70d260dbc7d78f5725c6199c598882b104a23749158027183e0eba1e0c36f1f5e0ec48db8f5725c611f41e0816b2776095c1e991a3004e0ebc4fd87d508a90f4e971816b2776095c1d891b71eae11f41b78faf095216ac2328341117221ea1e0c3ad07a6483c1b78faf05120f021e9c3b1236e3d5c23e836f1f5e4b8c1e983e3234612a40b593bb1ab60f7c23243e3a5c63d5c1d891b707a6101c1d643d38cce08541078283075a0f061d891b71eae11f41b78faf25c6199c34982570e661e9c41584a911ba468a1b7c3b1236e4b8c33383c1241e0a7c01493bb06de202c41583d3230a356c476873287a70f0490780290cd20f4a1b7c3b1236e0f0490780291eae19a41b7847d230a0f4e03583d300190dbe42f836f075e0ec48db83c1241e0a7c9dd869300523d5c33388dd07e610d48d1436f8782483c14f93bb076246dc97186690f1246141f18667101620ac6ad836f0e6511b61418732878319a41e083af0f1246141f183ad08ab20ac40583b1236e4b8c224c6930887095c45b43e3876246dc3348789230a3d5c23e885f24220fdc28c816b277621e42d88c890a2a481a1e0c3ad0782468c01592e304360ec48db8f57080e461490692e31eae0ec48db821b07c6101e349866707f311f49658d5a87c746141e9c017079f40bc1e1c11b25810f06971821b019e1a047ab8435076246dc43688610ff605a41fa87650aae146427e8513240d0ef6007835e819f493c92180ce8773326c86843b18526481c08f92c0875f19bc75c43ad82d64eea15fc017057d0ea624983cc82d701e4425816a874b199c42a439f866e0dda1cec07301e50e5e198833705b50e562ce857c8727124c35e438d89464f721c4c22b24290276199809c86e30ac406f436b8cfe0d8e91c8bd086c301b49f6435f87d24cba0c7c137062e063c16d43578ce6436a1a7d22101de00040be80b0860b199c18240cb805a032c9a8834e86ab2b6416d830d01690d0e16f876705ba0e0c19780b4867f130c05e433d8a6615bc288433b888615b42154329898202f2193c6910d2645f2192c11b20dd0c8e1a085b126b1058e0b1814c863b1c0c38485a523ed0c6634484250e3a4bc2182c02d1a7a0bc618b84d485d3086c38642e79d92095c7b7427b8bde2cac13d41a383460b72171c5f30c650b5e28e83948073175401c42b986621e3a159c02b09cd0ac6036865085531a3c28f405d862e0172146c02b107d0a061e3875c822f0c5c08b40498a9201220ced2d5033909ee01683d284df0d4c9ff40a58d0e0292131c02919a9063e19b818e825b0fa409640a9802e02a212fc6dd0f15082e014820a81030084040425d8d0a33a212cc3491639091e009922484670cc41de40ff899603fa10ec5a309c1084e013844880b713d402d93d68423492c26b41f587ca204a0f9c87504dd044e3928721022621d4311859f017907b630f848883cb1a4c20341a981d613340d441cf898a3d720e6c477039a447c2b1912c839b15942b5911a835312ec05e404b90e206a402582d10cde1de4380833b06fe02d41aa87790f2d07267de81b5890a3eea0c7c2cd2579012e3bc866f10e2012c3368701031e0cec0da92f7074e1a1c18d41b58ef21eda0c7c7790cde21c40d4837f0e020cec0c780b50f261d8c1bb8630831f06a41628630806b39d401a8fda8253192c32984a0809721c40d4837f0cde1de4380833b02521a9c0da81c9009649340c780ad86fe02fc0f280ac80970eac025418f8cde1de43808871067606a41bf81290d4e06d40e4818f07ca0fa492680ad03a612841ae877a831f002c18281bd26ca4c1c1d083ad031d02b600583c907420eb414080ad031d07261f283e90ef21d8c9f383570be2074c25041b58ef219bc3808871067606a41bf81290f6e1a9c27286530cd60cec0da804b0d8906d619d87930e8504a63bc82d102521e5c05a41a98cde1de4354887125ee0b643b183a70daa055a0d2c6890aee10920cdc8430b9602f20bfcd3d062e1a2c26a41778a261bec933416b80f20d643de864f04a105a621a937882cf06a41a5818e82c71324289415980220b020abc2f705fa02d20a4c00f2419050e2ea8ccf11b60d746cb413d86060b742d0884501b904c6245867108de168c206412f80ee00ac0ea412d80e200649b2886f263d04ae05a81c7045a07b208ac2f7270904061ac824681ff00ac6d240fd8cfe47f206dc861248621648ee80cfa1a2326c0f040cd85121ecc59840c3805a1a3410740a9834e4ada04cc7c72456480401f8163097d024e3bc80fc810f16dc6a084ff0795020e1f5927680c7000c02cc675073d00e61f5807901520d7c926800d032e038401c4047a452480404783f70332283201cc3a9255d00d610d8fec8067011c33586690012026434e80c306fa00cc19e82d5046602d41cd93b68067030c031803305ae0264325837d006a1cec1a98058806b236c3c2403380c616b42d48047001200140328099036a1694061869b0d3a002c05980cf1446020c01982db010e0cd439f86e50072257448b892912760c9401a40878b5216942d68005036a002c0598a230066020c067800900ca167c2c3864b06fa0fac1f2866b0e6a1ce43c285210eb61c941cd80b500720abc4ae8963022a256a031c0c306fa011c1f2869b000a026434e83eb00120f9c005844f019a))) (q (q (ReplayFast.packedGroup 6 0x3ac479c8fa701ee046c1f9902710b6051c3e9819901151366321861708b2109226ac4bd08ea0fa40f6869724f107b611284bd0d0a1b1406981ed0b09123e10e848f091645fa247c4bd0e91087611284bd0d0a087421492ed0b3a15dc2b9839908e216fc26a80bc8733123c26c421d843a12f4003855f08ea171c2df84870ffa02f210ec4bd0d0a478410e80070abe11d41cc85c709b3121c05e421d897a1a1421492ed0ae6143c10e847089ab13cc37644d18dc21b6481444c98fae0fca261c11f2281130610d90ce897f0ce49c944b19dfe147477c44ad800600040ea4225897a3d720f6c4bd03da186c97680070abd088e1118225016912261868a1c890b095c92188f28907046c84c4131823640b2034c077091604c45b8840d10fe01a42a7403784ae11f401b873289030fdc406885b05c247ac665447786060b7201bc82b104a1f5442f922b011a0fcc01b81de88df078c406880b0a3248446ce851485e3001c17844558ac222d221fc6d90d710f2e33386c30d8a18943ce43af8db61b7c7a34349869202d21d6c01d0f550e1677d811f1dc90afe06582be84f700b413d422b87be08aa119c11f1dd5067611986ac82cf1b7c3478764819f0b7416f8841065e0f1418340cb9de6059c0ce8f0b0196056c06783ad1de63cc41e58ecb00560e147a186d9087e0ebc7a2443f861600ac333868f0eca1c3c92787ef0996191c203c28317a50f2e0ce8f0b075a3cc4065815b075e3d1436d868f0eca493c3dc84df02d63c4a0cec0cf005a3bcc0ce8f45023e3ce41d7c5d5075d09fe3bf9342819f033c203413f8a3a1ca2067c15b019e3d0c7798f27087e15ac14984550cae3cc443583cb027e09fc765445585263cc40b586931e2510fe3388f1c842700940bf40cf819e34f40b08213085a0c5c33386cb02fe00a4003866f00ba332499286d10e4510b60a093048427144c28a866f019e076418b8d3d02fe058416f8001004a06e4149818509ba0c1c19b81371e62084c789418f9dae046c77340d79e4a047c77640cf9e16101c1d68f311e4e033c76584a901ae0f2c7a140cf9de6032c0ad818f019e086c13fc27f1cb9101e79c83e3823e3bca1e7c30924750dde0ab8354853f1a443478f0e80930c0c024427f82b2046c77042298452082a0cec3a5062e3d0c1848ef304fe3c9c2b5829f1d9606741bb81d0833b1a443478f131e6201f40ce43778ad619f443588b506ee3cc214fc67d0dbe199c14f82ab1e261a440e8875110d6263213fcef3074a0c4c18b830d0e8e028c08d83df1dc102966d383ce8147199c05a80a50532083c31d80a283730a8418b813704fe0b6c16f8337000e0d440dc43cfa62e10b21d7c35d079e01cc1d743df85f637621e9c51505be0b740ca941f28310f3e1ec835d0baa1d9c5118194879719f40b58f130d2602ec2548ef30ad607743fc886b0b6207441d7835d1e890f0e348836a8783047477043b199424a44182c5570b621fe20c6cf0b0cfe3d0a065cef30196059e08f8f3881970f0479382bf03b2199c1828f430cfe3c2c065802d06260c3472880970ae6059c0c18ee107b24a341d8818d0b860b7405e82fb0785060e08d8ef282cf0f0479383051e860afc0ec867f1e16098c33380cb1de600b404b92b50ae63944186831310ca046c77083d90762060c2e18003017a059c1e1c65b27390c161e08f270ce23c741d68f311de6056c372865f0cce0c149a985770b62025c2898007005614642f785790e8248140b5847b02363b8429a9413017a1d1425b86d308a21c8c9d69309074e059c9b4938887831a0433e8f0b1e860c5c77992ff1d96047c79c83771e6212a406b43b18a2e199c9a98f430cfe3c2c0658263061a369c1d781bf0daa0a64361418f82d63c4c3498765031e1b6436d8f271e8610fc7a243af8a2a145c16f82dd256a507ca0d43ad9de60dde08f82931e71084e16c834105c20a0c15f815b0cce1a4c1218825245607841bb8f2701963c2c10d8e5d004e084c36c86dd1e863ce41c2c577012d084e15f82e10486209491581e1043639740ad86e50cce47b433f8f4304263bcc664811f0e4615dc79c43778d260d04141818f23da1a0433e8f0b1e860a6477983770236504c770418f82b61b6c36c86dd1e8a3d0c79c838501af3bcc06b8f4502360f6477040d7881e116c0ad86e50cce1d1c36d868f01ae046c3ff8ee10d02504c78587b1062e058405a92ff27560a6436a9283031e1934272938081af046c3ff8ee10d02035c785438589460dbe3a087910c5615bc9d786d302a90afe334866723fe3bf2124c4350fa1056e1d6836f1f5e0afc8d183b1236e12a41e091851eae1a4c0ad920f2582046c08f902f240e069c2bd801702c60ebc28c84350796330c395415b86de3ebc14482bf23461a041c2889b06120ec48db869309520b7c1a0824902b64b021c2c3b1236e1a4c1b78faf057e468c254881523ba21ac90887510836350428485570b62145c90342bf878246141d891b706de3ebc97182bf08f60f3c013802d075e483c0b593bb05120f0c81783cd04aa08fe60f923f047d0afe1d692e307be483c1e78027075e086c9608001000e0f4c12a83c1230a0dbc7ab83c3023e40bc90381a7057e058c1eb8519070a4a1a1efc02d079f0f048c2866901be0f3a1e9c3b1236e1a4c9718f570cce0f4c907802d11dd) (ReplayFast.packedGroup 6 0x1a6e0e987a501691a5e739811b1cf91a5608e811f1cd9196e0088073034e4ee2283c751243647c4283841a8a9b17dc2a646518a06142c902463d84ae0d7423e863c8c9b193476f46398c723fea31bc11d0c6d193608d8ef08c7f047c769463d86c611242d887d519f6065231cc11b20c918de08f8fbe8c6b047c8314633a112046c80e462b823a047c7e245eba322047c83e44499056202c22443b9877221ac42f85eb02d10ee610d83b889a3134481541f986120b7c16d834105c207e48f646259dda18362408cdb06c5173e1f2889486c71a4c9f7887b110a48ac3dc8442813711f404d81de859709bc18d428f8d061e443b6935883cb183430081e51f4e18349c681e591b64bdc19783090c020d74324874703ee0d8c8ae8289051e466c1f385cf0d1219b40f5879126b215e43b182cb0b6228143bf84a303ca0c1c12b83611e71173e324915d25ee0c248e2867f0402095c79c806d09c20ba47584363a5ee0c24324874706c6047c147906686c74bdc46d832f06ba19240fb83630d061e449ac8763059616c42e787790efe128c502830706c2189432f846910f6221408f922b0f72419c2218ef28c4b133c1d5436386c6186e33f8619823e4272307d14d0aca450a1b1d2f706121864307869306c5186637086dd234a18460ad82308c1f19241d5460d839e18048d7860b823e422a01cc0391c35182634084548c0721ac32b45278ac20b5a22ac4550dc247ca147c4a90d020a24147852702ba1b32300c5d50286236c97b835d07b21d9c197877f060d17e63c8831a8bd7155c71282608bcf19c41ee45dd8d26090a2c6c427034913a680b93552031113601382311ca2025c2b9844c899f16342ee40338612226c14186310d9213a401984cf0c324ec22f2c2670169177634985b48baf086c75845cd8d1214aa2e2c257169d0ca62e885170a2a14dc245859b0651073e0e785c48b8f034c3b242e991b60ba497b427184ae086c65282708b8b3d7403d85d706ba16fc31287688b7f4bdc1ae8a05032d16e621a865c8127055c36a80928b6b205441584de89af10d432e83b9901620541dc85bc86cf1a0c26b42ef86ce0bbc5a745ad86660c6a1afc01706bd16a633f91a480d301dc39880688b471de4183439180460e422cbc0270779164e10d925e8b1b48446a044818d26095c23e8480882f10d420b43cba5a60f2a2adc86b2422156a1f0c49d07c1162e33e856b0ee207422b2c67107ca49e220bc58d0aca105a126c5c1199902fe05f824c8b0f10d4176458588fa095c4828241117611ba2bfc68f102235022bec3eb0d7515c633780828acb219c28c924519bd135e8ee91f10f22434426b8309050649d43a686c88ac7127499844c187ca19c493b428b8516018c26044b38966144a174c30905d1125e24b84088abf330c45a4559803648322a7c5b70821152636e84118cca217c44c87d12436104494a41f983f207822a3c43527f114fe95893908a5f1a5427481550ec113f6338801485df0c2427e4015802a009c55e844505de10a21e7c3cf09f914ae1f2928087df1a3c33e856103a2226424c850d07de0aa2291c47d11b901be03784e08a4311f43dd44e1801e138228fc2e1281d13fe23e8cd6885701ac64142038056080c21544fd85b60b7c17086a485d30b8417444fb841206f4a004377a53a0dda27ac017241913c64138e3c827f10d409f44ed84361d4440b91dd245607fc64d85bc89cf007441144e5802600ea1becd4f0169080e101842885030c0433b8cfd063a0a0415c837d05b913861f387e6889b009c05e8427088e3692225c44d089512ce34187911c5a1694259437b86f61d6c9fd44dd8952495a26cc681203103ae0e180ea89ab39fc08f8eb0840715b410140cd84ae033225ac447017912ce38f93870e4911c61d186c6865311c42598328820b19d429e8ca1020a101219fc4b5067d13262df8caa895f145c28985cb095d028616984f10142013c08c44c1802a23aa227c4ed089d126e29b849a8897112c05e44bf80aa1d9a25ec5b127c512b624a844b002a1072247c42f19610e2e29e804a86cb15dc3509352851f1a4c144820117a20a3c3668365102a0e2c9088d410c16200a089d325022509ee346851304f6145a23ac68b26a615dc13d8512820319ec069d24f09f5022e08080d301160eae08f906686333a64260911085c71b8c81c422589f21b8c92c421f823a3f32069c4bd243a034a0f6c6e303ab047c83d40d3897a01ec23a808b0916034c0a5c11f20e904be08f811d1f81034e04584f9097a1a141f6807b0abe171408e811f091e4e547e4812f097a08e403d821f08ea0754013855f0b9a171425f8685095a123c11283e905c6051c0cc818502960c6406986970cd9034e25e807b08ea1a14045821f023e123c23d8239044a04bc36280d303da0eac156857126d2342c21292fb057e10bc2648257208d0c6604584f9097a1a1409180bd084a13bc2bf831905bd12fe342855924fa02f41e383d709de4e6a0a3c14d097e051a247c685028b0fa40f5408b897a022c03d855e811701ec247821d01161a1425e91e108ea17c41f6854d0a96075401384bd08ea12b4342847706064a3c16d842510ca06140a244878236409a045c21d21261a1425e8475091e0fb40ea8027090e13641cc84d50ae210942178559243a11ec10e84ad025e)) (q (ReplayFast.packedGroup 6 0x7ac01b8fb10d0a14ac1ff45858db21c7a1ffc0371f1a00dc04b81f70fe6116c118816b0dea3ecc36f84ff012a3b2a13dc27b20d500de0f4803686d7046c7f0406f88ee1f6409e83530b5900de342852b012e00dc1ff806f21f643fc34786db0eca034c0b590c480df025c01b83ff02d601bc36c84b70eca0dac069903c896f1a4c34790c686d70c2c36c836b218101be22d90fd21864f840698166806f01bc0b580370d26029e347916c806f025c03791cf213a05ac01b80a70eca1b6c8e840a781a6459201bc685012e103c3309165230e0a2425b8ebb006e05bc08d824f2062005c05385170a26172c29a8269084e1bda25bc3e7081e009c2c284b680df025c308858d00de1a3c84f406f8db219fc3b280d320ce19fc36c907509da13fc779806f1cfd163636c858d0d261a3c2e0c16b22cd1636185867f07ce103c1b5859102d6183c44584ff004e12de302816e89131b6c81c444d82364032051c0a30db21c52211c14722d61b648b641478dbe1b6c8b440a78ae6005c6eb86f1034e009c21180a7028d10ee2a088b2808b09dc02243ff8cfe43da1a6c57726a6144c2e1853107fe163213dc11b1ffd096608d900e833b0b34107413386b201e4507843b04b24cea051d0a50db6428204bc0a3261a028c016868d10aa0c34189827b0ada0f9c352866d012e0df4390819d07a20d346f6877f068617042268132833b00b43468855061a0c4c13d856d016a0c1c9d586d505320b7425b8427041e122465e819c8e431a341f3866d005a2154186831304f615b4423824d016a109c9d5437d943e0df2352c0a30d1a1a92099cd7d02651c7e36f8fb68e3302d414c83888e2b1b7c851470d8dbe40da051c0a307ce1a14384d1ff0c01127e3428513093e14d421343fba7661b2c65d830f030a06b41fd47038ea6009c3ab857707ce16841b886b303491c0634285170a2611042f78531084d110628b8513084a17bc2e591e1017a11049c546bb8d76416a37dc5410b4215b433787d906064f0237cc2bf0461127e289849f08491bde35984248147028c82c811b1fda139c33386a48d9b1b3489b86df22711b3636d86d922751a961f391ff014516a688b86df222904ce0998e4b0ada109a12ec47d0d490596339808281f71a4c347910a812f03ec12e80970b520592246c4a3091919063498e9487df1b841f7434f80d60d3a242c6410909115633e845486cf1a041b343438c420d0a1e3c68b078d1226320848880d319c403446478cfa47522d4c53110510d5694e8354844b0894416443f8d0216a2178c68b05e110b6385843e83e7143c0f9412d825a1e8a1c0c38108590e7e163839e82470764091448d8d22123215ac6850c8d072e0e582b4878f0f1c3d842b18d9a4172051c2b1014611d60b5910681471a34016885506260c3423a83eb0442419c93c80a307be046c7fe46eda09e1b4608d8fe28d9b046c7f946bb82363fc2358c11b20010ac62b282b089c33fb408d905885630294858869322221ac428985170a3216c424092051e1611ec82c806d09c20fac34281eb0e9e00043598425056217ca359c06d08c24f549e1938a8d63029485891350ada15cc2bb905922661b7c34285fb000e108c24280bd0da61bb22fdc69307d6161478580df0be7046c7f644898be6015428a444791f6095c15f44298db243f2164d04b02363f7a052c0a504f61a34016885506260c3495a856d08ea0fac21385c30a2a17ec0c9834b014649e2052c02d08ea1a3442a80a504f615b421482c9088e116427984888d5b046c818463da0ea18c608d900889131a34360444784f615b4016868d1842066e0cd85c310850b26346802d10aa0c4c186827b256a15cc2b68447017a170c66685150bf6064c37e834b037e000c1c482c9091118be7e580df1de9144605e85c30a2217ec37e45398b8614e2242c5c319821bf2146c4850ec9093e0368641035e170c37e409f8dba43ea03ac68507ce0a3426580ff00ea0a9401586c501da093c2798051013e2dca25cc6d921dd129e3fb836f816a0a6c36a863083eb12e4610412383ea1ab4300812285d33b843c48e7483cb0dbc0414123894e048c79c862f002e211c0f2806b0d020d7445282e9034e3ac41378107016a09dc057462f8246121a253c12303ca073c31791af0d26121c31e917f07ca007c1e784a70bad18f6039863c8c5f0794317812322b907d630081e50c5e1ab409181cf233646bc8ae802b00e6046c81384f503ea3ce431e917e8d5b180435643cf84ae1a041e786b48d5b048c84945cd9e621e2475444499e261e247484123823e048a1b1c0a90f5d05be0658f268247173422481230d02079403985cf05d239fa091c44906c61a040f28ef311b64bdc1ae88a505d20b841848e7f0e1a008c3c4800f020e08543d7939100be196c63b932902de048a1b1c6ad20ea0d8c83344498892173631781e48893112435885cd21011ac622486b10d661aec84046c980e6173a35dc6930d921aec84e46c983ca00ac26d80ca8d7719fc37086b5a3d2205c8f5922b08851ace08e83e503ca41840158fbf003e4b92358c4490aca073c83e4449823a1122065c0cb0461112683a86ad03ca3f248338363210213d4779436388fa11241b1885f19111ab60e7908a8d4f465c75681491e691a9646e866481a30d8406880a887f31a4c1fc46a184de) (q (ReplayFast.packedGroup 6 0x46c8444729823a047c7e64725823e4242390c107001e017a38ac721023e1c520dfc30d037d1c867e1811d20fd1c7e83f87158236404a386d1c50dbe471a381ceb70dbe3ad2380d0650f7e3bc235cc42d0d721b6c8e642e38dc20b8a309cf3d0dbe3cfa050c6130d0e02822a1c6750a85028603b84c50556028435e46fb823e04747e14325864a400a2a1c543080903b621a8ea8814300a407680a1041d1be633981bd0d55168e1c185a2877b00941de46f786b21bfc2a9941f06c2172c50246bb8db63a1a356c4351d091426284850b0ff111be21a846e8abf034c267886d0abd1056436888510c2105230fc4350d6d180e3018d0688e70fdc20d847b094611ca23cc5d30a2a145c2cd85830c3e11e2353c5b707dd1a3603d86d68c630f3451088ca8c4747cc68346118d02171a2fac1f30b06188c0c8448b823a122a2e1c02925c916b636e90e6881701c4398840a899319d41ee44218dba1b8c87e44138842104a245c11f1f75108608e84208913122c03184c909110bde33782f68a6743cc08f904c85ef0bdc39d85330e0d16a662390d88ae7132c87244f3a1c6047c82144cb930212d614990ec891304146ba44818cde0c42237c65d0cc911b608d8fd48843046c82243fb8db6437219dc2eb20750ade01b9072856b046c849427b88fa2cca061c47d0d1a1a4c061421d823e4152101cecb0fd63b820fac257048107a633993e48337455c34891be831b048c87640c387f2237410a882b08da030a03ac06b0be217d49dc4051994e471201bc03700561d4c3428051006e00ac19d81f50335014601b8075056a01441d6818c80a30ad4028818d8d5a4272067c11b014b122481a4051843a0ad48dc82b521ee0ad40f483fb014a00dc27a80510c02459434980cf04ae11f4240846f0a320b84289851505b649c416e40cf83ee397c0c68f4b075e13b2052c2b5014a12d435d40a587f60ad401b84f5274a1082028c293056a07a401b84b50062103c27980cf0682180402891c122b21a9c87491bd20461a4415b405183d213cc25a82b507f6033c1a0827b0d2600dc0158dc700e6132c07f8685085e014410180ed0b860a0c28a82430a320292279c159006d108685a91091e1a1834045912687f7461c15ac421006e01d415a436b86d6413215ac5a903ee0ad401b84cb01fe1a1441b846108b213cc2b9860107f613cc2d6460f8dbe46322fdce79023639c22d6c353240510a636f842884b3096483d45a98b5212d485845a9811616b401b802b0c0216a425a81e90d9a41642fd91248b5318042d682b5006e00ac1f38611096a16a418c8caf0f7e3c14215911c8b5b00dc9d29106856b16b4307863121820ad436f86d90dee07a482446f7806e18040ac836a856b087415a86b38d26439215ac2b5208d18c610e80370292048c31886f70d661b7c36c86f904ae46ec240847d0a3211bc28a82e10b620b741a093c88df33bdc7a486fb02363b8a37bc1230d7f1a4434991ba8d67087433f82b50df213fc84542b5856a00da318c1230c621b7c36c906d22d61bec35846318246087401b803107ce0ffc31846a5a7a6418a351c29f1e2d18c633f844909fe4552307c5ad0c02183c8a142b580560ad2307c611006e462436f860e8c23022c193460f805641d415ac4cb056916b610e85ad224a16b430786110c62183485846318b5a441a308d10121521a4c65786b50db207a4889460f806e052437c45ad84c600da203c05701d10ad633f830b0e1e1d943f7924f080e0ad22d2c6930d2247021ffc3ff22a9163625b90bc8b0b1a8c8ab456d845a491a101c0370056080a25ad3a5006d080e101874e83eb00ac0fa42038ae615b401b84b50405113636f844c893f1b7c8484037884200da1bec20906f90f0e08d9054806f15940458036814b32741fa4037806e439405280371f3d029601b80a507861a141f3917902d644948aa828923721d4c9a980270b863aa410d81eb093e15de845811b203d127e2bb85130d0a504c29a849f0e8a216439191dd2655155608d8fe88787029401b860102d646ec892908b22aa1b7c18583c288e3046c81140a58c020292228c6db1d55113636c91be884f410c091905487f70b7c4208da708e10d9616f92b503250d362c28fb90db63ed20fdc11b012d00de2108036834b113483c414fa3161b6c8c740978db21c3201bc601012e3dc401b8577012e1d4c0a781a50b4232847a8811b182106960fd8f8c829f025c7b480370d120f9c0f58037012e16346634097806e1a241f381eb006e025c0fd90cf006e07ec2bb85130d124d4c0b584b7029d025e01b868907ce07ac01b816b03f6025c9e99075006e07ec34493530aee144c0a7c5ef0a3216c43a98027000e1d5c1b2818708f61be438183fb0aa9025e01b81fb012e053c0d241fb8aee0d341ee8700834b1d4c01381f7063218c42bb851326a605ac2f78753004e1d5c34494130a6a1d142138723034a0c2494786b303f51106349868f228d07ee8a1828903f63c743e0880e829f15dc289868926a605ac2f7809707da16342aa874b0882169425184510d7e053c34983fe829f4d4c2d88577029e046c1448ffc8b1b0fb42bb851326a605ac2f785b10ea6009c3ab840f0a6a127c213885b034a491494786b302de4fbc37483ff8d1e459a0a7c46910fa4924064815d029e2a4a01bc3e70d0a) (ReplayFast.packedGroup 6 0x1f405fc0370526464a043c3970bd101f60438fa7010e424c05f80c3081e021c03e835b027e1a1c8d784a9037e083418b81131a7a05fc10982df05c20bc40048341041e046c0f5927700ba1e1c1108661238e409c758857f086a16c43888191034e0afa110c341000212a429d88010a5a1c0412a82bf1be211ec649837b0bd9083e0dc915c841b021c05f91c4837f4f2c34781b9239904fe05f80c3010e01f41ad868723f60a748d98693253a12a497b835d061a046c8158847016a1c6414c86d51d6a1b0c21a93250e220d8479e4131822202a205fc1bf018619f4043807d06b615ac05f813f116a046c43586b5279631ec58381d1085a11ec23e902d02623cfc0f0c277079902fe061856b0d0e19f404380bf027e22d4431922b11b60d7417081e1042a08343fc85b106861da414c8795041e001c2df420d8d264572061c0c3037f021c84940c3810e466c09f81bf010e00b41f3811b0186037c81340c3805a0d6c06180871e7106fe043822122b904fe043807d235d021e9c6835b027e0834254811f04921a4c0df821323f639fc21a8087213d06fe0df8618849309240dc83aa8493047c0df8248827f047c09f817f005a420209fc1bf023e42141ad81bf027e0b3408f83e7005a030c08e862e859b06fc08f8249037205fc016906084931ad4835413f837e01f408f813f20f906fe03e835b0d6a06fc33e8561041a0b5c22a811f0d261a941ae863708ee41a2106c07d0c1506fe08f9081023e1ad41ad807d07ce00b411890672116030c15f80df0e6d04fe016817f211d01f609f9093027e01f40df868707d207ac0e791c5062e0c441e382df266a0d048e386910236409ca0980b5053204dc10a82cd05a602a422341bf837e04fc84941bf827e01f41068249039e19f4385868707d207ac1de86b9004a0bb40df8f3885db046c268902c84930d6c09f807d041a073c8e386910f3e0bb2106c08b027e466a03ec35b027e0924106829d22ba06e438b807c853b47ec05f915e841b0d6c09f82490e1619f40e7915d00fb1a1c03e829d05424b4496a838904aa0e34106821503be202c2dc8eb0871b0a8403e92d5053a1a1c18680b507964c72124c08b0d6a452a0d8c6db212904fe35181cf06b61c7c09f807b023e11bc28e86dd023a0fa425e8e7f086a092442e88ad071a42742ab831705b606c41708432871b147428d838d0e5511be08f873d0dc61a4408e807b07d212f473f846f1f92426c3d48704897b084c36b8fca827f047c33e85610dc21cfc28e813f023a1d1434886570f7621ac44c847b0c8e12f494a47459f9a1344740473f8dc219f408f86870e7a1a4424c811d086a01ec1f48e7f004a0ef436b81bf1da51cf634383e903d6428a38fc11f0d6a419a351c11f0116420214fc29f0d461a4c79b47178cfa4712380ceb70db63aca29dc31718f6155c0af815302ba06c429d8a428b4b1a443499090814f169405391588c831c0434786408e033abc3488e8e8d8b3e2c08f8f608d6b0a843de4279823a3b8a05fc279000e02fa1adc4010297052c8bf40bfa53a0a841ad93e9017e2eb2346cc4122e1188e9e690e48c07180c311867d21d211f478046039d0611f472b440d9cde3f7c2068fdc8b9f42e4349845521a5163625b858d0d2243aa2c3c67d230d161633e8f428a0340947fc81bf1db913461f4868c898f19f43b2448788b61a4c2c240c780f6031a182c5a1060a037220fc4350131103633e860288031a1c295439d9d7a10d48c443778b621bf202dc05b25b10d5603884c68547064415186fc865714642808cd90819098e00d8671083d011e23e804684a719f48b24117a32619f48dc405784c648bc08b919b00ae47ec8e280570d0e47ec97f830912f20ddc18982ab0d6a1e1c876802904a6085433e90930ad60d5438c884715b20b840f08807107a0cac38b435580ae1a1c155909321da00a46a486d50d8a128c0ee871f10c50cae08d84d0822f261c200805700524a740bf82ab0d0e4bfc4bc84870d6a0e74370878712f2085497f83090cfa158438b88d724560cac3c392ff06120aac4bc8355022e0b4c07784a30b0d121e014817f00ae1a1c4bc821525fe0284155929d0802173c35a87870e7a121c8dc86930e02047c3824701902e48ac380473da5fe0c24370867d0ac21c5c46b871fa45625e410a870183c20b8446d46b58d8609fc31d45cf86ee25e22c3c67d0ac21c5c46f886b16d5121e36e811f2141100662383470d0e015c05091fb12f214ac1bb811f2086412c81f90490d261b84208437786ee19bc3bc86d50801027e370809e882319f432b841110be141c22e8c88873b047c835428d9d1e161c8ac422b8d221ad20dfc691051904c623b81bf0fb1015e098819d00ae4bfc4bc831304550676039802901be005c0d3866b04de21541ef830d016a0a5c0ce87a480af00a40bf82ab0d0e25e402b88d91a920b54361405780e600a41ce80e900ae083a098d22f04c604c438f81310df50fbe08f9086843f047c7e54131805205fc09880730b9e028410f8225890e424a10fc62b023e087c2db811d1f960fbc7e04131805205fc4bc82150826028439d93cb0e02089408d81312056401c2c38e72844b089484c90971f8e39f4839867d03a210d440b87cd26951c069e58979042a48cc2438225212e19f4380473b823e1cde08e8fc88e6b))))) (q (q (q (ReplayFast.packedGroup 6 0x133c4368505116901960328693068d0196254868105d63dd4032415188aa43da032d27700121a0c6948681081e19943a88c7b10d60d9c2ab84e3042a38b421781511a4601920f9c161039e000408f842683bb0584057800103ba07a60c690ae83bb058400081dd21661b7465b8573095219248538693067507760bb85730982027c0ee86932181077625486810a0d05de3248161815e00040b58161099605da0dcd0b301a6430a0bbc1b90b1a05da0dcc681170905de2108765249e1ee40bb90ad09be42f20bbc7650f72493c2548295216e137c8634161a15e43bc87990bf0d021b6c348816082cf1a043f141618b8e42fa0a3c5250df902be0a38037015e05ac85d41478c0205840a383eb000232dc9aa85730d9e43e436d90f4828f051c0b0c16b096e15ca0a3c001010e02bc2b986cf02d6431c36f90c4827f1a3c36740af800202bc01b83eb24ee0d5c05783eb24ee1a0c65b813f0e821e440f285570ade128c297841b0d86219c14191eb0ae61a4c3fc83230bb904fe1f580af24ee32dc2b98693012a1b3c85b86db03d102be01b80af21be04fc30090e0827f00dc855867f0d22034c0b38572815f021c2b990b1012b1a4c254855e810f1a0433e90b480031004000407d885243fc36d90fa8003014c7b880870002014c01b90da8003000403e8053012a433481f80af21a619f4300829321aa432c193813e812b014c82380530002021c04a80af8c021ad4149858d218e43142c590bc812b180404a82930472163434380af004a2154189830d0e320f446ec83df02ae046c7ef8097190902be300809509520a4c11c858d015e1ee408d90f70cfa15ac2488b070b6211ec0a383050c6210a430141478afa1032057c86d082a0774744409585264392043c05300fa43b2000c00100a63dc2000c07d00a6021c000802da08a00dc8204001810e0c5c03e80531a7a05fc10982df05e2000401690d902363f543d481770aea0504287818502c5021e18b807d00a647ec0dc8087208a40fc826903d02fe084c16f82930d22001c0008e770682410c21a84a9082a1f3c3dc85dd04820a0c12a8137042a00f407a80f71dca177c059408780a6433c02981b92182014c03e80870d2612a422d83171a7a084c16f90ed02361ab40bb88f70aea188c7ed92a5015d021e25a90e480fb014c4c04061823e41047ba823080a701f404a8d3d062e05dc04a807d0ade34f417884850aea02f4030831705be051c0f9821323f606e414986f5068205fc00082e10d1605841f58f9f26aa1b4c02981410b62143c0c28163060e021c141824310562094908922b08ce48c40f142038db63e5a0f9c1b91f05051e04a868b0a550256030807d006e100430082930d6a1bd40f980951eca3d847b18f6b1eda183433e86df1d86187c0a3409580fa018420086010d6a07cc343829307d63e341018fa30c1a3b3c0f5834d0129080e10786b50dea19f4124860d040615f41a6420387d6187c08d8e69004a15ec10142499f4a092430f822b05323992107c0371f32083c7c841f385261bd401b8f7b1efa3e140f98f7f0cfa187c27f8e630af63b1214cc57b1d8d025604a866c84933e8c36f8fa483e73e1436f8f86828f15ec73040bf8dbe08aa030c07d006e02fc3438061028e34f40b0817f062e084c14982f100020b7c1a084010afa01740bb8799028216c40f9818502c60c1c043828309ba15da0fdc4511d5d051e030807d017e180414981fb0afa028c38285a5028d07ee200807d0c02018405f83eb0d0e19b4149803703f6197c33e8587022e183425482bf049215ec0368435023623dc81893eb08f6069c1e68371197609bc34c8645240507ee1f586870cda15f414c869309521b3c14e814f0c1a105c0fd82be853b08840ad4299852646e41f586870cda15f4149844d051a47a4332881723d621ac915936f08860afc2bd80ed22f10a3634891ba84e746f436d91c0849319f42c281fb8af63aea067c1fb019d051e367908a81871a4484f406180fa018418b8d3d0186155c0bb40c3880201f4030831705be02fc69e91fb03720a4c1ff834105e2030c254857d00ba1e1c3cc81410b621fe4234866111024a848b34141890a145c28a86fd028210c2061c1b922a9018603e80bf0c020a4c35a806120da41ac35290630cfa04fa030c6b5017e01842b5916480c31ad405f825304e61ad403e82930c0202fc0a3828d095222d43fc886b0b62145428c8c7b0492018420b80c3044207442be916a851b09cc35a807d0526180434380bf22b644fc8ac828d0dbe00942bd811b10aa1404189830d07be1c620a3d155116a1fe41d891f10b621d4493481470d6109ce35a807d052618041ff4249a28a07448a342218db21b3a0dfc49f211d04fe36f86ce81873c542bd8e92817f02fc03e8037210102fe03e8687006e0fac061813f037e088469e811b017e1834106857d00ba4c9480a80af8afa34f402e8083062e0b7c1a9817f00020bc410981610d0e504c0d380b503a6058c0c893ab015e1b2c2758272844300dc8d241bf818601f401b81bf037245320dfc0370d6a453a061c07d0c02030c09f81bf041f18341f580370d0e0834036857b0e16046c80a8017034e09bc0b185350bea145c2e585110f3a09a436983710d81083615f866c837f00dc35a914c827f01f401b840122e5044e37785128187) (ReplayFast.packedGroup 6 0x145c2e580bd0ebe16c428c839728021a7412a822d09ca0eb409680ed037e20842b58470825b0c0434087b519fa0c2402183ad0402061c1418ee10d8e046c25d8f68809b19dc05a81bd0daa500437c82c70942013432285990d8d025e096819b02ca025a13ac3af1e91025e1d68429012e08b2096c2930d02010c1d6827522860ffc7fe8f1322ce455423e812c84eb19cc12782750d7e08b634080430cca171c42f9211057a004c160822c857b1994908885f0c3e1adc076832b1cb909d636d86d90719093e1d6863c845f1b94218422d877a0cac7cf41ff823641ea0f3c6db0db23d2a0e3c2f91bb1055613a8d0a828302f40aa83b3099a1e543108067016904d6204926d026904b629486db0f7503c605a81bd0ad903be84386db21050276251806785360af4077404383ee0064036816b008619e41a2849b034614c417c82f3010210740c08353032e172c22584970179010e1d68019007603c40218037013a019c12084330846174c3399365267e085411782f9083a0d4c16f830907fe1642078c35d014f333c2ea8e1b27664ed425f409d8032010c01d8037025a4d9410a81650482108c04e915120c220148a7409d803200ec01b81650086108c1209365042a04b404e835b0c820c9c07880a6813b010c8a1809d0d6d02467fb811b20c1010e09683c7003200ec1f583ad084e05043c4806d0c0a093c2ae85b10baa019c9b2933f04fa0854116822f00860be405a80b306a611ec16f830903fe2054927921110f202948dd86910ec9019e00c803b07d61e24127855d00da00dca018091062a071c22782dd05f2107405a81e7022202cc2168066889f0d2c0c2844d816a044495b4315862a0fea216c461089d08d6216917c8283109c00c803b07d60eb411a88db03b201b46eb8ccf0baa199c93b93b5258e0502220c441023641dc36d907a8883403c36d900a886714549da820e88631b640a7442d8db645ea11ac673003200ec0d182f905e608d40e38d0b016908d600c81a305e607dc1e4823526c910a66719076884f006433c8345034614c417c82f311ca109c20e8621093617240aa844b092d109e0fb80818032020204bc0970236028a20ec0b5038e15b220ac683062a1e6c973440d8db21b6c8d643fb86a60b7a1e5c03706490f1e3408037075a405401b8681023642021dec2c11d950e3604191d080b3008402c41f1800607c2094c1290a990e26348869320490dee800868f1ff1080e1018f9a86e33a8c36d8ea4864f1104193913e86cf41ec348905e86b74f4c09683568187030c8334357a78a418a1a8c037010642121a4c351069104ae34883ee813b10d4748401d85fe0b6c16e839b003a069c1ef8321013a04ac9434249a42209221a3c47b01550d0e42f921106550cee7ca87891d410cae23e8cd30dd10c8e2e68f9e862306540c9807326490c1633d91fe85e311f415f40158bce0052040c679093a09f49b293030d56020411a4015802a13c40c6812313010b361fd90e0802b179c00a4299a2b61b6c8ab42519e5a1b6c79441b1a3421b6c8ce40c7818e0b320d5c1b12131031e37186dd237d01a634284fc802b05ac00a404980f21ef41ac828304a207f412a8ca4802b13c400a401f8d02464a00ac01522ba0eac00ac015003e01a4063401585e201240d5867107ca07dc93b81e9002a4f2c02882991e721efc36485d685330a6409cc2571e710056024867107ca49dc0f482f10356005435f867107ca49dc30d80490ce20f9493b81e9003e1d448f491f1248a04e408f8305085e341484e4305883a11ec84f8249211504e64c383e5003e04e200ac6bf0ce20f9493b8671003e07dc18287f30ea247c400a8f95062211ec20e842f1a0a3ec2188cf9f05523eca00ac1f70fe61a1400a8adb0f7e1644767830b1d850c1630d8b4f023e095c77942f18ac61514658849d009219c400f83e5070e1b4c022920d0f12115a176c67506210bae37186dd23550b5e79d86db1e7d0b368da86db23610a6614c829da3861b6c8e34299969e3e9a140cfa90db63eb2124c5b710f106ae26580490a66007c14090ed0b1a0d1c0d585b70ae506ae1248573048619c41f2927703550a0600f803307ca04e2139c6812335092634090da810f07dc33f808721bd06ae387889723d24914195811f03561432121c6db0dc643ba120c67f0d02453a057c68f015d01161f280448473089c14040a5889a09ca04bc0970149084e129914c841f00dc98041f380d64ee20cdc4870335036601b80d883d3097c35c41dd80461c8203ac00f00e907661f587088373005c676417780ae42ba029c1d900a5015e02b8000806700cc7b841678b6e1a4437187650e1e0a543dc87e9091902be371854e806702bc01990ec82c31764378406586664a1a022c0df196212740d3806d016201141e6406184de074a019c061015e43b40008b8500ca1a042b981610066192408e81670c121a4c4fb8fd082cf43147ef86930f9500ce032857302c2059c0bb811f00661a4c81e41778b620d749ac416780ca15cc324816080671e4434184a908b61a0420784690ff221f42ab91dd1c5a00cc93a416188b61a040b5858d023a059c86387cb1fc105462db84ce80cb02bc000816103d200045c281dd02c2000434081cf03e605dc03285cf02a21a4c9f0852721890196254868100ca198c36e90c30372)) (q (ReplayFast.packedGroup 6 0x47480787cb0eee141a043c681012a052c8bf406f810601ba00dc035003606940438135019e171a09ac015000600cc09186610f6a0b840a8881b030e1b6c09a4151851219842c981230dce095c72c828b04a1021e00a86f2803700d4043801a808700540018033024603b200dc01b0c22010a0a5c68109520542021c01511a9006e00a80030066048c0a58243003603b4125811d236a19c4021424b802a40b415e824b2049090e34080030066048c07687b505c21b9c12b82791e7d03b60768fac8297000c01981230dc61b6c121801b0296096408d89010086422212cc015203a0624125c6750085090e36d86df0dc61a041f280030066052c3da82e11202087e37382570375052e00a86e30e4d021e043814b003619c41a2881b196210bc340866510d64de42ab86710936127433880030066048c0ffc3870da612ba0a5c0870d0207fc2e3814a83ff021c34085c7010e000c01980150d0208ac760811b1d85021e0438681000600cc091814b012a46ea0a5c0030066048c7d940878ce20f9436f868124ee3ec404a91b8806b00d4043814a80eb01d402d85d88393048c0f640fd8d021d442c891f123ba085444d9391050610bc3d64087806a130404381c903fe0f943c480150df6005411782430436047410f8fc901fa493c2634243802a1a52117c123052907fe1f28789002a1c5415a8e7320563f1c10d848f04d5072636480150e2a00540d481ff0c7e005409182e30d02000c0fb811f03921efa0ffc11d035300541124087806a021a0d2c0150e2902fe001848a810f000c00a841280cf090c21090f2806b00d41258067010d02761f58324810f0fac05f878903ee01bc04e8086821f086c73c40bf83ee01bc04381230572382c0d280bf04b1027609182b9201202740ff86df045d027608d9078810f07dc037835a8047008c05e810f0351019e04384890246027400a881b19424a4430b85b10aae018c33a853d03ee10fc9de876b14461e0c2c1826f08c20bdc3ce8841016a150c1a0818b08f6019c251830b02de16ac8c9430b8836118c43391eb11e207d43aa8f36813b048c65092910c2e16c42ab80630cea14f440d801503ee4ef451187830b060bdc13784610b3e21043ce80b50a861c1c1a0818b08f60b84033852d094602740e8cf2d0dbe3caa04ec6610836118c4358f3703a23cd2043c003002a0e2c27c802d000600540438ca12522185c2d8855700c619d429e881b03ee15cc9de8a230b0609bc230859f10821e742a18707031611ec0ab809d08c509f686f86df21c100d6125803507d60c2c3c4827d0246053c15c81231e3a08ac8c4430b84fa0ae4091814f000607dc18c84ed0b223a6c1858e78845f13b42fd414f829e08bc3074035849600d213ad0f50db243da127ced304563f320f3c40d23561b7c8d440cf8cf614aa051c1e704e900d601a80cf0006180405140cf8d9239fc00a811b1ce9028e06780a309da19fc23540cf802a033c276811b049d0d3e72a822b1d0100d60018601002a1b240018087000601f4823800303ee046c01a8003023616441858fde864b1504181866f027a0e4440f41d788b6000c2b940e3a8260fac21580770ba60c541ef81a70a2e232c29280b5032215bc08480e101c6075c1a7424b8006180412542c184ae48ec59a88fa84970fac9aa82c109820e341928017001e092a192c3eb24ee0afc19280110c790e36260827c805b11b4016433186620daa160c2c107d61a0c9aa852b0f1209f41259413082a0d92125c4410bf6092c2764365a8260f7c0d3869a86b7000c05c43318db63342160c6830a560fac93b82bf05820c9600181f7063209f46ad8447100e0d048ee82df061243448b9427d8006433a075c68121010206285921680b701b40838023099a03aa00cc08100324d9413e849d00b632c2040c27d07c2020218ec06b0e5d0bce179932d05b505d6329817485cb0d6437f88a505c901e61ac807903290c1619882da857b1b743719036857319fc3409174852b1b8c39442658dba3eda127c67f09b1040636e86930cca22643b2851d0b6e0a5494a811f0946155c42b842f084a04047b4424b8d0245ca116c3e7037f009c30241bba4ee3cf20cfc7e503d1066e0fb927700a1062681686db205106061d686368267046c0d540038006047408f83ad1f91000e00183ad204e046c0019092825b49dc0f440ed823a3d7a048c6dd0dc63d22021c6810ab616d2001c3ad0086071c026800306b204cc4528181076602d4132824b03760712026c35d199e175470d83d3260a03b2001c293025a013401b83ad22a202440cd830105ba0d4c1a083ad038e010c29c84370076000c67e803703ee059418d82b9066a0bdca00818904aa17d428b85b1064a464c0cf847d0325066e1f58305033503c633980f083370eb401b8135006e0eb402183cb02ca10343b786652422217c01b832b03273b6c08d8eec826b04d480b4187a036046c84341358236420a026c04d025b00840e38043075a19e41a293050cf200841a281a308720bcc29885370076071c01b83eb02aa47fc05a818106a6064c2e580bd095a125409a40ed80e60d92026c293075a013404bcffd0236419a026c24f012e05941d6804d0d220e24349940a809b14e40e3830119fa19dc18e83eb00860b741a9804d05ee0eb421b803b000600dc19a81890bea) (ReplayFast.packedGroup 6 0x1b8c3708f4a81333ce43718f44812b20ac4058442812301dc29c84790ba6145419e8519067e4efc1fb406f843601dc0e783e90d0216e44058d5b0145017e00184cb008f010c02f804701221a0403788172456199404a8017024a1a042e381831d5203f47cf4095812a047c340806f02463bbc1159090812b01bc34081230b8e13b404a83eb1e7208ac8da406f824601bc371872480df01bc091868101321f2c0c692f5046a3e7204cc01702461a0406380a507d6504c06d878901321ed417082fb0dce095418a81a70899036e09180c7002e07ec10d8435034e4a1c3e2816280df07dc06d84770682040c0378011235e037623b83030a8203740c2814c8207086c1dc87131e5d01be0378ea681b7048c34080c701b6095c1e7821b03f60564177809881b73cdc36d8f328123011c31580470086017c04880db0d02205c09191b5203a08ac79785471d4e171c7ce818301f9036e34085c70c3e0fac0918095864608ac8dd4091808e017c31980910ae2048c8dc86df2375024609180910236025204ccfa10db63e9204ad08d0db64242048d0250db64082023c04300be1a0406d812101221f2c02384ed0206025408f80991d96057473040998d02047c3ec830909da048c77980fd046a3aec3538ebc812b1a0404880470fb20c2409087cb020613b404c80951f4d026604c8f3901fa3ac2023c0910d021f2c09180470dc603240b69383046a3d120b6c6e10dc64742023c0910cde1f6418483030d021f2c09180470312005c0b6818d1f5a399c36f8fab24ee002c09a418d860610ea0c4c091008e1a043e58fa70c1a3b2a023c7d906120c0c0918189008e005c035816d046a04d438140478fb20c2423b83410606048c0d0818d00223ce412b81f5008e20920d0c123043605b4389800526aa184a0c6ce5b0e06095c0fa9355104a0014023418980e602720b6c21b086a503c2dd4125843610d428f85bc8123024409280950d02171c5ea40958d02025430686b71d963d6c0aec06d026b04d417a816d0641049604880990249054610d841e82071a0440b922b0cca48443ea82570f7e0f6c23e808d011e4fbc60f81e3042e129408185e106da19540d041258d021d448ee8121024613b40c190d11136086410b8287024a03f4758850702a23ae2092c12504f6141c7a081518a3a152422e87ba824b205c915866524221f5479c825708fa08ac04793ef03c639142f080d386da072a04cc68103ee0fac306861f0132005c0358789046a069c0b1826f0a3221043dd834108f64e7c8f2409982b23972048c1230d02026437186dd0192024406985091f6d034e091823504bd032623e86508133048c3408099024a0a0414484a901a616d4436862d116a03240ae81aa824b048c3408095069a3ecc36d815b01050266091829d0246183409283eb08561e2409181511d7a086c21a809910c6203c0b490d102be427a0a8c6db0dbe08d48e7412587d6028e05182bf24ed036e021805f0d02036c0a8876501a6060c0929027023e3d6434084ed0246093c07e8e6c824b1a0440b922b0eca034c33287d501b6047408d81251f4e3bc4340818309da03f434b41838d02205c91581f882a3010c02f80db0246054481386e320650546021805f023a0ad406dc3b90c1a1a0404a83eb01b60ba47ac40db81b6046c34080951ed1036e06d83eb02a21e2408d8e7e81b7086c21a854701b6218c1fa8e3102d105463068182824b095c23e808f024a078a099c2bd031103b608e8132815f1c0437186dd1d7d017e021800300be15cc057800303ee01bc4c0824280df19bc03740af800602bc3008150815f054405780030d020fac30f8cd708fa0502057c1510cde000c04182c90dbe0daa02fc003008603b4279804301da076c02f80af000600cc0f6868103ee063413d81e500e6236c97b81a705ea0b2a0c6c003031907b64239413094d02be0ed80ed0d02000c0f68243049643ec05790fe8497104435390fc8487000c876421f80e60e420f6c033043e07b411ac01700d6069c1378364843f09ec87641ed9dfe3bec0578f0280bf010c0ed80ed00bd079677f8f0108223bea02fc00307da100c340805f0a420e1202fc00307da100c0f2803303da001400480fd020e0c2416d9335060e0ce419b805e83cb1a0400181e483db000c01986810f12079642b848b086a1a5a0edc0ed000600cc033809f0fee076c423941306dd076e0768150813f027c25c90f0834b3bec36e8efe81db000c34083eb0ae603b4332861f10be4844195814180663a143c48efc81db000c01981a501da09d4126884703ca504c25984bb0ade0502076c00300fa504c20a86830ae600cc340815907be03b405a84170daa0a6c42941a58006180419841518006104a0a5c5ad21c503b635d8e8a810f0a245a781db246d010e043804301da0a4c34640ed806a021c02180ed0c2200d404380430526000c019812303da45fa076c2930d89010e0438035002a010c14987150c221a0400a83e9000600cc3da82e1081619c412186df0dc6087a021cf950526010c0768681000600cc115840b1d9503b600a80030066048c07680030066048c37186df05020bb47d54087806a006c043916f1f121a040018033024641c408d90050f9608d42e3413587be069c13780b503a604c2043c00300663e348b981230d0212a404a80872306))) (q (q (ReplayFast.packedGroup 6 0x8b42ac8081002a047c08e80a3002a000c0da40a38eca490c08e8123246e077c144823b01163d7c7aa868502cd027e00f802d00ce159404f82570392230204fc565046502760f58ecc810300541174067803e00b4040822d00cd02063428123006e0f9c0fb809d0aca3a5c651821b010248da04ec06700d30f9c015806b1906156401b900702360ada033c067006e01a48bf40918d0a00dc1f381eb1d650226222917e810307ac3bb4071806e3ce2033c0370246019c00a8f1b1d2e095c10d923b0f7e0c243ec877680cf019401b821b05821932032c0370d2d00b600f802d0cf60f9c01b8243023e3dd4336402d803e022c01680030066007c1f3868501fe10bc032806700e213d40f583ed1c92215a038c067000600cc07f842f0d0a0f9c03881eb2416439a038c06700061a141f381eb07da00cc07f842f0d0a00ac11882f10cca097442f84b107e1019e1f6800300661a141f3808100e21e240f5803301fe20dc2ce803700ce027c1b4845881031a1401b83e703d6052a038c68507ce07ac001803301fe10bc01b80810349019601680bf00060054609402d803e000c01b90ec803f01940168047000a01c408f80eb09f2047c00f871501122d3c12a83a8811307dc0448393026102261f487891ec501c600280470526466a00fc1231e4e08ac8d34005808e464c0218047005a019400f807109f20224048843f0cf60012048c08909f2007c38a830308ee0d0445991e50a3209543dd847b0799022600f8123023e0474044847706823bb41dd908681133b6c80d809508fa0922038c043008e00b4032801f00e202240488272800b07ac002800b022a1c540d383030145024633d8cb48113034c8cd40718086011c03280710cf6027479280950faa217c908808880e3010c023802d00ca0244038401f803e17ac05b80d7003e09cc08f80fd01de420a07ec123210d03be2db80ab08f610fc03687152826069c030c061079902de06b801f0eca490c07791952322047428e90110f7601b400b81a708f602dc12a8b4f183e3e4432d8e9c81df007c06b87652486048c077919d23560474154901708f60f3412a8b4f183e3e5c32d8ea281df007c06b866510be466c08e87d10a3a10bc3dd847b0eca490c2e384ed1d4214fc0ae8f5281af007c06b80950faa217c90885eb0113095c044930b0dd211f41fb8465011e32242c785db09a6181c0938e1910a2229c935887302f210f410d88fa80e3048c07780711e4503be793827b0456468206dc25711f9007e00f80d3087e0fac0fb9081023640540368c83046a03b2069c3eb09da171c19d401f812219ec00f809d87d61834106409182463c9c27f807184564662037c3430cc90196023800321b500b60238043005a0194091806f0dc60fba037c07107d2048c037866123421b7c8cf871508ee1f2c1a08f9300e60e4474f821b0e2608d47924071824601c41f791a080e3048c037871508ee0d043ec839b061219843e581210dbe1b8c8cf8f932322386408a83df016a0abc0388f25002e0d92038c66104ae025423e852d27921c4c10087d5011e16cc10c828701a501be17581b080cb000c2d4402d808e010c016812300ca01bc0c6809107d60194037818d0dca01c408d84e880e301c403240918dbe061a038c66f06a101be032801100de01c42e9847900f614541e9814706964c12038c06f00ca00440c9809510be0242037c065002201bc08d8edb0c1a4042037c62520f90196091866100ca01c410180ef05121ed4170811b0b2601bc0ae837080e3048c0f380ef023608d4037d01b0db6405a032c12304a2183414991990db64652016c0470006019427c80110059019600186010599017e03881a70ba60a8a023c6810086011c0e7805f00ca47a48f5806f01b61f2c23b84ed068207d404e8ecb00e20d7c0fb80ed826a00ba04ec3e900ee0e4404e839301d9036e3408665102e036c07e810306be05440924131805e0d7a092c07b0b8e04d41af8e671cd614743dd847b06a9040e07e86810cca036c0e781028213399c2e28e5a82071a042e3938d1d9208ac7d640fd8d0201ec40b922b07d20e4407e81a7002e0f7c137810305ea4a2c16d4103802e4a1c05a82e1269a1e9207ec07b07d20e44340866501b6073c27680ed8132047c1a740999cb608ac75b406f80ca011c02180990086017c032804700de1a041f484ed01fa01fc3c483e901da3ac207ec68109da19943ea81cf0d7a11ec3dd80fd04ae08ac0478127206503f61f48f3901db047417440998d02199406d85c711a901be34080db0cc9019602f8047008603b4149806f00ca0262051c135250d026634087cb020501963ec830300f60fa41c88099002e069c03283208133073c05180950131028e0e7868101fa1a042dc406f87be01ec14981cf07d21a040f4941300de069c13780b50146037414487b505c2497437380af04aa04c2051c01707221e9408480af04aa02c423d82ba80df0a4c0e780a300de037614086e304c901be0e783e9072201bc05740118fb2037409e85a100222192051c1cf07d21a043da82e10dce095c05140ed808e0a4c076410382061b8c0e78fb28207073c1f48fad0dbe4d547d540ed839e0a540e7870d090203b207ec3ed0cba3ac4371839c81db073c09981cf01d9036e42f886b00f6174c28b85150aae146423940c78c26) (ReplayFast.packedGroup 6 0x10d42fe803d02be1f1c431816881ff047c788409b83ae000c07f809b0b1903fe001810081fb03fc00180fd020300cc15287bc81ff03f4001811b207a1a4c2b940fd8242048c07f80fd0d22021a07ec0fd0236012408e906481ff047407f868f01fa048c24140ff81fa047439a40fd82460a4c024809881df14640258d7a80e301c406e40eb85424d7a06ed1190d26440a06dc0430d223e3c8bb82711e41035e8a586912341034e8a68691234d0336021865f0659006e00d866c819744bc3479122819344bc348910481874f4488240498086086c32f8048817f202c40a8c1f047a07f2021c16b0085024679680371e7d02262a885811af607344c240438086026c04c8293011202448ae408981120a4c0618691023e471a043c729010e0a4c81640878e52046c14990988087021c02180bf018f028400040bf810e0b0c02140b78f5e4cdc0ba8594810f010c0438641014602be300805681474a741be80090489027e3398209037a0392043c0990d0e021c0ec8056810f19cc1234043a20e010c34991248087441c3488043039e0a4c89740438086441a040c11f20b901a627c8067803614aa021c69100cd00d69178000805b00dc9e5802722c100ae1bd8015064d006e00d811d006a01a400a8043039e00ac0169032805701a401a80150055010e01a806900361a140b58042808f000c7eb8fd10d26011a021c01500060fb42458123010240048128693008502060168ffc80cf047c0404065823e413a00dc6872252006c0e780648037000c8768685006a0fb4091816b2796006c8ae403580d2000c0338035219a048c8c1802d02d6450201ac06700d2027c01a812303a900d6342806900ce05ac0018033010e42e43498034813f01a4033816b005a1dca043c06700d2000c04390ca80cf01a4033809f0246019603291c6813f019c121806880cf019c341861880cf1a14034806702d602768a6809d024604ac00f409d800642ec00f80030d261a4486b81cf21c1019e034806702d6024404dc0030246073c35990c081330ffc044c6930111024608f80c281130a341ff40678cd619ec034800300ce126421a86e1028209ec2b9408783ae01a2038d1510246435a034c06900e102060e7905c80e31a1c894406b823e4142034c6871179019e08f8123213e00b40b5906680cb05ac8ae802d8d22009a015c16b1ff9009e0158067005a007c035806500d2009c045867b0c16048c1f3938d051208fc08f811d04aa427c7e485b703d60f341a3909a80d7007c0168067005601a4013808b024600dc1f381f700a246bc7d38289047e089412a806d033606cc2bc816080d3009c1f381bf006e1352013c065006e022c013806904360f8c06d811f05123da2034c21b1e7246bc7d382570135009e034811f00ca022c33d8ef3012a00dc26a8027211501a6045806900c9009e013852280d300dc79c8eb1004e0222032c065023e04747e4801520e9019601b81a922fd00ae00f808b00ca007c033802d00d200ac038806b07ce320c39d802b00d60f9c6418037044901c610d802b00e2047c33d840f02de0fe4845407180560242034c02d00ca007c015807100d60f9c6418069023e047426d8fc080e3086c018807101023c7400a83c080e301c4040c0db05060aca032c01f0116019c016801f00ca028c04083e7023a047c10f8fc881030204015867b1cba047c0438e7a81030f9c040811d0d92087c8044081823e047473c80151cd9019600f802b00ce00b41f3808100d6320c0a48064810300ac040809180e2022633d8037235e021e29180948103020401b808901fd020601b8eb080cf00b4033801f0102021c04580910b8e0f9c04c81bf0122047c2768e608133024404c811f04f63d9204cc68502460f9c7688ec702020272048c6dd024600dc1f38091052a056c3e5812c81231b8c0919382810f007c0458091010200b4033801f013200dc1f3809f0512021c2c981bf1d61027e01b8fa6813300dc04c8109004e1a1404f8139169d027e01b8ec904ba3e7204cc7652486000c2de8c1f010e0b9a048c091010200b400f83e7037e048c01b83e70d0a026414487b505c2164c05793550e05026609180988123007c045808100ce00b4091801f006e0244013809f05ae3b243e5864c813f1a1401b8257012a148c1778f9c812300dc09183e70d0a024410d8099019a027a04cc1eb01b9024609181eb015d0206016801f0102024404c84ed014700ac1f3806b19061e2434a409982460f9c015806b19060a52048c01f005602041f3806b190600b40338149013203fc217866510be00dc2768e7324f6024204cc12307ce00dc38693550539020600f802d00ce028c045808101320f9c065811d04f6087c80f409982460262051c01f005a019c040801f0116007c015802d006e0f9c05180950d0a148c844811b043e4072051cef10236087c76f40818116048c0408099023e13b472a827b1cf5026608f85030dc63bdc04a80c910be0fdc848847b264d02060918037010213b404c40818056048c01b80a3015e1c0c04086890289028e091803707ce086c160809f818e0afc38581ba810300dc72d87031d4e11f404a868911b9019e016801f07ce019c04f81bf010207240518123023e41ec0878765248648dc0ef82890476022c34281671f11028e040806b00560f9c641812e8103)) (q (ReplayFast.packedGroup 6 0x24404c801d006e44940028094812301b40d3826f07d6037c04886f6813300740ce800080bf14d40d3806d006e174c02f851701c617d204ac06d006e452485e83b9026a3a3a006c06d01520104006409187be154c1ac82f50bca0342015c5cb03864bca013c02b004d0016015800480df00ac037408b8056025200fc02b003d02260158220810f00ac367408180560a3a03dc02b076101de01584fe80eb00ac276407180561efa035c02b015501a6015920480cb00ac3b2405d8056205a02dc02b23d1015601587e0809300ac233403d805611a2011c02b0ea9003e015861e801300243c4400d801e0024006400b87d60f941f3808880130fac0248009004641641f580490016046c09a8fea80470fac02488bc801300240b58031007a00ac0b5802707d60f9c011809d2295008e015816b004e0fac8ae802b0d0205ac0118027023e1f8c83640238056009c1f583e90c6a454a004c02b00aa0024011800b020e03a40e0816b07d6012402d81a700ba44a4013863880bb22f401580270c6d016e1eb800f03a61e9202ac0090046002c08380e90382003c02a82dd114a02d40d6837f0639015600480230016041c07481c12446189c1f583e70cd6003c1ae834b02fa02d40f9831d04d21a7c361817111b21cb41878739072a1c8a011c16b07d6012400583e90cd6003c02a805d07ae2294156835d00b601d4032802303e60644134869f01ce05c436081dd015a0c12011c05507d601240b583d7055a016c452800b035e008a032c05507d601240b583d7055a016c08388a50016003c05992b70bfe008e0be802302e207741cf941080bb01540b583eb0092003c02e82ad016a0d2c0d6864f06390176004800f058e0444162836280ab0e8c1fd40498cd219ac123805680730be4180805d00720b7a021c02b0cc900fe0158750806b00fc01a8f76807f05ac01ec02b004e3e0a01dccfd062e0c4c11c84fa805f08241138025005e039417f80b680730de41d08223026d00d61ba80008063000c0918032805f089c9ef402b80561924017402b806a00c4347845b005600ec04080ca806b00bc01a80310d1e00ac01b80390d6a448201cc039005d00ee35a802f807a00ec018868f0d2600fc0179160807f00fc08d803500621a4c22d803722a20f647fb403f807a00d4018869320c200dc832403d807600c434984f90302015a01dc03500621a4c22d802b209e037401b811f018500d601886930056010c32f8035086a05ac01d845f07e621648f884190aae00f408f803f01f6386c882403f808600d421a80310076117c1f988590f92197c8f88419007a054c01f8215023e12a40b586930d0e25e40008abf1f0100f6018816b0d26419a01dc16b00621a4c8338031006a010c32f8df108fa1d6428c816b0d1e1a4c22d811f023600ec01e829f22c2044c800403d8076333c017403b80621a4c01580fb199e441201ac03500621a4c34386b50a56450a01ac035005601a4035403580621a3c0158035222e44bc018868f0056417422d85e702364f1a01ac035005600ec01c910e80770f943388039003500d60188693005644048278671006a44141ee86d0806b00ac018869300c900c601881cf006200ec063816b005600d414980c8806b047c018803b018e05ac0158034807701c401d803d0ce600c401584e7059e1a1c7f986911fc500ee0188673075a00ec018867307d2006a01ec031039e00f201dc3290ba207c467c92df0c4200ec17993b3276a166c02a81bd07321aba01ec673006200ac08d931d006b4174348904e806300f40188049006a01c613683fc806300d401e803100563fa41c4820906f603ac1488348806b00f4018802b00e23fa41c4803506f501c60158071006a0f0a038c03d0093046c1ab403d809202bc01e4049814600f601590550aaa00c6015803102d600f41d6804907b2030a024c03d07b2015a01ec16b013100c60188a0f005600d410e403189f200ac08f905506ae00be0518056805b01ac887402b805e03f401683ed0136048c00a8389009200aa016c02f0136048c021803d005a01dc018807080ef00bc04d812300920c9a038c3b900ed00b601e802f0136048c038803122a2047c0164071807a00bc00181f70d1e00c4038802f0136048c01b8077823e4f2a01ec02f013600f434786910092418a01ec09b024600bc848804927a500be01780318092026a017c08b0136048c069802f007a010c32f803100f616e201ec0430136086c32f80be8063026c091802f0d22021c00a8367023e0a4c8c1402f805e022c07e803d1e9e3fdc03b84c5006235d47fa403d8116453400a9067005e010c04d803d1ef6047c1dc8f80807b00548a180318086026c10d865f00ee135a017c08b0136048c07e81f7008600c405d802f01224f6c0668deb1f7e0d7c021809b024603f47df801506ce10d46c6821b0cbe3ba407b8615042200f41c782850f921f1c403885910c6307c2de826107e6341c0b4825b063e16242f1847f09562132066c1f7008600c404580bb005e026c09180fd0d2209c47e6835f1ded02460fb80430062022c05d802f0136048c06b86910512047c04380cd06be005412b80db1e7e0ee404840d7852603f406b811f1ff5035e0fb80430062022c05d802f06be0054045809b02460a4c07f811f01ad03fe07f84c3008603dc04d821b0cbe) (q (ReplayFast.packedGroup 6 0xfac2e18073003e00ac1e88dd905fa0d2c1bf838307a616c401882ab1b8613dc08c804f12f100c601b800703ce0b840b583eb094600f443d92112456010c10990db0cf60ed4106402b8046000400c80730062007c05a804700560b7401c80e9021a01244bc800080730ecc0c5820e8057008c0008979000e008c00080190072007c16c802b261e00c4103863b0d8500e6039801f05be08a410582d30092370c0c580d88047008c018c3532535008e003803b038e19cc2738209003e06f411181ef06e6008c0188432803f05fc18b8d3d0072006200ec03705263c8c00e90d70ce6139c3b7401d806e001c8cc805307aa465c00d86df006e05ac1159148803700dc08b401782d600dc27c9103009a006c00f8fe70bce011400e8f070c1a0a4c00b401f806e007a026c0370ce6139c662402d805a3f3a025c6db2261002e21f800a8093101c0794047852e0a9c05a404582d600dc89e8027221900460228011004e15f482c80270be50116008816b012d01068b386df22c900ce8548027217100be0048034803b00dc00e4013802600ba016c40f008d00a63398154804710e49b58514803b0014662401b82ee00dc855401980520002005ccb32265001e003852b0d0e0062003c64906ba002c71e8007004e048c860400780160f641ae8e3d00ae27dc00288db05c219240e791252262001c854910f22023c1436e83b510162024915921123d601743998283195e020488a400780160f641ae8e3d00ae00140e79125000e11f4785400780160f641ae8e3d00ae00144fb91310c92073c89288db05c2007402b90a922023c141da82570036202c40485b10faa48448f5808f011a1194399819901ea128c0608283032a3dcc0038dc2803b015c32481cf224a236c170835d003616c43b4876700461dac0cc801d02ee3c2400e910504ae31e4045401d8a3a1f7c2b4401b80ae012443d922b003600741da8f0900d63c1200ec05702ee01ac854401ba20a01ac880400b803a002c339805711b64bdc197866f060e168c9a183c50bf1002e00e88db25ee0cbc32481cf06ba002c02b802d0b461d8c1d3801b00620dfc07c82d1060e4f64094804a80631abc35484ef2591006e97b835d11b60cbc00585a30ec60e9c00e80570636236c97b832f03a6002c3c8809304fe0c1a005cd4f11c2000c00e88db25ee0cbc17081cf00160c548fd80b5224a00b489880ef0b621b540de80030df24bec23d876b009201a4018910e8017028c4708003003a002c00d403190f622ac08e85691fc900b600e88db25ee0cbc1ae8b390ed21d9c31085510efa1dfc18380f1004610dc0369365032e18ec31486f904d200b4042871d077e05cc22985ae805b236c45f92f680470d74188401d86ba050c05340198ce2019c1ee86011a9e006402640158cfa0222006c16b0afa1224011801d019e01ec01a80150a7a1454264881b05fa4ce4031826f02ae14e42d885130c2e155c00687470cea0f9436a927705361e7436384a3020a11ec2314023a24a009c8aa401d891200dc00b83e526aa007200fc11b20a5007629e85150992206c00a82fd2672018c13788410a7a144c33a93bd0ed6005417085150b62185c02c881b001a00dc1a0858308c2101423d801d004623d49088048803b1d1c36f827d03a214b48a74017a24a009c8a440158a7a144c33a870705b6167c19a871b0e8500362be800d09920e2c158400d871600dc00f85c0800b007404c802d002e00dc1ec8091006244940c68027002a0a6485e913f2292001434083b9037222cc0328e8f05c2490c9a6800c8063005c2e9805f0a29005e0d3801706b201e405483610c3a08141af80e12741005e0168099003a069c036803101560b8417a82fb0606005c892802704de04d485e913f22a6455c05a8e8f0a3a078410d8e38802f02ac18182f505c201b404c801d034e005c0e7921d2576124c1af84a30b6202c41e6835501ea035412a81d30b2e0104019831506a6067c0dc83610a3206dc0228f77039a03143ee87db112e016c2868050808b009c1208054806300543989124805b02ac0d3806d05ea0bec13780b5079200c422d81a700da005c0168643008a071413b87a4808b190c32592ef076d00b6016813b034e01b400b8135195100c6016813b05f60bd4170801d034e01b400b851504de16c405a816303c2002404d402d85f60bd40d3806d037200b429a826f016a078413483b30b960642016c1b900da00c409a802c80630bd40d3806d0bee0182016c2fb05ea069c03680170d4206e41818017005a01142a5402d813200c40dc81a700da005c3298545197611ec01681b90c8614640d3806d06ee01a2018c45b003a069c0368017004e0254054809d07be09bc05582e105ea02d40f0847b006206e428c813503a61e94019888b25f900c622d809507be01b40d3826f01560bd405a8017027602b43d2800d006232a432586430bb21bf2056c3df00da069c13782f504ee02d2055c2db06420ccc45985a700da04d493e40a9834e19241ac807906c218742ec85ef0be222cc1e682fb04ce0b9204ec095002a009c3ba409580da02540dc88b30a2604d461f409b801a00cc23d82550dd6012204ac09500da005c6eb8037013203b204ac5350cb2069c0368017012a145c2e580bd0216159a04ac01700da14d40d3826f006e0d942fa400580be) (ReplayFast.packedGroup 5 0xc00280070002015a003c3ad00021cec1124003804e05ac0014005917a0004894400387564574000c011000e000c0138001003e00142704007800e000c0138001003e44d489886db002e05ac1499125001a00240418671001632dc03780328017000404186710012007c0018027052644948988007226a005c3068e21001500360b2800080171b6c11540098006009c000801f1e1500060038003004e000436683eb001210040078687048a19b40a780a1057e0294306807c8003000c00b8007001a002c00a80190036004c000918f1e3e434c2c3822a8003006c00c800b002600041f5821f002e19f400a800b0032006c0098001001a000c1f5868712f219b410a82bf00e202e200dc00b001a000c00a8027002e001c0b59135222a3c1433e822b006619cc2738fe50006009c8ed4019802a002c149800d0006009c1f59111001e091497f8979061a08dc1e8802a802b10040058671019e005401081a3068a0e04001802705f20bcc1499125000e00a405a8017010e05ec01a40158bce0a4c00180270016063c0018027002e001c89a85e702d608ac016811b2075002e00b80150ce2126c131849d196210bc005803f23e210642ab8671000e07fa00ac00d0006009c0049110801f0914000400d801a003c005c0370012002a007c0170cfa19ec001803707d647fc005858521ee031c306801a801b0a4c0018027002e001c00691252376003c754801500fe08ac00990e4802b000c013912500123cc2006c003004e005c0038077001a44d4785800f027e00bc746400d80ee0fac34380090419000e00b816b07d60054001801f048a15f40048253018e003400e4003800611d2009c6730025005600a816b2285005620080148027027c0098227004a0a9ca0240158bce000c0b586ec801b000c003816b0846007c02591348007001c0b583eb002a000c9aa8040800705ac00a800d2286005c340800300ee0062001c16b0006430400a8017001a450c1dc868107d6008a00ac16b000e459c00190c1002e1a041f591630db601d400a8023889200d40438018802b05ac0119165000e459c8b186db0029008e0b5800722ce458c36d816b20ce005c3408083023619c47fe9143000a0a4c00ecf1300ee455200cc29322a900560b580032182005c340829322aa004403b91632286005403a80350d923a4200bc017004e00dc0b5914c802f005c00e8009803e001c1f58687048a15f4200866d000200641d28009085625e4155830d086608dc2e582d5261e1b0a00ec017003a116c011800100620e5c4bc4031803a116c01180010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33545 : (runProg 6 (evenMask 217) (s33545,get4 s33545 0) p33545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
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
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h52 h75 h77 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33545 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z7237,(R u65 Z19 65)⟩,⟨(R (R Z962 u3 3) u17 17),Z4837,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1753,Z5480,Z1753,Z1753⟩,⟨(R u112 Z2390 112),Z6542,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z261,Z3666,(R (R (R Z7364 u52 52) u75 75) u116 116),Z261⟩,⟨Z1142,Z4961,Z1142,Z1142⟩,⟨(R Z1945 u54 54),Z5693,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 Z2591 49),(R Z6778 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z377,Z3878,Z7568,Z377⟩,⟨(R u89 Z1342 89),Z5093,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u9 Z2090 9),Z6030,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2993 u121 121),Z6957,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u77 Z652 77),Z4588,Z7751,(R u77 Z652 77)⟩,⟨(R u96 Z1557 96),Z5309,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2239 u75 75),(R Z6237 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u118 Z3201 118),Z7111,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3514,Z7269,(R u65 Z71 65)⟩,⟨(R Z1015 u52 52),Z4902,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1799,Z5529,Z1799,Z1799⟩,⟨(R u112 Z2433 112),(R (R Z6580 u52 52) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z286,Z3735,(R Z7395 u75 75),Z286⟩,⟨(R u119 Z1187 119),Z4983,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1972,Z5778,Z1972,Z1972⟩,⟨(R u118 Z2778 118),(R (R Z6850 u52 52) u116 116),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z459,Z4016,Z7604,Z459⟩,⟨(R u32 Z1419 32),Z5137,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2146,(R (R Z6078 u52 52) u116 116),Z2146,Z2146⟩,⟨(R Z3047 u121 121),Z7000,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z694 u13 13),Z4743,Z7781,(R Z694 u13 13)⟩,⟨(R u96 Z1602 96),Z5343,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z6270 u52 52) u75 75) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7149,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z172,Z3594,(R Z7311 u75 75),Z172⟩,⟨(R (R Z1067 u5 5) u17 17),Z4924,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1845,Z5585,Z1845,Z1845⟩,⟨(R u112 Z2472 112),Z6649,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z310,Z3823,(R (R Z7506 u52 52) u116 116),Z310⟩,⟨(R u32 Z1219 32),Z5020,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2017 119),Z5852,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6884,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z504,Z4152,Z7645,Z504⟩,⟨Z1466,Z5212,Z1466,Z1466⟩,⟨Z2172,Z6139,Z2172,Z2172⟩,⟨Z3101,(R (R Z7024 u52 52) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u77 Z764 77),Z4762,Z7817,(R u77 Z764 77)⟩,⟨(R u32 Z1640 32),Z5390,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2327,(R (R Z6378 u52 52) u116 116),Z2327,Z2327⟩,⟨Z3337,(R Z7178 u75 75),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z189,Z3641,(R Z7334 u75 75),Z189⟩,⟨(R Z1119 u54 54),Z4940,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1879,Z5620,Z1879,Z1879⟩,⟨(R u49 Z2496 49),(R Z6732 u75 75),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z343,Z3858,Z7538,Z343⟩,⟨Z1307,Z5059,Z1307,Z1307⟩,⟨(R u48 Z2048 48),Z5962,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2907 49),(R (R Z6911 u52 52) u116 116),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z537 u3 3),Z4276,Z7672,(R Z537 u3 3)⟩,⟨Z1519,Z5258,Z1519,Z1519⟩,⟨Z2203,Z6185,Z2203,Z2203⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7058 u75 75),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4790,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5430,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),Z6454,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,Z7214,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R (R Z7251 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z972,Z4860,Z972,Z972⟩,⟨Z1761,Z5489,Z1761,Z1761⟩,⟨(R u48 Z2404 48),Z6557,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3675,(R Z7370 u75 75),(R (R Z268 u2 2) u5 5)⟩,⟨Z1160,Z4968,Z1160,Z1160⟩,⟨Z1954,Z5707,Z1954,Z1954⟩,⟨(R u113 Z2615 113),Z6804,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z382,Z3883,Z7576,Z382⟩,⟨Z1360,Z5102,Z1360,Z1360⟩,⟨(R u9 Z2099 9),Z6046,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2997 u121 121),Z6964,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u77 Z659 77),Z4720,(R (R Z7758 u52 52) u116 116),(R u77 Z659 77)⟩,⟨(R u96 Z1561 96),Z5318,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2243 48),(R Z6245 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3223,Z7129,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,Z7275,(R u65 Z126 65)⟩,⟨Z1021,Z4906,Z1021,Z1021⟩,⟨Z1814,Z5544,Z1814,Z1814⟩,⟨(R u112 Z2437 112),Z6602,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z290,Z3759,Z7491,Z290⟩,⟨(R u119 Z1192 119),Z4993,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1990,Z5815,Z1990,Z1990⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z6857 u52 52) u116 116),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u9 Z469 9),Z4060,(R (R Z7612 u52 52) u116 116),(R u9 Z469 9)⟩,⟨(R u32 Z1430 32),Z5150,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2156,Z6104,Z2156,Z2156⟩,⟨Z3055,Z7006,Z3055,Z3055⟩⟩,⟨⟨(R u77 Z703 77),Z4748,Z7794,(R u77 Z703 77)⟩,⟨(R u96 Z1606 96),Z5354,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2285 112),Z6349,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7155,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z176,Z3614,(R Z7317 u75 75),Z176⟩,⟨Z1082,Z4928,Z1082,Z1082⟩,⟨Z1853,Z5598,Z1853,Z1853⟩,⟨(R u112 Z2476 112),(R (R Z6664 u52 52) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3829,Z7522,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5029,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z5864,Z2021,Z2021⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6894,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z508 u73 73),Z4172,Z7652,(R Z508 u73 73)⟩,⟨(R u89 Z1497 89),Z5217,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2182,(R (R Z6147 u52 52) u116 116),Z2182,Z2182⟩,⟨Z3108,Z7035,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4769,Z7830,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z5398,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2333,Z6402,Z2333,Z2333⟩,⟨Z3352,(R (R (R Z7182 u52 52) u75 75) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z193,Z3647,(R Z7340 u75 75),Z193⟩,⟨(R u118 Z1125 118),Z4944,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5627,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2509 113),(R (R Z6742 u52 52) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z347,Z3862,Z7544,Z347⟩,⟨Z1325,Z5064,Z1325,Z1325⟩,⟨(R u112 Z2064 112),Z5980,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2956,(R Z6920 u75 75),Z2956,Z2956⟩⟩,⟨⟨Z590,Z4332,Z7685,Z590⟩,⟨(R u32 Z1523 32),Z5270,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2208,Z6194,Z2208,Z2208⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7062 u52 52) u75 75) u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z926,Z4801,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5436,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2362 48),Z6466,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,Z7219,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3500,Z7257,(R u65 Z63 65)⟩,⟨(R Z986 u81 81),Z4867,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1770,Z5505,Z1770,Z1770⟩,⟨(R u48 Z2409 48),Z6569,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z275,Z3688,(R Z7376 u75 75),Z275⟩,⟨Z1175,Z4972,Z1175,Z1175⟩,⟨Z1959,Z5749,Z1959,Z1959⟩,⟨(R u49 Z2699 49),(R (R Z6823 u52 52) u116 116),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z391,Z3976,(R (R Z7591 u52 52) u116 116),Z391⟩,⟨Z1395,Z5108,Z1395,Z1395⟩,⟨(R Z2130 u121 121),Z6061,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3009,Z6975,Z3009,Z3009⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4734,Z7769,(R u77 (R Z666 u73 73) 77)⟩,⟨(R u32 Z1578 32),Z5328,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2254 48),(R Z6254 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u119 Z3248 119),Z7137,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z141,Z3530,(R (R Z7281 u52 52) u116 116),Z141⟩,⟨Z1036,Z4911,Z1036,Z1036⟩,⟨Z1819,Z5559,Z1819,Z1819⟩,⟨(R u48 Z2461 48),Z6620,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z295,Z3763,(R (R Z7495 u52 52) u116 116),Z295⟩,⟨(R u32 Z1203 32),Z5004,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2002 u55 55),Z5836,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2818 119),(R (R Z6863 u52 52) u116 116),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z478,Z4080,(R (R Z7620 u52 52) u116 116),Z478⟩,⟨(R u96 Z1444 96),Z5189,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2164,Z6113,Z2164,Z2164⟩,⟨(R Z3077 u52 52),(R (R Z7010 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u77 Z707 77),Z4753,Z7800,(R u77 Z707 77)⟩,⟨(R u32 Z1628 32),Z5374,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2295,Z6362,Z2295,Z2295⟩,⟨Z3318,(R (R Z7161 u52 52) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z180,Z3618,(R Z7322 u75 75),Z180⟩,⟨(R (R Z1093 u81 81) u117 117),Z4932,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1866,Z5608,Z1866,Z1866⟩,⟨(R u112 Z2480 112),Z6708,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z331,Z3842,Z7528,Z331⟩,⟨(R u96 Z1242 96),Z5041,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z5871,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2866 u52 52) u54 54),Z6900,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R u9 Z515 9),Z4200,Z7659,(R u9 Z515 9)⟩,⟨(R u89 Z1503 89),Z5225,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2186,Z6162,Z2186,Z2186⟩,⟨Z3118,Z7043,Z3118,Z3118⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4774,(R (R Z7842 u52 52) u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z5414,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2338,Z6414,Z2338,Z2338⟩,⟨Z3372,Z7203,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3653,(R Z7354 u75 75),(R u65 Z227 65)⟩,⟨(R u118 Z1131 118),Z4952,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1918 u117 117),Z5637,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6754,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z351,Z3869,Z7550,Z351⟩,⟨Z1333,Z5070,Z1333,Z1333⟩,⟨(R u112 Z2071 112),Z6002,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,(R Z6925 u75 75),Z2965,Z2965⟩⟩,⟨⟨Z611,Z4432,Z7734,Z611⟩,⟨(R u32 Z1533 32),Z5275,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2223,Z6206,Z2223,Z2223⟩,⟨(R Z3179 u54 54),(R (R Z7089 u52 52) u116 116),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z932 u81 81),Z4807,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5457,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z6484,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,Z7225,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3508,Z7263,(R u65 Z67 65)⟩,⟨Z991,Z4875,Z991,Z991⟩,⟨(R (R Z1789 u3 3) u33 33),Z5513,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u112 Z2429 112),Z6575,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z282,Z3704,(R Z7382 u75 75),Z282⟩,⟨(R u119 Z1181 119),Z4978,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u118 Z1966 118),Z5767,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2773 118),(R (R Z6842 u52 52) u116 116),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z405,Z3992,Z7597,Z405⟩,⟨Z1404,Z5120,Z1404,Z1404⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨Z3032,Z6993,Z3032,Z3032⟩⟩,⟨⟨Z671,Z4738,Z7775,Z671⟩,⟨(R u32 Z1582 32),Z5333,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2261 48),(R Z6262 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u119 Z3254 119),Z7143,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z161,Z3543,Z7292,Z161⟩,⟨Z1042,Z4917,Z1042,Z1042⟩,⟨Z1840,Z5571,Z1840,Z1840⟩,⟨(R u48 Z2466 48),(R (R Z6632 u52 52) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z299,Z3769,Z7502,Z299⟩,⟨(R u32 Z1212 32),Z5013,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2010,Z5842,Z2010,Z2010⟩,⟨(R u119 Z2822 119),(R (R Z6871 u52 52) u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z499,Z4124,Z7631,Z499⟩,⟨(R u96 Z1451 96),Z5198,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2168,Z6133,Z2168,Z2168⟩,⟨Z3088,(R (R Z7016 u52 52) u116 116),Z3088,Z3088⟩⟩,⟨⟨Z741,Z4758,(R (R Z7806 u52 52) u116 116),Z741⟩,⟨(R u32 Z1636 32),Z5383,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2317 u13 13),Z6370,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3328,Z7172,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z185,Z3633,(R (R (R Z7326 u52 52) u75 75) u116 116),Z185⟩,⟨Z1103,Z4936,Z1103,Z1103⟩,⟨(R Z1870 u116 116),Z5616,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2484 112),Z6722,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z335,Z3852,Z7532,Z335⟩,⟨(R u89 Z1281 89),Z5055,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2041 48),Z5942,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u49 Z2895 49),Z6907,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z522,Z4228,Z7665,Z522⟩,⟨(R u89 (R u77 Z1509 77) 89),Z5238,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨Z2193,Z6178,Z2193,Z2193⟩,⟨Z3134,(R (R Z7047 u52 52) u116 116),Z3134,Z3134⟩⟩,⟨⟨Z883,Z4778,Z883,Z883⟩,⟨(R u96 Z1653 96),Z5421,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2342,(R (R Z6425 u52 52) u116 116),Z2342,Z2342⟩,⟨Z3384,Z7208,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3660,(R Z7360 u75 75),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1138,Z4957,Z1138,Z1138⟩,⟨(R Z1923 u117 117),Z5651,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u113 Z2558 113),(R Z6769 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z360,Z3873,(R (R Z7556 u52 52) u116 116),Z360⟩,⟨(R u89 Z1338 89),Z5078,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2083,(R (R Z6008 u52 52) u116 116),Z2083,Z2083⟩,⟨Z2985,Z6949,Z2985,Z2985⟩⟩,⟨⟨Z617,Z4512,(R (R Z7742 u52 52) u116 116),Z617⟩,⟨(R u96 Z1547 96),Z5288,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2232,Z6222,Z2232,Z2232⟩,⟨(R u118 Z3189 118),Z7104,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z941,Z4816,Z941,Z941⟩,⟨Z1749,Z5472,Z1749,Z1749⟩,⟨(R u112 Z2386 112),Z6534,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,Z7230,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7248,(R u65 Z20 65)⟩,⟨Z967,Z4840,Z967,Z967⟩,⟨Z1754,Z5481,Z1754,Z1754⟩,⟨Z2401,(R (R Z6545 u52 52) u116 116),Z2401,Z2401⟩⟩,⟨⟨Z262,Z3668,(R Z7367 u75 75),Z262⟩,⟨Z1148,Z4965,Z1148,Z1148⟩,⟨(R Z1948 u54 54),Z5697,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6798,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z378,Z3880,Z7569,Z378⟩,⟨(R u89 Z1343 89),Z5094,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u9 Z2093 9),Z6034,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2994 u121 121),Z6958,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u77 Z653 77),Z4596,Z7753,(R u77 Z653 77)⟩,⟨(R u96 Z1558 96),Z5311,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2240 u75 75),(R Z6238 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u118 Z3202 118),(R (R Z7112 u52 52) u116 116),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3515,Z7270,(R u65 Z115 65)⟩,⟨Z1016,Z4903,Z1016,Z1016⟩,⟨Z1809,Z5535,Z1809,Z1809⟩,⟨(R u112 Z2434 112),Z6592,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z287,Z3739,(R Z7396 u75 75),Z287⟩,⟨Z1188,Z4984,Z1188,Z1188⟩,⟨Z1977,Z5785,Z1977,Z1977⟩,⟨(R u118 Z2779 118),Z6853,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u9 Z460 9),Z4024,Z7605,(R u9 Z460 9)⟩,⟨(R u32 Z1424 32),Z5138,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2153,(R (R Z6080 u52 52) u116 116),Z2153,Z2153⟩,⟨(R Z3049 u121 121),Z7001,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z695 u13 13),Z4744,(R (R Z7784 u52 52) u116 116),(R Z695 u13 13)⟩,⟨(R u96 Z1603 96),Z5344,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z6272 u52 52) u75 75) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7150,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z173,Z3595,(R Z7312 u75 75),Z173⟩,⟨(R (R Z1068 u5 5) u17 17),Z4925,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1846,Z5586,Z1846,Z1846⟩,⟨(R u112 Z2473 112),Z6650,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z320,Z3826,Z7509,Z320⟩,⟨(R u32 Z1221 32),Z5021,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z5859,Z2018,Z2018⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z6885 u75 75),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z505,Z4160,(R (R Z7646 u52 52) u116 116),Z505⟩,⟨(R (R Z1487 u13 13) u25 25),Z5213,(R (R Z1487 u13 13) u25 25),(R (R Z1487 u13 13) u25 25)⟩,⟨Z2176,Z6142,Z2176,Z2176⟩,⟨(R Z3103 u116 116),(R (R Z7025 u52 52) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u77 Z765 77),Z4763,(R (R Z7820 u52 52) u116 116),(R u77 Z765 77)⟩,⟨(R u32 Z1642 32),Z5391,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u77 Z2328 77),(R (R Z6380 u52 52) u116 116),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3339,(R Z7179 u75 75),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z190,Z3642,(R Z7335 u75 75),Z190⟩,⟨(R Z1121 u54 54),Z4941,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5624,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u49 Z2499 49),Z6736,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z344,Z3859,Z7539,Z344⟩,⟨Z1321,Z5060,Z1321,Z1321⟩,⟨(R u48 Z2050 48),Z5964,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2910 49),Z6916,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z565,Z4280,(R (R Z7675 u52 52) u116 116),Z565⟩,⟨(R u32 Z1520 32),Z5259,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2204,Z6186,Z2204,Z2204⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7059 u75 75),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4793,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5433,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2359 48),Z6458,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,Z7215,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,Z7254,(R u65 Z30 65)⟩,⟨(R Z983 u81 81),Z4861,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1762,Z5493,Z1762,Z1762⟩,⟨(R u48 Z2405 48),Z6560,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3683,(R (R (R Z7371 u52 52) u75 75) u116 116),(R (R Z269 u2 2) u5 5)⟩,⟨Z1162,Z4969,Z1162,Z1162⟩,⟨(R u118 Z1956 118),Z5733,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2616 113),Z6805,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z383,Z3884,Z7577,Z383⟩,⟨Z1380,Z5105,Z1380,Z1380⟩,⟨(R u9 Z2102 9),Z6048,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2999,(R (R Z6965 u52 52) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u77 Z660 77),Z4728,Z7766,(R u77 Z660 77)⟩,⟨(R u32 Z1575 32),Z5319,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2248 48),(R Z6246 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3234,Z7130,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,Z7276,(R u65 Z127 65)⟩,⟨Z1023,Z4907,Z1023,Z1023⟩,⟨Z1815,Z5550,Z1815,Z1815⟩,⟨(R u48 Z2457 48),(R (R Z6606 u52 52) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z292,Z3760,Z7492,Z292⟩,⟨(R u119 Z1193 119),Z4995,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1995,Z5816,Z1995,Z1995⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6860,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z471,Z4064,Z7615,Z471⟩,⟨(R u32 Z1431 32),Z5156,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2158,(R Z6105 u75 75),Z2158,Z2158⟩,⟨Z3056,Z7007,Z3056,Z3056⟩⟩,⟨⟨(R u77 Z704 77),Z4749,Z7795,(R u77 Z704 77)⟩,⟨(R u96 Z1607 96),Z5356,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2286 112),Z6350,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7156,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z177,Z3615,(R Z7318 u75 75),Z177⟩,⟨(R Z1089 u81 81),Z4929,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1857,Z5599,Z1857,Z1857⟩,⟨(R u112 Z2477 112),(R (R Z6668 u52 52) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z328,Z3830,Z7523,Z328⟩,⟨(R u96 Z1236 96),Z5030,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2022 119),Z5865,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R (R Z2861 u52 52) u54 54) u55 55),(R (R Z6895 u52 52) u116 116),(R (R (R Z2861 u52 52) u54 54) u55 55),(R (R (R Z2861 u52 52) u54 54) u55 55)⟩⟩,⟨⟨(R Z509 u73 73),Z4184,Z7653,(R Z509 u73 73)⟩,⟨(R u89 (R u77 Z1498 77) 89),Z5218,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨Z2183,(R (R Z6148 u52 52) u116 116),Z2183,Z2183⟩,⟨Z3109,Z7036,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4770,Z7831,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z5402,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u77 Z2334 77),Z6404,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3353,(R Z7186 u75 75),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3649,(R Z7341 u75 75),(R u65 Z221 65)⟩,⟨Z1127,Z4945,Z1127,Z1127⟩,⟨Z1899,Z5631,Z1899,Z1899⟩,⟨(R u113 Z2513 113),Z6745,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z348,Z3863,Z7545,Z348⟩,⟨Z1327,Z5065,Z1327,Z1327⟩,⟨(R u112 Z2065 112),Z5982,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,(R Z6922 u75 75),Z2958,Z2958⟩⟩,⟨⟨Z591,Z4336,Z7686,Z591⟩,⟨(R u32 Z1530 32),Z5271,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2209,Z6198,Z2209,Z2209⟩,⟨Z3158,(R Z7066 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z927,Z4803,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5442,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2363 48),(R (R Z6469 u52 52) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3427,Z7220,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3501,Z7258,(R u65 Z64 65)⟩,⟨(R Z988 u81 81),Z4868,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1773,Z5508,Z1773,Z1773⟩,⟨(R u48 Z2410 48),Z6570,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z276,Z3697,(R (R (R Z7377 u52 52) u75 75) u116 116),Z276⟩,⟨Z1177,Z4973,Z1177,Z1177⟩,⟨(R u118 Z1960 118),Z5751,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u49 Z2700 49),Z6827,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z395,Z3980,Z7594,Z395⟩,⟨(R u89 Z1397 89),Z5117,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6062,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3011,(R (R Z6976 u52 52) u116 116),Z3011,Z3011⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4735,(R (R Z7770 u52 52) u116 116),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1579 32),Z5330,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2255 48),(R Z6257 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3250,Z7138,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z158,Z3531,(R (R Z7282 u52 52) u116 116),Z158⟩,⟨(R Z1037 u116 116),Z4912,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1820,Z5562,Z1820,Z1820⟩,⟨(R u48 Z2462 48),Z6626,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z296,Z3764,Z7498,Z296⟩,⟨(R u32 Z1206 32),Z5006,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2006 119),Z5837,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2819 119),Z6866,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z496,Z4084,(R (R Z7621 u52 52) u116 116),Z496⟩,⟨(R u96 Z1445 96),Z5191,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2165,Z6114,Z2165,Z2165⟩,⟨(R Z3078 u52 52),Z7013,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z715,Z4754,Z7801,Z715⟩,⟨(R u32 Z1629 32),Z5375,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2303,Z6363,Z2303,Z2303⟩,⟨Z3320,(R (R Z7162 u52 52) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z181,Z3619,(R Z7323 u75 75),Z181⟩,⟨(R (R Z1094 u81 81) u117 117),Z4933,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z1867 u116 116),Z5609,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u112 Z2481 112),Z6714,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z332,Z3847,Z7529,Z332⟩,⟨(R u96 Z1244 96),Z5042,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z5872,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z6901 u75 75),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R u9 Z516 9),Z4212,Z7660,(R u9 Z516 9)⟩,⟨(R u89 (R u77 Z1504 77) 89),Z5226,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨Z2187,Z6165,Z2187,Z2187⟩,⟨Z3121,Z7044,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4775,Z7852,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z5416,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u77 Z2339 77),Z6418,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3375,Z7205,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3654,(R Z7355 u75 75),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1133,Z4953,Z1133,Z1133⟩,⟨Z1919,Z5638,Z1919,Z1919⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6757,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z352,Z3870,Z7551,Z352⟩,⟨(R u89 Z1335 89),Z5071,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2073 112),Z6004,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2970 u50 50),(R (R (R Z6926 u52 52) u75 75) u116 116),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R Z612 u75 75),Z4436,(R (R Z7735 u52 52) u116 116),(R Z612 u75 75)⟩,⟨(R u32 Z1534 32),Z5276,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2226,(R (R Z6210 u52 52) u116 116),Z2226,Z2226⟩,⟨Z3181,Z7097,Z3181,Z3181⟩⟩,⟨⟨(R Z933 u81 81),Z4808,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5464,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z6489,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z7226,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3509,Z7264,(R u65 Z68 65)⟩,⟨Z992,Z4889,Z992,Z992⟩,⟨(R (R Z1791 u3 3) u33 33),Z5514,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2430 112),Z6576,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z283,Z3708,(R (R (R Z7385 u52 52) u75 75) u116 116),Z283⟩,⟨(R u119 Z1184 119),Z4980,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1968,Z5768,Z1968,Z1968⟩,⟨(R u118 Z2774 118),Z6846,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3996,Z7598,(R u9 (R u1 Z408 1) 9)⟩,⟨(R Z1411 u75 75),Z5126,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2138,Z6074,Z2138,Z2138⟩,⟨Z3035,Z6994,Z3035,Z3035⟩⟩,⟨⟨Z689,Z4740,(R (R Z7776 u52 52) u116 116),Z689⟩,⟨(R u96 Z1599 96),Z5334,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2269 112),(R Z6266 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u119 Z3255 119),Z7144,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3564,(R Z7307 u75 75),(R (R Z162 u2 2) u3 3)⟩,⟨Z1044,Z4921,Z1044,Z1044⟩,⟨(R Z1841 u52 52),Z5574,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u48 Z2467 48),Z6641,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z300,Z3771,Z7503,Z300⟩,⟨(R u32 Z1215 32),Z5014,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2013 119),Z5845,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2823 119),(R (R Z6872 u52 52) u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z501,Z4128,Z7632,Z501⟩,⟨(R u96 Z1452 96),Z5199,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2169,Z6134,Z2169,Z2169⟩,⟨Z3094,Z7019,Z3094,Z3094⟩⟩,⟨⟨Z742,Z4759,(R (R Z7807 u52 52) u116 116),Z742⟩,⟨(R u32 Z1637 32),Z5384,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z2318 u13 13),Z6373,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3331,(R Z7174 u75 75),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z186,Z3635,(R Z7330 u75 75),Z186⟩,⟨Z1112,Z4937,Z1112,Z1112⟩,⟨Z1871,Z5617,Z1871,Z1871⟩,⟨(R u112 Z2485 112),Z6724,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z336,Z3854,(R (R Z7533 u52 52) u116 116),Z336⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5056,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),Z5956,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2898 49),Z6908,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u9 Z524 9),Z4256,Z7666,(R u9 Z524 9)⟩,⟨(R u89 Z1510 89),Z5240,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2197,Z6180,Z2197,Z2197⟩,⟨Z3135,Z7050,Z3135,Z3135⟩⟩,⟨⟨Z894,Z4779,Z894,Z894⟩,⟨(R u96 Z1654 96),Z5422,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),(R (R Z6426 u52 52) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,(R (R Z7209 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3661,(R Z7361 u75 75),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u118 Z1139 118),Z4958,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1924,Z5652,Z1924,Z1924⟩,⟨Z2575,(R Z6771 u75 75),Z2575,Z2575⟩⟩,⟨⟨Z366,Z3874,Z7564,Z366⟩,⟨(R u89 Z1339 89),Z5079,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2084,Z6020,Z2084,Z2084⟩,⟨Z2988,Z6952,Z2988,Z2988⟩⟩,⟨⟨(R u77 Z646 77),Z4560,Z7745,(R u77 Z646 77)⟩,⟨(R u96 Z1548 96),Z5290,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2236,Z6224,Z2236,Z2236⟩,⟨Z3190,Z7108,Z3190,Z3190⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4817,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1750,Z5473,Z1750,Z1750⟩,⟨(R u112 Z2387 112),Z6535,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,Z7231,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z7249,(R u65 Z23 65)⟩,⟨Z968,Z4848,Z968,Z968⟩,⟨Z1759,Z5483,Z1759,Z1759⟩,⟨(R u48 Z2402 48),(R (R Z6547 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z263,Z3670,(R Z7368 u75 75),Z263⟩,⟨Z1154,Z4966,Z1154,Z1154⟩,⟨(R Z1950 u54 54),Z5704,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z6800 u52 52) u116 116),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z379,Z3881,Z7571,Z379⟩,⟨Z1353,Z5095,Z1353,Z1353⟩,⟨Z2095,Z6036,Z2095,Z2095⟩,⟨(R Z2995 u121 121),Z6961,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u77 Z654 77),Z4652,(R (R Z7756 u52 52) u116 116),(R u77 Z654 77)⟩,⟨(R u96 Z1559 96),Z5312,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2241 u75 75),(R Z6242 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3207,Z7116,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,Z7271,(R u65 Z117 65)⟩,⟨Z1017,Z4904,Z1017,Z1017⟩,⟨Z1812,Z5542,Z1812,Z1812⟩,⟨(R u112 Z2435 112),Z6596,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z288,Z3756,(R Z7397 u75 75),Z288⟩,⟨(R u119 Z1190 119),Z4990,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1978,Z5787,Z1978,Z1978⟩,⟨(R u118 Z2780 118),Z6855,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u9 Z465 9),Z4052,(R (R Z7606 u52 52) u116 116),(R u9 Z465 9)⟩,⟨(R u32 Z1425 32),Z5141,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2154,Z6092,Z2154,Z2154⟩,⟨(R Z3051 u121 121),Z7002,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z697,Z4745,(R (R Z7785 u52 52) u116 116),Z697⟩,⟨(R u96 Z1604 96),Z5345,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2280 112),(R Z6284 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7151,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z174,Z3596,(R Z7313 u75 75),Z174⟩,⟨Z1070,Z4926,Z1070,Z1070⟩,⟨Z1848,Z5589,Z1848,Z1848⟩,⟨(R u112 Z2474 112),Z6651,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3827,Z7510,(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z5023,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2019 119),Z5861,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6889,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R Z506 u73 73),Z4164,Z7650,(R Z506 u73 73)⟩,⟨(R (R Z1489 u13 13) u25 25),Z5215,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2177,(R (R Z6145 u52 52) u116 116),Z2177,Z2177⟩,⟨(R Z3104 u116 116),(R (R Z7026 u52 52) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z775 u75 75),Z4767,(R (R Z7821 u52 52) u116 116),(R Z775 u75 75)⟩,⟨(R u96 Z1643 96),Z5396,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u77 Z2330 77),Z6389,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3341,(R Z7180 u75 75),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z191,Z3644,(R Z7336 u75 75),Z191⟩,⟨Z1122,Z4942,Z1122,Z1122⟩,⟨(R (R Z1894 u5 5) u33 33),Z5625,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z6740,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩⟩,⟨⟨Z345,Z3860,(R (R Z7540 u52 52) u116 116),Z345⟩,⟨Z1322,Z5062,Z1322,Z1322⟩,⟨(R u112 Z2058 112),(R Z5966 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,(R Z6918 u75 75),Z2946,Z2946⟩⟩,⟨⟨Z567,Z4288,(R (R Z7676 u52 52) u116 116),Z567⟩,⟨(R u32 Z1521 32),Z5261,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2205,Z6188,Z2205,Z2205⟩,⟨(R Z3155 u117 117),(R Z7060 u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z920,Z4798,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2360 48),Z6462,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,Z7217,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3496,Z7255,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z984 u81 81),Z4865,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1763,Z5494,Z1763,Z1763⟩,⟨(R u48 Z2406 48),Z6561,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3684,(R Z7374 u75 75),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1172 u55 55),Z4970,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1957,Z5737,Z1957,Z1957⟩,⟨(R u113 Z2617 113),(R (R Z6812 u52 52) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z385,Z3885,Z7588,Z385⟩,⟨(R u89 Z1388 89),Z5106,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2104 u33 33),Z6050,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3005,Z6969,Z3005,Z3005⟩⟩,⟨⟨(R u77 Z664 77),Z4732,Z7767,(R u77 Z664 77)⟩,⟨(R u32 Z1576 32),Z5320,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2249 48),(R Z6247 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3235 u55 55),(R (R Z7131 u52 52) u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,Z7277,(R u65 Z130 65)⟩,⟨Z1027,Z4908,Z1027,Z1027⟩,⟨Z1817,Z5551,Z1817,Z1817⟩,⟨(R u48 Z2458 48),(R (R Z6608 u52 52) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z293,Z3761,Z7493,Z293⟩,⟨Z1195,Z5001,Z1195,Z1195⟩,⟨(R Z1998 u55 55),Z5822,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6861,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z472,Z4068,Z7616,Z472⟩,⟨(R u32 Z1432 32),Z5157,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2159,(R Z6106 u75 75),Z2159,Z2159⟩,⟨(R Z3074 u52 52),Z7008,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u77 Z705 77),Z4750,Z7796,(R u77 Z705 77)⟩,⟨(R u96 Z1608 96),Z5362,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2287 112),Z6354,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7157,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z178,Z3616,(R Z7319 u75 75),Z178⟩,⟨(R (R Z1090 u81 81) u117 117),Z4930,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1859,Z5600,Z1859,Z1859⟩,⟨(R u112 Z2478 112),(R (R Z6672 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z329,Z3831,Z7524,Z329⟩,⟨(R u96 Z1238 96),Z5035,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2023 119),Z5867,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6898,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R Z510 u73 73),Z4188,(R (R Z7654 u52 52) u116 116),(R Z510 u73 73)⟩,⟨(R u89 Z1499 89),Z5220,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2184,Z6158,Z2184,Z2184⟩,⟨Z3112,Z7040,Z3112,Z3112⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4771,Z7832,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z5407,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u77 Z2336 77),Z6410,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3357,(R Z7187 u75 75),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3651,(R Z7342 u75 75),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u118 Z1128 118),Z4946,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1901,Z5632,Z1901,Z1901⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R Z6748 u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨Z349,Z3866,(R (R Z7546 u52 52) u116 116),Z349⟩,⟨(R Z1328 u25 25),Z5067,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2067 112),Z5996,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,(R Z6923 u75 75),Z2959,Z2959⟩⟩,⟨⟨Z605,Z4344,Z7687,Z605⟩,⟨(R u32 Z1531 32),Z5272,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2217,Z6202,Z2217,Z2217⟩,⟨Z3165,(R Z7067 u75 75),Z3165,Z3165⟩⟩,⟨⟨(R Z930 u81 81),Z4804,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1712,Z5455,Z1712,Z1712⟩,⟨(R u48 Z2364 48),(R (R Z6472 u52 52) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,(R (R Z7221 u52 52) u116 116),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3505,(R (R Z7259 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z989,Z4870,Z989,Z989⟩,⟨(R (R Z1787 u3 3) u33 33),Z5511,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2411 48),Z6573,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z277,Z3699,(R Z7380 u75 75),Z277⟩,⟨(R u119 Z1178 119),Z4974,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u118 Z1962 118),Z5754,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2771 118),Z6828,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z403,Z3984,Z7595,Z403⟩,⟨(R u89 Z1399 89),Z5118,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6063,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3018,Z6980,Z3018,Z3018⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4736,Z7773,(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1580 32),Z5331,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2259 48),(R Z6258 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u119 Z3251 119),(R (R Z7139 u52 52) u116 116),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z159,Z3533,Z7290,Z159⟩,⟨(R Z1040 u116 116),Z4913,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1822,Z5564,Z1822,Z1822⟩,⟨(R u48 Z2464 48),(R (R Z6629 u52 52) u116 116),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z297,Z3765,Z7499,Z297⟩,⟨(R u32 Z1209 32),Z5008,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z5839,Z2007,Z2007⟩,⟨(R u119 Z2820 119),Z6867,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z497,Z4096,(R (R Z7622 u52 52) u116 116),Z497⟩,⟨(R u96 Z1446 96),Z5192,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2166,Z6122,Z2166,Z2166⟩,⟨Z3081,Z7014,Z3081,Z3081⟩⟩,⟨⟨Z723,Z4756,Z7802,Z723⟩,⟨(R u32 Z1630 32),Z5381,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2306,Z6365,Z2306,Z2306⟩,⟨Z3322,Z7170,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z182,Z3620,(R Z7324 u75 75),Z182⟩,⟨Z1095,Z4934,Z1095,Z1095⟩,⟨(R Z1868 u116 116),Z5610,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u112 Z2482 112),(R Z6715 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z333,Z3848,Z7530,Z333⟩,⟨(R u96 Z1245 96),Z5046,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z5887,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6903,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z518,Z4216,(R (R Z7661 u52 52) u116 116),Z518⟩,⟨(R u89 Z1505 89),Z5228,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2188,(R Z6170 u75 75),Z2188,Z2188⟩,⟨Z3130,Z7045,Z3130,Z3130⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4776,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),Z5417,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u77 Z2340 77),Z6422,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3378,Z7206,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3656,(R (R (R Z7356 u52 52) u75 75) u116 116),(R u65 Z232 65)⟩,⟨(R u118 Z1134 118),Z4955,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1920 u117 117),Z5642,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u113 Z2556 113),(R (R Z6758 u52 52) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3871,(R (R Z7554 u52 52) u116 116),Z353⟩,⟨(R u89 Z1336 89),Z5072,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2074 112),(R (R Z6005 u52 52) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2971 u50 50),(R Z6930 u75 75),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R Z614 u75 75),Z4444,Z7739,(R Z614 u75 75)⟩,⟨(R u32 Z1535 32),Z5277,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2227,(R (R Z6212 u52 52) u116 116),Z2227,Z2227⟩,⟨(R Z3182 u54 54),Z7100,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z934 u81 81),Z4810,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5465,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z6490,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,Z7228,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3510,Z7265,(R u65 Z69 65)⟩,⟨Z1010,Z4893,Z1010,Z1010⟩,⟨Z1796,Z5520,Z1796,Z1796⟩,⟨(R u112 Z2431 112),(R (R Z6577 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z284,Z3710,(R (R (R Z7386 u52 52) u75 75) u116 116),Z284⟩,⟨Z1185,Z4981,Z1185,Z1185⟩,⟨(R u118 Z1969 118),Z5769,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2775 118),Z6848,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4008,(R (R Z7599 u52 52) u116 116),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1413,Z5128,Z1413,Z1413⟩,⟨Z2144,Z6076,Z2144,Z2144⟩,⟨Z3044,(R (R Z6995 u52 52) u116 116),Z3044,Z3044⟩⟩,⟨⟨(R Z692 u13 13),Z4741,Z7779,(R Z692 u13 13)⟩,⟨(R u96 Z1600 96),Z5339,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2273 112),(R Z6268 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,Z7145,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3566,(R Z7308 u75 75),(R (R Z164 u2 2) u3 3)⟩,⟨Z1046,Z4922,Z1046,Z1046⟩,⟨(R Z1843 u52 52),Z5576,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2469 48),Z6644,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z308,Z3773,Z7504,Z308⟩,⟨(R u32 Z1216 32),Z5015,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2015 119),Z5846,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2832 119),(R (R Z6873 u52 52) u116 116),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z502,Z4132,Z7643,Z502⟩,⟨(R u96 Z1457 96),Z5207,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2170,Z6137,Z2170,Z2170⟩,⟨(R Z3099 u116 116),Z7020,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R Z747 u13 13),Z4760,Z7815,(R Z747 u13 13)⟩,⟨(R u32 Z1638 32),Z5385,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2319 u13 13),Z6374,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3333,(R Z7175 u75 75),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z187,Z3637,(R Z7331 u75 75),Z187⟩,⟨Z1116,Z4938,Z1116,Z1116⟩,⟨Z1873,Z5618,Z1873,Z1873⟩,⟨(R u112 Z2487 112),(R (R Z6725 u52 52) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z341,Z3855,Z7536,Z341⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5057,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),Z5958,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2901 49),Z6909,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u9 Z525 9),Z4264,(R (R Z7667 u52 52) u116 116),(R u9 Z525 9)⟩,⟨(R u89 (R u77 Z1511 77) 89),Z5248,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨Z2198,Z6182,Z2198,Z2198⟩,⟨Z3141,Z7051,Z3141,Z3141⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4782,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5423,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),(R (R Z6428 u52 52) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3386,Z7212,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3663,(R Z7362 u75 75),(R u65 Z239 65)⟩,⟨(R u118 Z1140 118),Z4959,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1931,Z5671,Z1931,Z1931⟩,⟨(R u49 Z2589 49),(R Z6772 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z374,Z3875,Z7565,Z374⟩,⟨(R u89 Z1340 89),Z5089,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2086,Z6024,Z2086,Z2086⟩,⟨Z2991,(R (R Z6953 u52 52) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u77 Z647 77),Z4564,Z7747,(R u77 Z647 77)⟩,⟨(R u96 Z1549 96),Z5297,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2237 u75 75),Z6226,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u118 Z3192 118),Z7109,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4818,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1751,Z5474,Z1751,Z1751⟩,⟨(R u112 Z2388 112),Z6538,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,(R (R Z7232 u52 52) u116 116),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7250,(R u65 Z24 65)⟩,⟨Z971,Z4859,Z971,Z971⟩,⟨Z1760,Z5487,Z1760,Z1760⟩,⟨(R u48 Z2403 48),(R (R Z6548 u52 52) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z267,Z3672,(R Z7369 u75 75),Z267⟩,⟨Z1159,Z4967,Z1159,Z1159⟩,⟨(R u118 Z1953 118),Z5706,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6803,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z380,Z3882,(R (R Z7572 u52 52) u116 116),Z380⟩,⟨Z1359,Z5101,Z1359,Z1359⟩,⟨(R u9 Z2096 9),(R Z6038 u75 75),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2996 u121 121),Z6962,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u77 Z658 77),Z4692,(R (R Z7757 u52 52) u116 116),(R u77 Z658 77)⟩,⟨(R u96 Z1560 96),Z5317,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2242,(R Z6244 u75 75),Z2242,Z2242⟩,⟨Z3211,Z7117,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R (R Z7272 u52 52) u116 116),(R u65 Z118 65)⟩,⟨Z1018,Z4905,Z1018,Z1018⟩,⟨Z1813,Z5543,Z1813,Z1813⟩,⟨(R u112 Z2436 112),Z6597,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z289,Z3758,Z7489,Z289⟩,⟨Z1191,Z4992,Z1191,Z1191⟩,⟨Z1988,Z5788,Z1988,Z1988⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6856,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u9 Z466 9),Z4056,Z7610,(R u9 Z466 9)⟩,⟨(R u32 Z1426 32),Z5148,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2155,Z6102,Z2155,Z2155⟩,⟨Z3052,(R (R Z7003 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u77 Z702 77),Z4746,(R (R Z7786 u52 52) u116 116),(R u77 Z702 77)⟩,⟨(R u96 Z1605 96),Z5346,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2281 112),(R Z6288 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7152 u52 52) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z175,Z3613,(R (R (R Z7314 u52 52) u75 75) u116 116),Z175⟩,⟨Z1071,Z4927,Z1071,Z1071⟩,⟨Z1851,Z5597,Z1851,Z1851⟩,⟨(R u112 Z2475 112),(R (R Z6662 u52 52) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3828,Z7511,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z5028,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2020 119),Z5862,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6893,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R Z507 u73 73),Z4168,Z7651,(R Z507 u73 73)⟩,⟨(R Z1490 u13 13),Z5216,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2179,(R (R Z6146 u52 52) u116 116),Z2179,Z2179⟩,⟨Z3105,Z7034,Z3105,Z3105⟩⟩,⟨⟨Z777,Z4768,(R (R Z7822 u52 52) u116 116),Z777⟩,⟨(R u96 Z1644 96),Z5397,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2332,Z6392,Z2332,Z2332⟩,⟨Z3351,(R Z7181 u75 75),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z192,Z3645,(R (R (R Z7337 u52 52) u75 75) u116 116),Z192⟩,⟨Z1124,Z4943,Z1124,Z1124⟩,⟨(R (R Z1896 u5 5) u33 33),Z5626,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2506 113),Z6741,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z346,Z3861,Z7543,Z346⟩,⟨Z1324,Z5063,Z1324,Z1324⟩,⟨(R u112 Z2061 112),Z5974,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2947,(R Z6919 u75 75),Z2947,Z2947⟩⟩,⟨⟨Z588,Z4320,(R (R Z7677 u52 52) u116 116),Z588⟩,⟨(R u32 Z1522 32),Z5269,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2207,Z6193,Z2207,Z2207⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7061 u75 75),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z924,Z4799,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5435,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2361 48),Z6465,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,Z7218,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3498,Z7256,(R u65 Z62 65)⟩,⟨(R Z985 u81 81),Z4866,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u48 Z2407 48),Z6566,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3686,(R Z7375 u75 75),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1173 u55 55),Z4971,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u118 Z1958 118),Z5743,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u49 Z2698 49),Z6821,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z386,Z3886,Z7590,Z386⟩,⟨(R u89 Z1390 89),Z5107,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2110,Z6054,Z2110,Z2110⟩,⟨Z3006,Z6974,Z3006,Z3006⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4733,Z7768,(R u77 (R Z665 u73 73) 77)⟩,⟨(R u32 Z1577 32),Z5321,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2253 48),(R Z6253 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3236 u55 55),Z7136,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3528,(R (R Z7280 u52 52) u116 116),(R Z139 u75 75)⟩,⟨Z1029,Z4910,Z1029,Z1029⟩,⟨Z1818,Z5552,Z1818,Z1818⟩,⟨(R u48 Z2460 48),Z6617,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z294,Z3762,Z7494,Z294⟩,⟨Z1201,Z5002,Z1201,Z1201⟩,⟨(R Z2001 u55 55),Z5834,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6862,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z475,Z4072,Z7617,Z475⟩,⟨(R u96 Z1440 96),Z5178,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2162,(R Z6108 u75 75),Z2162,Z2162⟩,⟨Z3075,Z7009,Z3075,Z3075⟩⟩,⟨⟨(R u77 Z706 77),Z4751,(R (R Z7797 u52 52) u116 116),(R u77 Z706 77)⟩,⟨(R u32 Z1627 32),Z5373,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2292,Z6361,Z2292,Z2292⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7160 u52 52) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z179,Z3617,(R Z7320 u75 75),Z179⟩,⟨(R (R Z1091 u81 81) u117 117),Z4931,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R Z1865 u116 116),Z5601,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2479 112),Z6705,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z330,Z3832,(R (R Z7525 u52 52) u116 116),Z330⟩,⟨(R u96 Z1241 96),Z5036,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,Z5870,Z2025,Z2025⟩,⟨(R (R Z2865 u52 52) u55 55),Z6899,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R u9 Z513 9),Z4196,Z7658,(R u9 Z513 9)⟩,⟨(R u77 Z1502 77),Z5221,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2185,Z6160,Z2185,Z2185⟩,⟨Z3115,Z7041,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4773,(R (R Z7840 u52 52) u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z5408,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u77 Z2337 77),Z6413,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3359,Z7202,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3652,(R Z7353 u75 75),(R u65 Z226 65)⟩,⟨(R u118 Z1130 118),Z4951,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1906,Z5633,Z1906,Z1906⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6750,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z350,Z3868,Z7549,Z350⟩,⟨(R Z1330 u25 25),Z5069,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2070 112),Z5998,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,(R Z6924 u75 75),Z2962,Z2962⟩⟩,⟨⟨Z606,Z4352,Z7733,Z606⟩,⟨(R u32 Z1532 32),Z5274,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2218,Z6205,Z2218,Z2218⟩,⟨Z3177,Z7088,Z3177,Z3177⟩⟩,⟨⟨(R Z931 u81 81),Z4805,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1723,Z5456,Z1723,Z1723⟩,⟨(R u112 Z2375 112),Z6481,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,Z7224,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3506,Z7262,(R u65 Z66 65)⟩,⟨Z990,Z4873,Z990,Z990⟩,⟨(R (R Z1788 u3 3) u33 33),Z5512,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u112 Z2428 112),Z6574,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z281,Z3703,(R Z7381 u75 75),Z281⟩,⟨Z1180,Z4975,Z1180,Z1180⟩,⟨Z1963,Z5760,Z1963,Z1963⟩,⟨(R u118 Z2772 118),Z6841,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z404,Z3988,Z7596,Z404⟩,⟨(R u89 Z1401 89),Z5119,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6066,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3025,Z6981,Z3025,Z3025⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4737,Z7774,(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1581 32),Z5332,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2260 48),(R Z6260 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u119 Z3252 119),Z7142,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z160,Z3536,Z7291,Z160⟩,⟨(R Z1041 u116 116),Z4915,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1839 u52 52),Z5567,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u48 Z2465 48),(R (R Z6630 u52 52) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z298,Z3767,Z7500,Z298⟩,⟨(R u32 Z1210 32),Z5012,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2009 119),Z5841,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2821 119),Z6868,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z498,Z4100,Z7630,Z498⟩,⟨(R u96 Z1450 96),Z5193,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2167,Z6130,Z2167,Z2167⟩,⟨Z3082,Z7015,Z3082,Z3082⟩⟩,⟨⟨Z724,Z4757,(R (R Z7805 u52 52) u116 116),Z724⟩,⟨(R u32 Z1634 32),Z5382,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2312,Z6366,Z2312,Z2312⟩,⟨Z3326,Z7171,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z184,Z3632,(R Z7325 u75 75),Z184⟩,⟨Z1101,Z4935,Z1101,Z1101⟩,⟨(R Z1869 u116 116),Z5612,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2483 112),Z6717,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z334,Z3850,Z7531,Z334⟩,⟨(R u96 Z1247 96),Z5053,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),(R (R Z5930 u52 52) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2882 118),Z6904,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z519,Z4220,Z7664,Z519⟩,⟨(R u77 Z1508 77),Z5234,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2189,Z6177,Z2189,Z2189⟩,⟨Z3131,Z7046,Z3131,Z3131⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4777,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z5418,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u77 Z2341 77),Z6424,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3380,Z7207,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3658,(R Z7359 u75 75),(R u65 Z233 65)⟩,⟨(R u118 Z1137 118),Z4956,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1922 u117 117),Z5649,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u113 Z2557 113),(R Z6765 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3872,(R (R Z7555 u52 52) u116 116),Z354⟩,⟨(R u89 Z1337 89),Z5075,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2076 112),(R (R Z6006 u52 52) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2984,(R Z6931 u75 75),Z2984,Z2984⟩⟩,⟨⟨(R Z616 u75 75),Z4452,Z7740,(R Z616 u75 75)⟩,⟨(R u96 Z1546 96),Z5279,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2229,Z6221,Z2229,Z2229⟩,⟨(R Z3184 u54 54),(R (R Z7101 u52 52) u116 116),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z936,Z4812,Z936,Z936⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5466,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z6533,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,Z7229,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3512,(R (R Z7266 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R Z1014 u52 52),Z4900,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1798,Z5526,Z1798,Z1798⟩,⟨(R u112 Z2432 112),(R (R Z6578 u52 52) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z285,Z3733,(R (R (R Z7387 u52 52) u75 75) u116 116),Z285⟩,⟨Z1186,Z4982,Z1186,Z1186⟩,⟨(R u118 Z1970 118),Z5773,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2776 118),Z6849,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4012,Z7603,(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1414 32),Z5131,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2145,(R (R Z6077 u52 52) u116 116),Z2145,Z2145⟩,⟨(R Z3046 u121 121),Z6999,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z693 u13 13),Z4742,Z7780,(R Z693 u13 13)⟩,⟨(R u96 Z1601 96),Z5342,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z6269 u52 52) u75 75) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,(R (R Z7146 u52 52) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3589,(R Z7310 u75 75),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1065 u5 5) u17 17),Z4923,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1844 u52 52),Z5583,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2471 48),Z6648,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z309,Z3774,Z7505,Z309⟩,⟨(R u32 Z1218 32),Z5019,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,Z5849,Z2016,Z2016⟩,⟨(R u119 Z2833 119),Z6882,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z503,Z4140,Z7644,Z503⟩,⟨(R u96 Z1458 96),Z5211,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2171,Z6138,Z2171,Z2171⟩,⟨(R Z3100 u116 116),Z7021,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z748 u13 13),Z4761,Z7816,(R Z748 u13 13)⟩,⟨(R u32 Z1639 32),Z5389,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2326,(R (R Z6377 u52 52) u116 116),Z2326,Z2326⟩,⟨Z3335,(R Z7176 u75 75),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z188,Z3639,(R Z7333 u75 75),Z188⟩,⟨(R Z1117 u54 54),Z4939,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1874,Z5619,Z1874,Z1874⟩,⟨(R u49 Z2495 49),Z6729,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z342,Z3856,Z7537,Z342⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5058,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2047 48),Z5960,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2904 49),Z6910,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u9 Z528 9),Z4268,Z7671,(R u9 Z528 9)⟩,⟨(R u77 Z1512 77),Z5249,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2202,Z6184,Z2202,Z2202⟩,⟨Z3147,Z7052,Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4783,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5424,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),Z6445,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3388,Z7213,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z247,Z3665,(R Z7363 u75 75),Z247⟩,⟨(R u118 Z1141 118),Z4960,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1937,Z5692,Z1937,Z1937⟩,⟨(R u49 Z2590 49),(R (R (R Z6773 u52 52) u75 75) u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z375,Z3876,Z7566,Z375⟩,⟨(R u89 Z1341 89),Z5092,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u9 Z2087 9),Z6029,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2992,Z6956,Z2992,Z2992⟩⟩,⟨⟨(R u77 Z648 77),Z4576,(R (R Z7748 u52 52) u116 116),(R u77 Z648 77)⟩,⟨(R u96 Z1556 96),Z5298,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2238 u75 75),Z6230,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u118 Z3193 118),Z7110,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4828,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1752,Z5476,Z1752,Z1752⟩,⟨(R u112 Z2389 112),Z6541,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,Z7236,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33545 ok33545)
