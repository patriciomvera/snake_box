import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s19153 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 6862963501421172195358) (lf 122889) (lf 122889)) (node (lf 100617327796375) (lf 127552476479496) (lf 100617327796375) (lf 100617327796375)) (lf 14832803997) (lf 3326245)) (node (node (lf 47832447000599) (lf 9298140892434703007788) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 14093533198) (lf 12819325111) (lf 12819325111)) (lf 132506789159081) (lf 3178857)) (node (node (lf 11544101029) (lf 8855419056655101018196) (lf 11544101029) (lf 11544101029)) (node (lf 100344827939109294114897932) (lf 127554355527716) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136355885252788) (lf 7600815242275805528080)) (node (node (lf 130854635823270) (lf 1157559255793827878) (lf 130854635823270) (lf 130854635823270)) (lf 9002984002601856041108) (lf 69827243729007) (lf 7896134288639582126104))) (node (node (node (lf 92369178460297) (lf 8855392005370522796062) (lf 92369178460297) (lf 92369178460297)) (node (lf 8120639529) (lf 82466190835724) (lf 8120639529) (lf 8120639529)) (lf 14967038159) (lf 3277107)) (node (node (lf 101715094462601) (lf 8855392014166615818286) (lf 101715094462601) (lf 101715094462601)) (node (lf 96718788214909369626001440) (lf 8560027921910960783380) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 13429788193594314407980) (lf 3309941)) (node (node (lf 89464347826477860678565896) (lf 17248092168) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436448785) (lf 9002956955159259398182) (lf 5436448785) (lf 5436448785)) (lf 66528440393833) (lf 7896107262643771342864)) (node (node (lf 16174686381) (lf 1157554862176436328) (lf 16174686381) (lf 16174686381)) (lf 1108007568553951382) (lf 1056881) (lf 6420223628153316507676))) (node (node (node (lf 5301985295) (lf 7822320299542938452008) (lf 5301985295) (lf 5301985295)) (node (lf 67623924883483) (lf 9932275726) (lf 67623924883483) (lf 67623924883483)) (lf 1826977) (lf 3424585)) (node (node (lf 85837127663781805736230924) (lf 9298113876334496874550) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459212463857270853) (lf 90170020102166) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 13503584177088541573198) (lf 3391869)) (node (node (lf 8560118009301034107016) (lf 141303619682316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 185823237144659) (lf 115461874925636) (lf 185823237144659) (lf 185823237144659)) (lf 68727732002907) (lf 7895909108658213191704)) (node (node (lf 64324987412517) (lf 1071931485486956552) (lf 64324987412517) (lf 64324987412517)) (lf 14564368585) (lf 3293453) (lf 8855256896282189807644))) (node (node (node (lf 1243022086335823893) (lf 9371909852132142661672) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685107373) (lf 945846087204503566) (lf 12685107373) (lf 12685107373)) (lf 135255904026790) (lf 3359067)) (node (node (lf 122058542678175) (lf 8855392028460266979400) (lf 122058542678175) (lf 122058542678175)) (node (lf 119310502109321) (lf 11945787418) (lf 119310502109321) (lf 119310502109321)) (lf 132507192107241) (lf 7600743184681767469072)) (node (node (lf 129754184655012) (lf 141302814277658) (lf 129754184655012) (lf 129754184655012)) (node (lf 119311307530389) (lf 130857722298476) (lf 119311307530389) (lf 119311307530389)) (lf 68727732084845) (lf 7379481339386699038744)) (node (node (lf 134702322458773) (lf 9127018504) (lf 134702322458773) (lf 134702322458773)) (lf 16846119123) (lf 3522841) (lf 8043735265026314502172)))) (node (node (node (node (lf 319503) (lf 9297942726354516951070) (lf 319503) (lf 319503)) (node (lf 135802505322647) (lf 135249057988616) (lf 135802505322647) (lf 135802505322647)) (lf 1826911) (lf 3522857)) (node (node (lf 118209782161559) (lf 8043618181331607306286) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 16375513102) (lf 12819292335) (lf 12819292335)) (lf 8255283307) (lf 3244397)) (node (node (lf 30239724216359) (lf 9372026971011221946454) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906480325) (lf 135250937036836) (lf 15906480325) (lf 15906480325)) (lf 66528440148023) (lf 9297915697060171284496)) (node (node (lf 7583703087) (lf 141303082745898) (lf 7583703087) (lf 7583703087)) (lf 65426781003799) (lf 115457138711701987074490430) (lf 9298113859841822457880))) (node (node (node (lf 900812294652559497) (lf 9372026940224896368670) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639129) (lf 11140382732) (lf 12416639129) (lf 12416639129)) (lf 14966972575) (lf 3424565)) (node (node (lf 7969822190145161576596) (lf 9298239972726016966702) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564833) (lf 9002758786880050085908) (lf 1564833) (lf 1564833)) (lf 132507057627309) (lf 3277175)) (node (node (lf 97318121824393) (lf 1157559253780561928) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448525) (lf 15570108458) (lf 14027448525) (lf 14027448525)) (lf 136905775554793) (lf 7822347307946563190800)) (node (node (lf 1466419) (lf 1157560360003092588) (lf 1466419) (lf 1466419)) (lf 8120901719) (lf 2105585) (lf 7895963154052764991516))) (node (node (node (lf 44531361898509) (lf 9371846801737359360040) (lf 44531361898509) (lf 44531361898509)) (node (lf 104466222637234) (lf 747680004065902606) (lf 104466222637234) (lf 104466222637234)) (lf 1777873) (lf 3162451)) (node (node (lf 120958896832669) (lf 9372080996614564446262) (lf 120958896832669) (lf 120958896832669)) (node (lf 117111747322053) (lf 115458787917846) (lf 117111747322053) (lf 117111747322053)) (lf 16175194319) (lf 3506557)) (node (node (lf 1342130966965354539) (lf 2105358) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14363033811) (lf 134153572876356) (lf 14363033811) (lf 14363033811)) (lf 69827243630651) (lf 6420178589958019465240)) (node (node (lf 93091568025198314593222676) (lf 6124985639985762959368) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14564270233) (lf 3457297) (lf 7822257242551085383708))) (node (node (node (lf 99516339658901) (lf 6862972516317008347180) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058205) (lf 11140382734) (lf 12685058205) (lf 12685058205)) (lf 62129453998121) (lf 3408225)) (node (node (lf 270353) (lf 9372026963314640552008) (lf 270353) (lf 270353)) (node (lf 972891882211803272) (lf 15838576666) (lf 972891882211803272) (lf 972891882211803272)) (lf 9445818464106941382832) (lf 9297843639466133225488)) (node (node (lf 1433647) (lf 141304022384666) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 134156391448686) (lf 134704470319301) (lf 134704470319301)) (lf 114852675792889672121417788) (lf 7600878297068635340824)) (node (node (lf 9002857884217955877012) (lf 7748371176069194350600) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6241820749) (lf 3375389) (lf 9298122869240100470812)))) (node (node (node (node (lf 22541666230281) (lf 9297978755151535980574) (lf 22541666230281) (lf 22541666230281)) (node (lf 9076653869361651826838) (lf 82464848592908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6376054815) (lf 3260715)) (node (node (lf 117659959230615) (lf 7600959373956556062766) (lf 117659959230615) (lf 117659959230615)) (node (lf 17114325167) (lf 1126029657402867726) (lf 17114325167) (lf 17114325167)) (lf 8255266859) (lf 3375473)) (node (node (lf 12282306727) (lf 9372063014101892137072) (lf 12282306727) (lf 12282306727)) (node (lf 1062970472298815684) (lf 107763280150566) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1684412239320891446) (lf 7600842263873569800208)) (node (node (lf 7583703081) (lf 1157560356110778418) (lf 7583703081) (lf 7583703081)) (lf 135804653068499) (lf 140204578824415) (lf 9298140881439586730008))) (node (node (node (lf 42334217805837) (lf 9297942731852075089960) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622837) (lf 14093533196) (lf 16711622837) (lf 16711622837)) (lf 729169) (lf 3408193)) (node (node (lf 50029859676187) (lf 9371864822732938641460) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105533) (lf 115458653700116) (lf 2105533) (lf 2105533)) (lf 131957301805228) (lf 3449251)) (node (node (lf 128105521160357) (lf 17247191052) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027432137) (lf 16509747242) (lf 14027432137) (lf 14027432137)) (lf 9445854497302812360888) (lf 9298113855443775946768)) (node (node (lf 168229171806259) (lf 9126903816) (lf 168229171806259) (lf 168229171806259)) (lf 5973385241) (lf 3318163) (lf 9371720694350722990108))) (node (node (node (lf 82209907429036952849072136) (lf 8855364989270316662824) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 137451705688242) (lf 10066509838) (lf 137451705688242) (lf 137451705688242)) (lf 9445732885817342951584) (lf 3293523)) (node (node (lf 52228882915351) (lf 9372026955618059157562) (lf 52228882915351) (lf 52228882915351)) (node (lf 14228750533) (lf 135249997512726) (lf 14228750533) (lf 14228750533)) (lf 17114718383) (lf 3408255)) (node (node (lf 59926403964965) (lf 1157554856539291668) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135158341) (lf 129756465823826) (lf 64327135158341) (lf 64327135158341)) (lf 13946306040904549089338) (lf 9371657641756916432920)) (node (node (lf 103915996995733) (lf 6051207670890045292552) (lf 103915996995733) (lf 103915996995733)) (lf 104576584825608357357961242) (lf 3227925) (lf 8855337961075482624028))) (node (node (node (lf 98966516727957) (lf 8855220876281263800364) (lf 98966516727957) (lf 98966516727957)) (node (lf 1564735) (lf 344078) (lf 1564735) (lf 1564735)) (lf 1621357445551554600) (lf 3514795)) (node (node (lf 1319057) (lf 9371900864724097204300) (lf 1319057) (lf 1319057)) (node (lf 1695949) (lf 16778215450) (lf 1695949) (lf 1695949)) (lf 1675407239156768852) (lf 8855139796094808195088)) (node (node (lf 34637770743823) (lf 1157522971909570598) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311307415701) (lf 137455329034356) (lf 119311307415701) (lf 119311307415701)) (lf 139105067180253) (lf 7379535382582227583000)) (node (node (lf 65424633258023) (lf 9127149576) (lf 65424633258023) (lf 65424633258023)) (lf 6241755165) (lf 3359007) (lf 6420223629252828135454)))) (node (node (node (node (lf 92919001391241) (lf 7896107270340352737310) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639543) (lf 127550328258572) (lf 8120639543) (lf 8120639543)) (lf 14967070935) (lf 3506477)) (node (node (lf 84628054252200188107210772) (lf 9371864819434403758126) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516145) (lf 82473304375316) (lf 516145) (lf 516145)) (lf 68727060930605) (lf 3506545)) (node (node (lf 57727112241189) (lf 1157506477221642248) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 130853024677926) (lf 1712209) (lf 1712209)) (lf 16712130743) (lf 9297978747454954586128)) (node (node (lf 11879702673) (lf 17248878696) (lf 11879702673) (lf 11879702673)) (lf 1108007568621101266) (lf 9445881518900173848766) (lf 7822131141761518780444))) (node (node (node (lf 43432789811215) (lf 9371765736944066543656) (lf 43432789811215) (lf 43432789811215)) (node (lf 1531963) (lf 16375513100) (lf 1531963) (lf 1531963)) (lf 1827037) (lf 3227973)) (node (node (lf 1270064576834273307) (lf 9371846809433940754486) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 2105521) (lf 137448886583316) (lf 2105521) (lf 2105521)) (lf 69826572574799) (lf 3219847)) (node (node (lf 8560118009301034123428) (lf 17247322124) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399313) (lf 129754318340146) (lf 14027399313) (lf 14027399313)) (lf 2056315) (lf 6715317487938654404632)) (node (node (lf 12483723443) (lf 747672307484442632) (lf 12483723443) (lf 12483723443)) (lf 14564384981) (lf 3482023) (lf 8855220867485170778140))) (node (node (node (lf 936845490254913672) (lf 9298113868637915480104) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8389107765) (lf 213006) (lf 8389107765) (lf 8389107765)) (lf 1908903) (lf 3424597)) (node (node (lf 122608365592727) (lf 7822347338732888768584) (lf 122608365592727) (lf 122608365592727)) (node (lf 99135754527527676485861384) (lf 11006148634) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 62129856946281) (lf 5829855753602429288464)) (node (node (lf 90673421238059478307602444) (lf 1157560354231730198) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632852) (lf 129757942218856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1144052860663316666) (lf 7600815246673852039192)) (node (node (lf 101716973625493) (lf 8781325793804024987656) (lf 101716973625493) (lf 101716973625493)) (lf 16846135515) (lf 3408153) (lf 9371864809538799108124))) (node (node (node (lf 954862087519273109) (lf 7527109346167288709164) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228309023) (lf 137447141097486) (lf 4228309023) (lf 4228309023)) (lf 16712016073) (lf 3228003)) (node (node (lf 160532187643941) (lf 8855392031758801862734) (lf 160532187643941) (lf 160532187643941)) (node (lf 1679437) (lf 97867541135396) (lf 1679437) (lf 1679437)) (lf 136905641074869) (lf 7379409277394614468624)) (node (node (lf 104465417232550) (lf 11141128230) (lf 104465417232550) (lf 104465417232550)) (lf 134704470204565) (lf 9445872513900345000124) (lf 8855337958876459368472)) (node (node (lf 101717107957911) (lf 8560090965708674318344) (lf 101717107957911) (lf 101717107957911)) (lf 16980353243) (lf 3195173) (lf 7895963155152276619294))))) (node (node (node (node (node (lf 188425) (lf 7379481342685233922078) (lf 188425) (lf 188425)) (node (lf 135801968418983) (lf 129751499767816) (lf 135801968418983) (lf 135801968418983)) (lf 16980353229) (lf 3408169)) (node (node (lf 47832447049751) (lf 9372026947921477763116) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325103) (lf 15570108430) (lf 12819325103) (lf 12819325103)) (lf 136904835670185) (lf 3211625)) (node (node (lf 12080971941) (lf 9298239993616737894484) (lf 12080971941) (lf 12080971941)) (node (lf 14027432133) (lf 129753378816036) (lf 14027432133) (lf 14027432133)) (lf 138554908508340) (lf 7822176171160722800656)) (node (node (lf 1450033) (lf 1157560355305472038) (lf 1450033) (lf 1450033)) (lf 9003002017000365523092) (lf 115457138711704186634747966) (lf 8855364980474223640600))) (node (node (node (lf 109961364504713) (lf 9150548917749667250206) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639513) (lf 10066509836) (lf 8120639513) (lf 8120639513)) (lf 17114587351) (lf 3309875)) (node (node (lf 101715094446217) (lf 9298113871936450363438) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 91269397528596) (lf 1564861) (lf 1564861)) (lf 13429734148749316948012) (lf 3342709)) (node (node (lf 97318121824421) (lf 1044909887320236040) (lf 97318121824421) (lf 97318121824421)) (node (lf 7583965257) (lf 11945787434) (lf 7583965257) (lf 7583965257)) (lf 113643749955258445950812216) (lf 8855337954478412857360)) (node (node (lf 11879653521) (lf 1157559260223012968) (lf 11879653521) (lf 11879653521)) (lf 1777753) (lf 2105599) (lf 7379454319987958022172))) (node (node (node (lf 43433863667727) (lf 7896107275837910876200) (lf 43433863667727) (lf 43433863667727)) (node (lf 94905178124558541550665754) (lf 1071938082556772366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1810649) (lf 3490121)) (node (node (lf 103364831715476) (lf 9371900852629469298742) (lf 103364831715476) (lf 103364831715476)) (node (lf 178125984563269) (lf 91269531746326) (lf 178125984563269) (lf 178125984563269)) (lf 13503584177088541573166) (lf 3416479)) (node (node (lf 32438747504683) (lf 141304022384652) (lf 32438747504683) (lf 32438747504683)) (node (lf 185823505580115) (lf 127556503011396) (lf 185823505580115) (lf 185823505580115)) (lf 68727732002875) (lf 8855139800492854706200)) (node (node (lf 64324987412501) (lf 1107960283042791432) (lf 64324987412501) (lf 64324987412501)) (lf 16711885013) (lf 3326221) (lf 9297978754052024352796))) (node (node (node (lf 1243039678521868309) (lf 9298239969427482083368) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12685107357) (lf 1071946878649925646) (lf 12685107357) (lf 12685107357)) (lf 1908841) (lf 3473755)) (node (node (lf 270367) (lf 9298113886230101524552) (lf 270367) (lf 270367)) (node (lf 128106595131529) (lf 13153894426) (lf 128106595131529) (lf 128106595131529)) (lf 132507192107185) (lf 7822104113566684741648)) (node (node (lf 129754989985965) (lf 141303082745882) (lf 129754989985965) (lf 129754989985965)) (node (lf 121510330785989) (lf 134156257230956) (lf 121510330785989) (lf 121510330785989)) (lf 114852675792889672658419804) (lf 7600842268271616311320)) (node (node (lf 9002857885867424759972) (lf 1044909887320178696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1126021967399051474) (lf 3244315) (lf 8855392004271011168284)))) (node (node (node (node (lf 319511) (lf 9371729702649489375262) (lf 319511) (lf 319511)) (node (lf 9076653869361651925158) (lf 137448081276936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376087583) (lf 3162411)) (node (node (lf 118209782210711) (lf 8855274920576303972398) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 16509747214) (lf 12819292319) (lf 12819292319)) (lf 7315742763) (lf 3211631)) (node (node (lf 3154452519) (lf 9372081014206750490710) (lf 3154452519) (lf 3154452519)) (node (lf 15906611405) (lf 137449960325156) (lf 15906611405) (lf 15906611405)) (lf 69826975031351) (lf 6862963493724590800912)) (node (node (lf 3288702993) (lf 11946696754) (lf 3288702993) (lf 3288702993)) (lf 135804250415315) (lf 140204578889967) (lf 8855401009271242670104))) (node (node (node (lf 24740957921293) (lf 7379481348182792060968) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622839) (lf 344076) (lf 16711622839) (lf 16711622839)) (lf 17114587295) (lf 3359031)) (node (node (lf 7969822190145161576584) (lf 9372026949020989390894) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105535) (lf 9932455956) (lf 2105535) (lf 2105535)) (lf 139104127393965) (lf 3309943)) (node (node (lf 101716168335497) (lf 17247092748) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448521) (lf 15838576682) (lf 14027448521) (lf 14027448521)) (lf 136905775554777) (lf 9298086833846011674640)) (node (node (lf 32439284441139) (lf 1157562559160598638) (lf 32439284441139) (lf 32439284441139)) (lf 5973401625) (lf 3187075) (lf 9297915703657241051164))) (node (node (node (lf 26939175854089) (lf 9371864816135868874792) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126004373065261234) (lf 82466190835726) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 2105561) (lf 3195219)) (node (node (lf 990895282853224596) (lf 8855337977568157040698) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 116561924391109) (lf 127553416003606) (lf 116561924391109) (lf 116561924391109)) (lf 16175194287) (lf 3539325)) (node (node (lf 1342130966965370923) (lf 141303619682318) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14631469267) (lf 135253084520516) (lf 14631469267) (lf 14631469267)) (lf 69827243499579) (lf 7379409281792660979736)) (node (node (lf 101716973740197) (lf 81372987424776) (lf 101716973740197) (lf 101716973740197)) (lf 16711884953) (lf 3490065) (lf 7600959364060951412764))) (node (node (node (lf 117108525703317) (lf 7527055302971760164908) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091061) (lf 945847186716147726) (lf 16980091061) (lf 16980091061)) (lf 66527500509225) (lf 3440993)) (node (node (lf 1319071) (lf 9372062992111659581512) (lf 1319071) (lf 1319071)) (node (lf 1044953874766045320) (lf 15972810778) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 2007157) (lf 6198808649475800924176)) (node (node (lf 26941189349391) (lf 141298250367012) (lf 26941189349391) (lf 26941189349391)) (node (lf 117112149942421) (lf 135255903092846) (lf 117112149942421) (lf 117112149942421)) (lf 114852675792886373586534460) (lf 8855256894083166552088)) (node (node (lf 9002857885867424645268) (lf 9076536749378697986056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8389369941) (lf 3391773) (lf 9298239962830412316700)))) (node (node (node (node (lf 40133852274697) (lf 9371783745845017919518) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653868811560468630) (lf 1744945164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8523604047) (lf 3309867)) (node (node (lf 963870386419859607) (lf 7822320302841473335342) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325151) (lf 6051207677487115059220) (lf 17114325151) (lf 17114325151)) (lf 1941613) (lf 3408241)) (node (node (lf 100067236446375) (lf 9372081028500401651824) (lf 100067236446375) (lf 100067236446375)) (node (lf 16040730831) (lf 115459861659686) (lf 16040730831) (lf 16040730831)) (lf 1684415537855774774) (lf 8855220860888101011472)) (node (node (lf 7583703057) (lf 17248583748) (lf 7583703057) (lf 7583703057)) (lf 122609976631447) (lf 140204578824383) (lf 9298239960631389061144))) (node (node (node (lf 1206988891270283277) (lf 7896026211044618059816) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12416524441) (lf 15570108428) (lf 12416524441) (lf 12416524441)) (lf 1056849) (lf 3440961)) (node (node (lf 50031738724379) (lf 9150539922645040398388) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515697) (lf 127553281785876) (lf 1515697) (lf 1515697)) (lf 138554371571884) (lf 3473785)) (node (node (lf 128104447385737) (lf 90170758299660) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948557) (lf 16778215466) (lf 16174948557) (lf 16174948557)) (lf 9445854497302812229816) (lf 9298239956233342550032)) (node (node (lf 102816619602099) (lf 1044909887320064008) (lf 102816619602099) (lf 102816619602099)) (lf 8120901705) (lf 3350935) (lf 7379481341585722294300))) (node (node (node (lf 82209907429036952849055752) (lf 9298086847040151207976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124085) (lf 945838390622994446) (lf 4094124085) (lf 4094124085)) (lf 2900074) (lf 3342675)) (node (node (lf 86440483642843358226989070) (lf 9372062984415078187066) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1646665) (lf 137449020801046) (lf 1646665) (lf 1646665)) (lf 16040714415) (lf 3441023)) (node (node (lf 59926403964941) (lf 1157559254585868308) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 130855977467986) (lf 46734814781461) (lf 46734814781461)) (lf 140204578660539) (lf 6420223625954293252120)) (node (node (lf 99517816152213) (lf 6124994647185017716744) (lf 99517816152213) (lf 99517816152213)) (lf 12765696389844770185242) (lf 3277077) (lf 9298059818845317169180))) (node (node (node (lf 116558702772373) (lf 9297942734051098345516) (lf 116558702772373) (lf 116558702772373)) (node (lf 4228341815) (lf 115454224187406) (lf 4228341815) (lf 4228341815)) (lf 1621361843598065704) (lf 3539297)) (node (node (lf 1351717) (lf 9372026965513663807564) (lf 1351717) (lf 1351717)) (node (lf 1794253) (lf 7231871364596804927524) (lf 1794253) (lf 1794253)) (lf 1675407239156768820) (lf 9297861653864642740240)) (node (node (lf 61026049810447) (lf 1157532867514368038) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704738771093) (lf 137455463252086) (lf 134704738771093) (lf 134704738771093)) (lf 139105067180221) (lf 7600959361861928157208)) (node (node (lf 65424633258007) (lf 1071931485487185928) (lf 65424633258007) (lf 65424633258007)) (lf 8389369885) (lf 3408159) (lf 6715371534432717832222)))) (node (node (node (node (lf 110511187435657) (lf 8855337962174994251806) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639465) (lf 134148203331596) (lf 3825639465) (lf 3825639465)) (lf 14967070927) (lf 3162419)) (node (node (lf 84628054252200188107210760) (lf 8043708253324154880046) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 466993) (lf 9932324884) (lf 466993) (lf 466993)) (lf 62129722466349) (lf 3539313)) (node (node (lf 57727112241161) (lf 747672307484598280) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465225) (lf 134151559610406) (lf 5436465225) (lf 5436465225)) (lf 17114783959) (lf 9371765723749927010320)) (node (node (lf 16174686383) (lf 17248911468) (lf 16174686383) (lf 16174686383)) (lf 9076798002144061571222) (lf 2105473) (lf 7895918118056491204636))) (node (node (node (lf 43433863553039) (lf 7379535391378320605224) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439015923739) (lf 16509747212) (lf 32439015923739) (lf 32439015923739)) (lf 1827033) (lf 3260741)) (node (node (lf 1270064576834289691) (lf 9371864823832450269238) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105505) (lf 82466190868502) (lf 2105505) (lf 2105505)) (lf 69826572574767) (lf 3244411)) (node (node (lf 8560081976655523119240) (lf 141302814277644) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16174948497) (lf 130853829984306) (lf 16174948497) (lf 16174948497)) (lf 69827377979499) (lf 7379400274593406222360)) (node (node (lf 12483739827) (lf 801715503818194952) (lf 12483739827) (lf 12483739827)) (lf 14564384969) (lf 3514795) (lf 9297942725255005323292))) (node (node (node (lf 1220629) (lf 9371900844932887904296) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 115454224056334) (lf 8389107757) (lf 8389107757)) (lf 2023663) (lf 3473749)) (node (node (lf 104464343359638) (lf 8855365006862502707272) (lf 104464343359638) (lf 104464343359638)) (node (lf 128107132035269) (lf 945846087204503578) (lf 128107132035269) (lf 128107132035269)) (lf 111225898279995991998988336) (lf 6198790635077291409424)) (node (node (lf 130304007577765) (lf 141298384551962) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400518164) (lf 130857453863016) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 138555311210682) (lf 7895963151853741735960)) (node (node (lf 134702591025317) (lf 738665108095582216) (lf 134702591025317) (lf 134702591025317)) (lf 14967070931) (lf 3424537) (lf 7822347314543632957468))) (node (node (node (lf 1237015) (lf 8043618180232095678508) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 11945787406) (lf 8523341879) (lf 8523341879)) (lf 16712016041) (lf 3260771)) (node (node (lf 160532187676709) (lf 9298239990318203011150) (lf 160532187676709) (lf 160532187676709)) (node (lf 44535388872717) (lf 107763145932836) (lf 44535388872717) (lf 44535388872717)) (lf 139104664330421) (lf 6420223621556246741008)) (node (node (lf 130853696299174) (lf 1157540564095877158) (lf 130853696299174) (lf 130853696299174)) (lf 9003002018649834406084) (lf 9445872513899808129212) (lf 9298059816646293913624)) (node (node (lf 135802102669491) (lf 107761266884616) (lf 135802102669491) (lf 135802102669491)) (lf 14832853149) (lf 3227941) (lf 8855193846986918133790))))) (node (node (node (node (node (lf 319497) (lf 7600842271570151194654) (lf 319497) (lf 319497)) (node (lf 135801968418967) (lf 130851011411976) (lf 135801968418967) (lf 135801968418967)) (lf 14832738461) (lf 3424553)) (node (node (lf 100615985504407) (lf 9372080991117006307372) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325087) (lf 15838576654) (lf 12819325087) (lf 12819325087)) (lf 1117024664621220008) (lf 3309929)) (node (node (lf 12081004709) (lf 9372026969911710318676) (lf 12081004709) (lf 12081004709)) (node (lf 15906513101) (lf 130852890460196) (lf 15906513101) (lf 15906513101)) (lf 1135043461982617780) (lf 7895963147455695224848)) (node (node (lf 3288719401) (lf 1157562554328760358) (lf 3288719401) (lf 3288719401)) (lf 9003002018649834291348) (lf 115457138711704186634616894) (lf 7896161310237346398232))) (node (node (node (lf 109962438246537) (lf 9298122870339612098590) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416639157) (lf 213004) (lf 12416639157) (lf 12416639157)) (lf 14967038111) (lf 3326259)) (node (node (lf 119307280490633) (lf 8855419035764380090414) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564857) (lf 7748380189865518874644) (lf 1564857) (lf 1564857)) (lf 13429788191944845393964) (lf 3211639)) (node (node (lf 101716168335525) (lf 1157552656710696968) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436416017) (lf 13153894442) (lf 5436416017) (lf 5436416017)) (lf 113643749955258445145505848) (lf 9298059812248247402512)) (node (node (lf 16174686377) (lf 1157555961956515948) (lf 16174686377) (lf 16174686377)) (lf 5973401685) (lf 2105597) (lf 7600815248872875294748))) (node (node (node (lf 1187857) (lf 8855337967672552390696) (lf 1187857) (lf 1187857)) (node (lf 138001394393267) (lf 82465117093902) (lf 138001394393267) (lf 138001394393267)) (lf 1810641) (lf 3391821)) (node (node (lf 120957017759892) (lf 9372026953419035902006) (lf 120957017759892) (lf 120957017759892)) (node (lf 178126521434181) (lf 10066673686) (lf 178126521434181) (lf 178126521434181)) (lf 13503584176538449985582) (lf 3441021)) (node (node (lf 1342104577880981547) (lf 17247191054) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 185823505596499) (lf 129755526299716) (lf 185823505596499) (lf 185823505596499)) (lf 68727731871803) (lf 9297861658262689251352)) (node (node (lf 64324987297813) (lf 5534689829625983565832) (lf 64324987297813) (lf 64324987297813)) (lf 14564368537) (lf 3408145) (lf 9371765730346996776988))) (node (node (node (lf 1243039680132481045) (lf 9372026945722454507560) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16980091067) (lf 801731996492808206) (lf 16980091067) (lf 16980091067)) (lf 66528037642313) (lf 3318163)) (node (node (lf 270365) (lf 8855401035659521736776) (lf 270365) (lf 270365)) (node (lf 128107132035209) (lf 14093533210) (lf 128107132035209) (lf 128107132035209)) (lf 132507057856689) (lf 7895891089861657165840)) (node (node (lf 129754989961380) (lf 141303216979994) (lf 129754989961380) (lf 129754989961380)) (node (lf 134705007206611) (lf 135255768875116) (lf 134705007206611) (lf 134705007206611)) (lf 114852675792889672658419772) (lf 8855220865286147522584)) (node (node (lf 9002857885867424759956) (lf 7231862342004387381256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6241869909) (lf 3277083) (lf 9298113862040845713436)))) (node (node (node (node (lf 1122313) (lf 7379517371482252951582) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925142) (lf 8560235080896750436360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6376054863) (lf 3195179)) (node (node (lf 100066162573463) (lf 9297996778346138517550) (lf 100066162573463) (lf 100066162573463)) (node (lf 17114325175) (lf 16778215438) (lf 17114325175) (lf 17114325175)) (lf 8255299691) (lf 3244399)) (node (node (lf 3691323431) (lf 9372026973210245202010) (lf 3691323431) (lf 3691323431)) (node (lf 130306155323589) (lf 11140415526) (lf 130306155323589) (lf 130306155323589)) (lf 1684415537923154006) (lf 9371720687753653223440)) (node (node (lf 7583703085) (lf 1157554858552557618) (lf 7583703085) (lf 7583703085)) (lf 119311441748119) (lf 140204578889951) (lf 9298122867041077215256))) (node (node (node (lf 42333143965709) (lf 7527055300772736909352) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622761) (lf 11945787404) (lf 12416622761) (lf 12416622761)) (lf 778333) (lf 3359035)) (node (node (lf 7969822190145161560200) (lf 9372080992216517935150) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548473) (lf 97866467393556) (lf 1548473) (lf 1548473)) (lf 138554573168844) (lf 3408249)) (node (node (lf 97318121808009) (lf 141297176444940) (lf 97318121808009) (lf 97318121808009)) (node (lf 16174948559) (lf 15972810794) (lf 16174948559) (lf 16174948559)) (lf 136905641238745) (lf 7896161305839299887120)) (node (node (lf 168228903354419) (lf 1157560360539963508) (lf 168228903354419) (lf 168228903354419)) (lf 5973385289) (lf 3252619) (lf 6420241642551826022428))) (node (node (node (lf 44531361898505) (lf 7822347321140702724136) (lf 44531361898505) (lf 44531361898505)) (node (lf 137451705696443) (lf 801723200399654926) (lf 137451705696443) (lf 137451705696443)) (lf 1777825) (lf 3227987)) (node (node (lf 1302559) (lf 9298140900131284402234) (lf 1302559) (lf 1302559)) (node (lf 13691846853) (lf 129752439291926) (lf 13691846853) (lf 13691846853)) (lf 140203907735759) (lf 3359103)) (node (node (lf 1417261) (lf 141297176494100) (lf 1417261) (lf 1417261)) (node (lf 14631485651) (lf 137452107808836) (lf 14631485651) (lf 14631485651)) (lf 67627146502203) (lf 7600770210677578252312)) (node (node (lf 101716973740181) (lf 8559955857719852957704) (lf 101716973740181) (lf 101716973740181)) (lf 1794139) (lf 3522833) (lf 7822320292945868685340))) (node (node (node (lf 117110136316053) (lf 7600842279266732589100) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992669) (lf 1044926379994693646) (lf 12684992669) (lf 12684992669)) (lf 1621361844068098120) (lf 3473761)) (node (node (lf 1319069) (lf 9372081006510169096264) (lf 1319069) (lf 1319069)) (node (lf 8560262142083443753096) (lf 16375513114) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68727597867093) (lf 7379400270195359711248)) (node (node (lf 25841409253391) (lf 17248321572) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319253) (lf 137454926381166) (lf 134704470319253) (lf 134704470319253)) (lf 139105067245805) (lf 9297978751853001097240)) (node (node (lf 1499191) (lf 7231871349203642138632) (lf 1499191) (lf 1499191)) (lf 6241820701) (lf 3440925) (lf 9372026939125384740892)))) (node (node (node (node (lf 40134926016521) (lf 7600959365160463040542) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655849) (lf 114700) (lf 3825655849) (lf 3825655849)) (lf 6375989279) (lf 3326251)) (node (node (lf 117659959279767) (lf 8855337970971087274030) (lf 117659959279767) (lf 117659959279767)) (node (lf 9371806279240076607646) (lf 6124994653782087483412) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 68727060930667) (lf 3441009)) (node (node (lf 1384489) (lf 9372081032898448162936) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 127554489745446) (lf 16040845519) (lf 16040845519)) (lf 17114800375) (lf 9297942718657935556624)) (node (node (lf 11879702701) (lf 1157552660737228868) (lf 11879702701) (lf 11879702701)) (lf 135804116164759) (lf 140204578693311) (lf 9372026936926361485336))) (node (node (node (lf 1207006484530167821) (lf 8855256902879259574312) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16711622825) (lf 15838576652) (lf 16711622825) (lf 16711622825)) (lf 663585) (lf 3522881)) (node (node (lf 50031738740763) (lf 9372026952319524274228) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515681) (lf 129752305074196) (lf 1515681) (lf 1515681)) (lf 1135039063399170220) (lf 3506553)) (node (node (lf 128104984289417) (lf 141298250317836) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027432081) (lf 107764085456946) (lf 14027432081) (lf 14027432081)) (lf 9445854497302006923448) (lf 9372026932528314974224)) (node (node (lf 102266796671155) (lf 675614712372772872) (lf 102266796671155) (lf 102266796671155)) (lf 5973286937) (lf 3416479) (lf 7600842270470639566876))) (node (node (node (lf 114910844559497) (lf 9371873823335123632168) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094124061) (lf 91262015455246) (lf 4094124061) (lf 4094124061)) (lf 1958121) (lf 3375445)) (node (node (lf 86441664234464075638292494) (lf 9372080998813587701818) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 57729259970569) (lf 9224416954439885979670) (lf 57729259970569) (lf 57729259970569)) (lf 1144046262788145326) (lf 3539327)) (node (node (lf 59926403915789) (lf 10805755926) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 135254024044626) (lf 64327135158293) (lf 64327135158293)) (lf 139654890217690) (lf 6715371531134182948888)) (node (node (lf 134702322573477) (lf 82472499068936) (lf 134702322573477) (lf 134702322573477)) (lf 14832853203) (lf 3293461) (lf 7822338307344378200092))) (node (node (node (lf 116560313385109) (lf 9371729710346070769708) (lf 116560313385109) (lf 116560313385109)) (node (lf 4228341807) (lf 129749620178958) (lf 4228341807) (lf 4228341807)) (lf 16712081641) (lf 3162467)) (node (node (lf 1315079681447624741) (lf 9372062994310682837068) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1794255) (lf 91270471270436) (lf 1794255) (lf 1794255)) (lf 1675405039931916340) (lf 9371648630159615164432)) (node (node (lf 61026049777679) (lf 11140382753) (lf 61026049777679) (lf 61026049777679)) (lf 134705007206597) (lf 139104664527037) (lf 7822320290746845429784)) (node (node (lf 93694038668630720082395158) (lf 1125974681820938248) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832853205) (lf 3522847) (lf 7379454321087469649950)))) (node (node (node (node (lf 110512261177481) (lf 8855364983772758523934) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639541) (lf 135247849177100) (lf 8120639541) (lf 8120639541)) (lf 17114587355) (lf 3195187)) (node (node (lf 84628054252200188107194376) (lf 8855364992568851546158) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1056825) (lf 6125057704176870785044) (lf 1056825) (lf 1056825)) (lf 68726792233005) (lf 3178869)) (node (node (lf 57727112224777) (lf 1157516372826439688) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965263) (lf 135251071254566) (lf 7583965263) (lf 7583965263)) (lf 16577650871) (lf 7600959357463881646096)) (node (node (lf 11879686313) (lf 17248977012) (lf 11879686313) (lf 11879686313)) (lf 1108004270019068054) (lf 1056895) (lf 8855148809891132719132))) (node (node (node (lf 3154370575) (lf 7822257249148155150376) (lf 3154370575) (lf 3154370575)) (node (lf 67623924949035) (lf 16778215436) (lf 67623924949035) (lf 67623924949035)) (lf 1827025) (lf 3293509)) (node (node (lf 15944730714125) (lf 9298086854736732602422) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445588753034933305504) (lf 10066542614) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 62129856700463) (lf 3277179)) (node (node (lf 8560118005452542083208) (lf 141303082745868) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1728595) (lf 134152364916786) (lf 1728595) (lf 1728595)) (lf 69827377979483) (lf 7600761203478323494936)) (node (node (lf 1482805) (lf 9126920200) (lf 1482805) (lf 1482805)) (lf 16711885015) (lf 3547567) (lf 9371729701549977747484))) (node (node (node (lf 29139004497941) (lf 8855401018067335692328) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107741) (lf 137447140966414) (lf 8389107741) (lf 8389107741)) (lf 1958055) (lf 3490133)) (node (node (lf 122056529404054) (lf 9298086864632337252424) (lf 122056529404054) (lf 122056529404054)) (node (lf 114912455598217) (lf 11140382746) (lf 114912455598217) (lf 114912455598217)) (lf 111225898279995991730552880) (lf 6420151563962208682000)) (node (node (lf 130304812884133) (lf 17247322138) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311307530437) (lf 134155988795496) (lf 119311307530437) (lf 119311307530437)) (lf 139654822838458) (lf 8855193843688383250456)) (node (node (lf 103915996881045) (lf 747672307484540936) (lf 103915996881045) (lf 103915996881045)) (lf 138003676356819) (lf 3473689) (lf 8855364982673246896156))) (node (node (node (lf 30238650343447) (lf 9297996777246626889772) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243487) (lf 1125997771565187086) (lf 4228243487) (lf 4228243487)) (lf 15638012073) (lf 3309923)) (node (node (lf 99517413531813) (lf 9372026966613175435342) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551661581) (lf 8560172045895129923620) (lf 59928551661581) (lf 59928551661581)) (lf 138555110105300) (lf 6862945479326081286160)) (node (node (lf 130854635831471) (lf 1044926379994693665) (lf 130854635831471) (lf 130854635831471)) (lf 8117540287063797563540) (lf 9445872510601273245884) (lf 9371864807339775852568)) (node (node (lf 105015642841255) (lf 8560172030501967134728) (lf 105015642841255) (lf 105015642841255)) (lf 14832804045) (lf 3260709) (lf 9297915704756752678942))))) (node (node (node (node (node (lf 188431) (lf 8855220868584682405918) (lf 188431) (lf 188431)) (node (lf 105015642742935) (lf 134149546344456) (lf 105015642742935) (lf 105015642742935)) (lf 16980353181) (lf 3457321)) (node (node (lf 118208171548823) (lf 7600896323561772761134) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325179) (lf 15972810766) (lf 17114325179) (lf 17114325179)) (lf 7449976939) (lf 3178861)) (node (node (lf 1368103) (lf 9298239994716249522262) (lf 1368103) (lf 1368103)) (node (lf 14832738501) (lf 134151425392676) (lf 14832738501) (lf 14832738501)) (lf 2023543) (lf 8855193839290336739344)) (node (node (lf 3288719377) (lf 2105386) (lf 3288719377) (lf 3288719377)) (lf 1761367) (lf 115457138711704186097745982) (lf 8855392002071987912728))) (node (node (node (lf 109962438312073) (lf 9298239963929923944478) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416639145) (lf 11006148620) (lf 12416639145) (lf 12416639145)) (lf 17114587343) (lf 3391797)) (node (node (lf 6789122479188201341064) (lf 9371927869829187059758) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564849) (lf 8560036929110215540756) (lf 1564849) (lf 1564849)) (lf 139104396091597) (lf 3252619)) (node (node (lf 92919941079177) (lf 1157554855733985288) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965201) (lf 14093533226) (lf 7583965201) (lf 7583965201)) (lf 113643749955257345633878072) (lf 9371864802941729341456)) (node (node (lf 16174686353) (lf 1157559260491448428) (lf 16174686353) (lf 16174686353)) (lf 5973401673) (lf 2105593) (lf 7822176177757792567324))) (node (node (node (lf 26939175854093) (lf 9298059825442386935848) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001528610995) (lf 738672804676943886) (lf 138001528610995) (lf 138001528610995)) (lf 2105565) (lf 3490125)) (node (node (lf 990895282853224596) (lf 9372062982216054931510) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 178126521466949) (lf 107762206408726) (lf 178126521466949) (lf 178126521466949)) (lf 17114734831) (lf 3473789)) (node (node (lf 1342130966160048171) (lf 1318926) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 120410953392339) (lf 130855037943876) (lf 120410953392339) (lf 120410953392339)) (lf 69827243630683) (lf 6198817661073102192664)) (node (node (lf 93091568025198314593337380) (lf 6051198663690790535176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16711885001) (lf 3440913) (lf 7379535384781250838556))) (node (node (node (lf 1243039680132513813) (lf 9372080988917983051816) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685058221) (lf 882796790993436686) (lf 12685058221) (lf 12685058221)) (lf 66528037642281) (lf 3375457)) (node (node (lf 270361) (lf 9298239987019668127816) (lf 270361) (lf 270361)) (node (lf 1044953874766045380) (lf 15570108442) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 9445818464107210014896) (lf 8855121781696298680336)) (node (node (lf 1062952877965025444) (lf 141303619682330) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 121510330785941) (lf 137454792163436) (lf 121510330785941) (lf 121510330785941)) (lf 114852675792889672658288700) (lf 7379517368183718068248)) (node (node (lf 9002839869819446395028) (lf 90169080578056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8389369947) (lf 3293467) (lf 8855401011470265925660)))) (node (node (node (node (lf 4899086345) (lf 7600878300367170224158) (lf 4899086345) (lf 4899086345)) (node (lf 9076626847213796245654) (lf 9224443968341068857352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8523604055) (lf 3244331)) (node (node (lf 117658348617879) (lf 9371783754641110941742) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819226783) (lf 1044950569250865166) (lf 12819226783) (lf 12819226783)) (lf 7449960491) (lf 3285391)) (node (node (lf 3691372583) (lf 9372081016405773746266) (lf 3691372583) (lf 3691372583)) (node (lf 130306960629957) (lf 97867675353126) (lf 130306960629957) (lf 130306960629957)) (lf 1684415537923153974) (lf 7379481334988652527632)) (node (node (lf 3288670225) (lf 1157559256599134258) (lf 3288670225) (lf 3288670225)) (lf 135804250415255) (lf 140204578889919) (lf 9371909843336049639448))) (node (node (node (lf 42334217707533) (lf 7822203205952626606120) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622745) (lf 13153894412) (lf 12416622745) (lf 12416622745)) (lf 778329) (lf 3350935)) (node (node (lf 32437673631771) (lf 9371765743541136310324) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548465) (lf 107762072190996) (lf 1548465) (lf 1548465)) (lf 138554573168812) (lf 3424633)) (node (node (lf 101716168319113) (lf 141297310679052) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448465) (lf 16375513130) (lf 14027448465) (lf 14027448465)) (lf 9445854497302812360920) (lf 8855391997673941401616)) (node (node (lf 168229171789875) (lf 675614712372756488) (lf 168229171789875) (lf 168229171789875)) (lf 8120901717) (lf 3285391) (lf 6862963500321660567580))) (node (node (node (lf 44531361882121) (lf 7896134297435675148328) (lf 44531361882121) (lf 44531361882121)) (node (lf 137451571470514) (lf 882787994900283406) (lf 137451571470514) (lf 137451571470514)) (lf 2105553) (lf 3277139)) (node (node (lf 17044242358287) (lf 9371927876426256826426) (lf 17044242358287) (lf 17044242358287)) (node (lf 14228717765) (lf 130851950936086) (lf 14228717765) (lf 14228717765)) (lf 17114718415) (lf 3383707)) (node (node (lf 24741897609229) (lf 1157552657516003348) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 9224480030123436720196) (lf 1744981) (lf 1744981)) (lf 13946297033705294348346) (lf 9297870665461944008728)) (node (node (lf 103915996995749) (lf 675614712641273864) (lf 103915996995749) (lf 103915996995749)) (lf 67626072694811) (lf 3178773) (lf 7896107269240841109532))) (node (node (node (lf 117110136348821) (lf 8043564137036567134252) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091053) (lf 1071947978161569806) (lf 16980091053) (lf 16980091053)) (lf 1621361844068098088) (lf 3490145)) (node (node (lf 1319065) (lf 9298113888429124780108) (lf 1319065) (lf 1319065)) (node (lf 14698537165) (lf 16509747226) (lf 14698537165) (lf 14698537165)) (lf 68727597867061) (lf 7822122127965194256400)) (node (node (lf 61026049810471) (lf 1157554857613033508) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771141) (lf 135256305746036) (lf 134704738771141) (lf 134704738771141)) (lf 139105067245757) (lf 9371765728147973521432)) (node (node (lf 30239992635415) (lf 91268592222216) (lf 30239992635415) (lf 30239992635415)) (lf 8389369933) (lf 3490077) (lf 9372080982320913285148)))) (node (node (node (node (lf 40134926082057) (lf 7822320294045380313118) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825655833) (lf 115454223958028) (lf 3825655833) (lf 3825655833)) (lf 8523603999) (lf 3391789)) (node (node (lf 1253401) (lf 9298059828740921819182) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 675621310784782356) (lf 516153) (lf 516153)) (lf 68727060930637) (lf 3457393)) (node (node (lf 22542605918217) (lf 141296371073032) (lf 22542605918217) (lf 22542605918217)) (node (lf 130856783577295) (lf 129753513033766) (lf 130856783577295) (lf 130856783577295)) (lf 16712130775) (lf 9150404794865009737744)) (node (node (lf 11879702697) (lf 1157554859760517188) (lf 11879702697) (lf 11879702697)) (lf 135804653068439) (lf 9445881521099734106334) (lf 6715326497336932417564))) (node (node (node (lf 25840603766799) (lf 9297978760649094119464) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622809) (lf 15972810764) (lf 16711622809) (lf 16711622809)) (lf 106390194915959185433296928) (lf 3178821)) (node (node (lf 1270046982769180699) (lf 7896107283534492270646) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 2105529) (lf 134150351650836) (lf 2105529) (lf 2105529)) (lf 1957999) (lf 3187075)) (node (node (lf 6789194545579406164104) (lf 141298384551948) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948553) (lf 127555295051826) (lf 16174948553) (lf 16174948553)) (lf 9445854496202495295672) (lf 5829873772398985314328)) (node (node (lf 12215287987) (lf 738665108095483912) (lf 12215287987) (lf 12215287987)) (lf 8120901657) (lf 3449251) (lf 7822203199355556839452))) (node (node (node (lf 114361021759633) (lf 8855392010868080934952) (lf 114361021759633) (lf 114361021759633)) (node (lf 8389107771) (lf 2818785294) (lf 8389107771) (lf 8389107771)) (lf 2023657) (lf 3391829)) (node (node (lf 86441664369572614550765582) (lf 9371864833728054919240) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12101532535098593320968) (lf 9224443976037650251798) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1974385) (lf 5756068777307456864272)) (node (node (lf 90671650296583557193433100) (lf 1157559254720086038) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 64327135043605) (lf 137453047332946) (lf 64327135043605) (lf 64327135043605)) (lf 139654890217658) (lf 6862945483724127797272)) (node (node (lf 134702322573461) (lf 8559964864919107715080) (lf 134702322573461) (lf 134702322573461)) (lf 138003542139091) (lf 3326229) (lf 9298077833243826683932))) (node (node (node (lf 116560313417877) (lf 9371765739143089799212) (lf 116560313417877) (lf 116560313417877)) (node (lf 4228309039) (lf 134148203560974) (lf 4228309039) (lf 4228309039)) (lf 16175145161) (lf 3195235)) (node (node (lf 160531650773029) (lf 9372081008709192351820) (lf 160531650773029) (lf 160531650773029)) (node (lf 14631420108) (lf 11006197796) (lf 14631420108) (lf 14631420108)) (lf 1675407238955171892) (lf 6198817656675055681552)) (node (node (lf 61027123585039) (lf 11141390374) (lf 61027123585039) (lf 61027123585039)) (lf 121510330671253) (lf 9445872513900345131196) (lf 7896107267041817853976)) (node (node (lf 101717107957927) (lf 97865662087176) (lf 101717107957927) (lf 101717107957927)) (lf 14832853197) (lf 3178789) (lf 7822176178857304195102)))) (node (node (node (node (lf 110512261243017) (lf 9371873817837565493278) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825541145) (lf 747680004065902604) (lf 3825541145) (lf 3825541145)) (lf 14967070879) (lf 3227955)) (node (node (lf 84122774184073) (lf 9298086850338686091310) (lf 84122774184073) (lf 84122774184073)) (node (lf 1056817) (lf 90169885884436) (lf 1056817) (lf 1056817)) (lf 13429788193594314408012) (lf 3277173)) (node (node (lf 89464347826477860678582280) (lf 10805641224) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436465169) (lf 137450094542886) (lf 5436465169) (lf 5436465169)) (lf 2039929) (lf 7822320286348798918672)) (node (node (lf 11879686289) (lf 1157559258746617938) (lf 11879686289) (lf 11879686289)) (lf 1108007568621101206) (lf 1056893) (lf 9297870667660967264284))) (node (node (node (lf 5301854223) (lf 7600959370658021179432) (lf 5301854223) (lf 5301854223)) (node (lf 67623924949019) (lf 675621309442588686) (lf 67623924949019) (lf 67623924949019)) (lf 2105567) (lf 3342661)) (node (node (lf 85837127663781805736280084) (lf 8855392018564662329398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 1071939182068449302) (lf 1613893) (lf 1613893)) (lf 69826438094895) (lf 3375485)) (node (node (lf 8560118009301034123400) (lf 141303216979980) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 50033618231379) (lf 137450899849266) (lf 50033618231379) (lf 50033618231379)) (lf 69827377979451) (lf 7822122132363240767512)) (node (node (lf 29140480991253) (lf 1044909887320080392) (lf 29140480991253) (lf 29140480991253)) (lf 14564384921) (lf 3383707) (lf 7896026204447548293148))) (node (node (node (lf 46731190542357) (lf 9298122875837170237480) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107381) (lf 11006148622) (lf 12685107381) (lf 12685107381)) (lf 2023591) (lf 3539285)) (node (node (lf 999903581619609750) (lf 7896161336625625464904) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 128107668906181) (lf 344090) (lf 128107668906181) (lf 128107668906181)) (lf 111225898279994892218925104) (lf 7379382255796850196496)) (node (node (lf 103365905588388) (lf 141299189956634) (lf 103365905588388) (lf 103365905588388)) (node (lf 134704738771155) (lf 137454523727976) (lf 134704738771155) (lf 134704738771155)) (lf 2072701) (lf 9297915701458217795608)) (node (node (lf 134702859460773) (lf 882780298318921736) (lf 134702859460773) (lf 134702859460773)) (lf 16846151899) (lf 3490073) (lf 9298086840443081441308))) (node (node (node (lf 47830836387863) (lf 9371864818334892130348) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 13153894414) (lf 8523341855) (lf 8523341855)) (lf 136905372803273) (lf 3342691)) (node (node (lf 98967590600869) (lf 8855401042256591503444) (lf 98967590600869) (lf 98967590600869)) (node (lf 12249052440094493409292) (lf 115459727441956) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 138555110105268) (lf 7379454313390888255504)) (node (node (lf 1071961176731410598) (lf 1157554857747251238) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 9003002018649834406036) (lf 2089087) (lf 7822347312344609701912)) (node (node (lf 105015642841239) (lf 115457848393736) (lf 105015642841239) (lf 105015642841239)) (lf 16980353237) (lf 3309861) (lf 6420241643651337650206))))))
set_option maxRecDepth 524288 in
private def p19153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169446484ed06f613f4494437b8b46169c46388c3075e169446484ed0b36149c35985b90c0e16a4462837d092e22ec24c887700d2113c22382b905620dec188816705c603cc4d181210a0a03f441c437d80d2266a1bdc191032620e400e871a81eb01a42d185a9118a169446482c91176125c49382e3134101a62d185a7118e16a42d2844b088e12b407a8069075e0ecc1db88c311721dbc164837b06fa01b427f406981ea16a42d284ad0b46169c46388c90896111c03484eb09da230c184837a80d32dd424985a30b4e231c2d488c50b4a23242cd844f05760ae403487c507e60974323856b0536088411186c110721dbc2da869309be0c8c19388b90e36007c02c40698d86016c2d48b750926168c2d388c7118a166c4c485270d5a1abc35a85b50b6e16ec36086950bbe01a43b780e7013a0034600871b00d7064c19384de80d316942d188c90b3601ac03488c3115e0fac4cac2590ad52626111821d0ede01a445746c381ea168c22382bb05621b0c5fa8b750926168c2d388c70b5223142d288c90b36112c15d82b707e609742b586470d820a6c11082230b6a20e43b78693015a137c00f832311711b0e2d185a7118e1694464844b088e13ac276837f1185191e12e83f30a4e15ac35685dd8d861b0207ac0f501e6262207ac6470bba016c2d185a9118a03d441c81910b4e231c1108b750926166c22582bb056e2f142938431076e137c3b78695015a16dc00686050241191e2ee805b0b52169425685a30b4e231c464844b088e13ac27688c306120e122eec5a30b4e231c07a883904420cf42d28b751192166c22582bb056e191c4618995178a2ff429384ef115e17745ff8c010e3600443b7806d0159300622782bb057201625ffc919124a0dac5d545dd8b4616a446281910b4e231c1108b750926166c00681210c0a181c2db85b90d2a177426f843506460c9c04e88b90e36006c3b74bfd8b3616942d188c90b4e231c5ba833d01ea20e41108647132a230c2d488c5032212b4249844f089610c41d984df11721a5416485b70c0a048400682e8978b168c2d488c50322169c463822116ea124c2cd844f05760ae435786b30b6e16e434a860709be0484193800d00b21c6a323c4ed075e0fac29383590c8e1ab24cac0f50b52169425682f9095e05345ba85a30b4e231c46488c3178a253c1b6836b134626542778bcf8b620b1a5e2c5a31186169c46382f90b4a23242d48459090a0b4c1648bc5037a13bc27f895913012f1631e895912e525b62298bc50ce918f616085b18c7e2f2407d40f58b52169425682f9095e05342d38115179e13f427f834f06d206f407e896d01ea17fc2d8863d058e264a5fdc5ff17e3199431e4bcf8b462fec5f846018c022f3c1634bfb8b46169c46385a517f623225f8cbf1115d2fee277899c97e316a42d2890f095d2dd62d185a9118a169c4638465117216945f884ad16ea0b245fb4bf98d621b125fbc5a50b4623242d388c7118613b44ce4b758b4616a446285a7118e119445c846316e917862de85e097eb032c3e24bf18b4616a446285a7118e119445c8463089e112c5f882e697e703f409c4bf18b52169425685a3118a169c463846511720b2427e4bef83c213fa5f6c0b30a8a25a25f5c4530c6e2fa635b8674931316942d482b90562057c257496f931224f40a7896e97cf2e143264be58b5216942564be38b46109c2284be187f603225efc28501c12f76155843f01c11d2601d80390e912f6e0ca816287830f041bf4b7d87820b42448c3f507ee0b423b1c74d006e1d8a40ac45316fa051a401c815007600e44014815902a00dc4484bd9826e11640a046738b7a19ca337c0ed080a0322323c6c30cad18662dd866f086d05661f7849d02b20c0430c86710c8d1b3636786cc97af1b0c3134bd5817619342f1c6a70bc52f4e12381fd03692f4612381fd037524d62418536926724d449982bc921f067413380fd02bd18a606081c90bda1ac431448d584ce067415e40a781de029a06dc0eb01b5233e1408248919b076444cc1250205184634786108d0f0f14055c0ef015519de141824c8c5b03ac14280da8c2b1b3c31645898b3a1622305c60b0a9b1adc343449f8b561a1c24f454983c204122a3c67708a5150e2d485a50b4622b44558497113114ee2d285a30a76150c2a4854d121d14ee2d285a30a76233c2a088d48a77151c29d88cc8b6716cc30a4bcf8b6618fa5e6c1c101f52f2e1a88bb8979316cc3004bc7891e2e1a5e2c5ab0bee03ea5e1c0fb17832e743054bbf86860b1c324cb8f0c91173e35b85ce977b06bc5d78342977719943284bb988a60d0c33d8bb78d1e193a5dac16f028d2ece18484ac97630d140d88baf8ca219943114bad83e22e4e2298b9303612eae2d485a7089e112c1748484975302f40334959801225220f7c1ef12b12e9e1b484fc974b07c40d84ba38cf6114a5d0c1c1172e2e7e07d861b173b1adc2fb4b9b972e2e665c98452972f07040d74b9588a606bc5c9c67b17231a3c3104b8d96fe0522439c5a90b4a2e344394b77891e2dda5c7c6b70c6d2e362d485a509361274454487390e6125c4384b8b817a00d25c4c60f02912e1e2298b7d02952e16353860e970716b45c0c67908a52dde5bb8b7f88a62df630786a70cf12dee0b78b79891e052a5bbc16f02952dd6227844b05cd) (ReplayFast.packedGroup 6 0x2454284890a8933126c442447d8b52168c23e44958b52169c24285a312221e5443288e908d6005c49241ef932207bc4c1447d892e1274441413785720adc09b437b86f22502160c2e305990966163817f97f603e2037c06f17ca16a42d188f30b4a23dc15882b902ce21fc24c896e82ef16f42e6413788b204da090c5ad1711031e072862880df03cc2d385a311ea169447b85a911e6113c225844705760ac4037846308ca119c46b884b003a1c9c06380e9024203f4458825902ee032c3ec82eb043a003400f877d076e017404e81c917ae17620bbc5a70b4623d410e85a511ee09642d488f308ce212c23288d700b6072431385b50bb205dc006801f0efa0edc04e417788c60dea090c0c70b46169c47a85a911e601bc23288d708ce212c00e872717ca169447b844705760ac443f8499127a269c01587d90a92032a063c5a30b4e23d42d488f300de119446b8467109600743938be50b4a23dc22382bb056213bc27688b111e203f443f818d018e1f6200ec44f05760ae400e805880df2f942d385a311ea169447b85a911e6111c15d82b108fa22c40bb812101fa21dc43f87d90932032c4d3806f09da23c2090c1770e3611642d1847d11622f942d388f50b4a23dc2d488f3089e112c22382bb05720adc425848505a6115c09084ed11e205fc1c282e300b202b4393877d0022256448e417f856e0aac0e9820b00d205fc160897f03e226a2160c4ed092a114c33a867b0b5616bc31b82c112b225cc4c1836b0c9e25ea0bfc95912e1048638d85a90b4e11542d188f510960884242817708b211f445880f3107204840e9898e82ef1c6c22c85a308fa22c407985a711ea16a422382bb056213ac0f080cb0fb221dc425848508aa0884090c5a30b4a23dc15884470576032c3ec825d07e6039422582b70c0e1c9c090800d002202b43be41218b52168c47983270322169447b859b05720aac09086030c0a16d42db86c10b8e18cc34a856b00a20a8426e817702fe150a303c5a90b4623cc0c885a711ea166c22782bb05720164006801b02421df430383b70b721acc29348778b4611f4458871b17ca169447b85a911e6113c15d82b901fa04cc43f8059031a1c9a3e2c7c512fd11f62d385a5037a13fc2d185a511ee169c47a821d04b213bc0de871b01e6166c43b81c70c4e16d435685270766235c23e810290ef1c6c2d385a311ea169447b84ef107306a415b82ab08b2115c4c089ad0f8b082c0f880688e370ac45f282b90b4616a447985a511ee268424c816310fd193e310864f035a14241a046c397d60b1a34bc67508a519065fd80f686fb16e434b425b889e0aec15c825b01fa015c012425b85720ac40b3418d893200ac49e40f58b4e169427f40698b52169c2d285a30b36112c22388c9118a231c07a88b906460ecc232837d04b61b0c3b780e7044601a443b818d0932137c34a85b70bb6190438d809d05b20afc02d83848c1316f4304471b8b461b0c3b780f5117200340098c010e351b0e361806980d20ae415881628d87096c1be85a30b5223142d388c701ea22e423280690b4a232422582bb056e0ac443b84991342269c27788af00da07ac05686478266040212dc37d0b4616a446285a7118e03d445c846506461694464859b088e0aec15884eb09fe191c43b818d0932096c26f86930b6a1b042b583f30f8a031e03780c68c8f1b0c2d385a50b5203d427f848500d20ae415886468d87168c2d488c50b4e231c07a88b908ca01a42d288c9089e111c4d0849711760c441be83790b4616a446285a7118e03d445c8465129e111c15d82b11276032c3e286af817a25821bec5a30b4e231c2d288c9118613b44a0899c81eb168c35788bb01ea003422782bb057201641be871a8d6b112c22782e88d5f03d4006844f08961abc35a82c917560bb235ac5a30b5223142d388c70d5e20e4233822101ea003403485a51192166c227844b088e0aec15b88c309da0ebc1f585270d5a16d432b8c010e3600443b780ad00b60d6c15f83108d5f03d400680690b46169c2d2844f0896111c15d82b9056e0ac435786b5134e24a423182ed02820b24461850503c21b0c4a849418b4e169427e492980d21abc23e89a08d6b01a42d185a7118e1694464844f088e13b446182c906211abe034844f088e0c442d185a511921abc07a800d0b4e231c2cd844b088e0aec15b82b1057e0b2446184ed075e0fac35a84630a4e1ab42da865706b6016c361c0ad0ede017c5fa46b581ea00341bdc44f08960baa07ac0690b46169c46385a9118a1694464844f08960ae415b80f508c6119c41c837b124e0bb40a08499092e21dc45d80fd059222bc28284ef12510dee2d185a9118a169c46380f508ce20e400e871b06f622ec1bec5a30b5223142d288c9092e01a422382bb056224f401686b486f7168c2d488c50b4e231c07a84671072007438d8069089e111c15d82b106220b241bd837d10ee00ac35ac0c90f890df62d185a9118a169c4638467107201a42d282b90562059c5fb80fd0a090dee2d285a31192169c46388c309da01a42d488c505720ac449e894109321414323887681eb01a42d185a9118a1694464844f088e0df424b88bb0d5e0dec07a83108d5f168c2d488c50b4a232424c887700d2169c46382b90562088410e8839115e191e07e816686f7168c2d388c71186)) (q (ReplayFast.packedGroup 6 0x113c15d82b900b21cd4024890500a613ac27788b5009616ac015888301fa011c474849500da0132023c5a30b5200642da8049008e2412025c5a90b460124482844f05720aec02c87350c8a17ac2d2891307e6112c22382b700b6012c05683850f2a0afc164806f005a0c84042830080a716a42d180190b6a012448286c10bd61694489825d07e6166c2b3856b0926014c023804a810b11f448b80fd00222192025c5a30b520aec15b844b00b602b43ca805d116a113c15c80590e6a23a424a804b01fa00ac44140538a72168c2d4844f05720aec02c87350b4a244c12e83f301ca111c21f85ab017e00b40378311059223a4026837906d60f8c4cf83cf121901362d185a9089e0ae415d80590e6a112c15b80ad1232004c3ca40498b4616a422782b90576016439a86c10cae17ac2d2891304ba0fcc07285a71222166c22384ed075e15ac24980490b560d6c01682bf062201ba024c5a90b46112c15d82b700b6017c024404b8b4616a422782b90576016439a85a5122609741f980e508960adc060891700b6004c024c0ad0f29011e2d185a9089e0ae415d80590e6a00642da86450b4a244c1f986b5057e0b24037802d06420bfa00cc5a50b4616a4489825d01ca169c488859b089e112c22382bb057217643568047116a00643ca83b70446026c04c800d00b6017c02c89050e6a0044009886511d2012c07980fd110600ac02682ed00920e12026c18b057e0b24037832102b1012e2cd82b9056e0ac40f58141009313ac23185268033168c2d48047116a169c2d2844b05760adc00c80a90c6e01b427e895680331ab42d185a70b5224442cd844f05760ae402989090752012439a80590a12027c00c801b10ca1214110893b129e149405e80d48093168c2d385a91222014c48483a90cd217cc2d2891307e603942cd804b052e088410c886500d202ac042809f1052104421b80d7009a012448b404b8b4616a402388b500a6242431880e50b4a168c2d4891304ba166c02582a10cd2168c2d385a912220ea42d2891307e603942cd80c71052104421b8321063e01bc17888fc818f16a42d1843f05760214034827317be2342055c2bb056e112c05685a30b4e16a448883a90cd2169448983f301ca166c00f88e9064a10dc2088bdd1051014e2d185a90c621694489825d01ca169c488859b010e02244148069043209e415085a30b52011c45a844f05760ae407a804b8b52168c0c7818b10ca243c44140478c6217cc2ec85a50b4616a4489825d01ca169c488859b089e0aec15c84ef043a19ec3ca8053085e0ea41d9890911d202ac0438089105201a413c82a100ae1cd4023804a8157112c15d82b70d6602a2023c5a90b46112c15b8299031e011c43280d7003e20a404380aa8097168c2d485a71222014c1d988e90752242421785d90cf61e5410e86310be61694489825d01ca166c4978087011220a403482790542035c0c7804b10ca007c48b40538b4616a42d389110bb219ec3ca821d0b4a244c27781bd0d5a1714072859b08960aec15b8527018e016c056800d01a6142439a8695030e014a34ac3210d29061e2d485a305720ac4155818b030e220c455815f03de05e2284c01900361192069c2bb056e168c2d485a71222176433d87950896031c02d80a9043a169448984ef0b361ab429186310be60974072844f057202f406a8909010e0224414806904f2034c150804701e9035633485f30b4a168c2d4891307e603942d389110b36113c15d82b90a1201a40428829082210dc06a804901eb015c39a40c78b46169c2d48911043a169448984ef0b361ab429385d90cf61e540de80c701ea254a063c0c70b4a168c2d489130b4e244427786a50d67255c30e81368d4b168c2d4844f05760ae404f80590e6a00b434ac61d00dd031e23185a30b4e16a4488821d0b4a244c277825d07e60ae415b892d125e031c04f80f3122e050408e88648cf7087407283b700ba0262333c5a70b4a2e9a2edc6b10bb519762d485a305720aac0b681791155171e2ed86b10b8d193e2dd865c8c6f16942d185a91226169c48884ed09de241403688b48c571b3c315462987c614e42b3461d8b52168c227844705760ae415882f305e2243402b80c917ba23f439a87ed105200e405889448c0f124c18845df8ce2177a2f8c18909bd172604480aa8b570974060446789de2652232c5a90b46119c23285aa88cf16a42d1846711d116e624c86668b5f176c358866a8a8716e42e4449d8d22126636785f086f72fe432c42e98c3a096e35c86a4826f04dc4a041ef824e040a09bc37b089e112c12d82e708ae180c1bd813708b20db403785a90b4a112c21f82b705560e641058069092e07bc17484ad0b5d125e04f809085d316a42d385a30939096e037837b026e2f9407a825b08fa266a09bc06f0b52169409b8993093212b4225844f05d2125c09b85a70b4a0ae415b854317de050224cc92105aa266209bc44b089e0ba42d485a70b4a12145f78136892f16a42d285a311da125c474447d8b5216942d1847d0932244a301c5a70b4a075c27f45cd97f60b122d7c98d13520adc15587c48b5b016439a4543889e112c17685a90b4e168c2a189a1122223a42d5c46b10c9150e227844b05da169c2d189a1132e249c16a88eb08cf119c424449d893a125c4888509121112762d385a50b46) (ReplayFast.packedGroup 6 0x16942578317088e0ac415d80c90572113c02b82ab049a2f740be85a90b4a0214179821902e6006401780b50e221ed444381430056250a10cc44705620aec06489650442092c3d78801016221ea042c44705620aec06482b9089e015c155824d17ba05f42d485a5003602140c6c173016a086444e889f0e2206343da421989721c4c01c8806816b21c425c886c810b111c15882bb0192088449f824b10f21ebc016870a809716a42d282b90562012c1788084809702d415882ab049a0aec5ee82b9003a05f44c385a5088e032410c802f04e6006410e889f1136012c44342738b4a26ac1108272803300bc2d480190972229210cc0b5029a0ac4155824d003a25244c381731356088429d8b8c816b16a42d282b905620bcc042401d9292261c22e85a90b4a086417884ad09a60bd42d1855505720ac40b182ab049a0aec2278057088e032400d801d001224dc0a9897e803b0aec5ee801d02da21ac43787ff10d221cc05a8962803b16944c2801d12b50a5e0b688148287050c29f889e809714fc025401d8482007429e887c84e7222429e888c849724fc0a989a48447049c080401d90f614fc4404019803a12fc25e8018803b16a401784b911161ee42a5801c8443259412089aa843b16a42d1881f103a12ec40242198b52168c15c82ab09aa11740bc41c981ca017c10f809c838f16840c8846909bd063e0cf8056831710742cc4187814601d20b3c1ff03760a14046415986620fdc22841578b4213720a0c33900ad04de27d83ff0af1032e07680ca81fb067c0b140f584ba15a206ac42b0526115c2cc40ab811208a405540d3886e16e406b40d189560b42063c1c1038a2ab2060c36d069502be21b85af013102ae1df80a8810b12b40b1406f8c820b12034c69900bb19c42e5405386f20b3a027c3f304ba15ac05f804d8d9219c42f7404b816a25a2024c5bd0be9006e2d485a500de12d423e801a805f168c01787bc808f09040a4402f8b4a168c45688a717da223a00ec0b312d1006e2d182b9056224f40b1801b0dea00c4386401b805a00bc3d840198562111c15d85a30b52006406487ec8033006403d85a90b4a168c21f82bb0556037c414801b121a02c42058931003a1e5403e8069008e017445a80490aaa25a2024c5a50b4616a448982b1055614e42a288d10366092a023c5a30b4e16a44888223076e1694489825d07e603942cd844f05760ae405f85eb0b6a1764334809d086e003402785ac803b168c2d482ab087e006403d82bb01be20a420580b10b4a244c12e83f301ca112c15b82b10152016c31b80bf12ce17a42df866107a614e42a288d10c06092a00dc01900f616942d185a9122609741f980e50b36113c225844705760adc00d801d0f2a02a402d8637017e259c2f781370b761b242b580470c0d007600d85a30b520aac21f801900f60aec06f88290b4a244c2d38911088e01fc03e890900d2012400e8905068e155c1f1401d84460edc12e83f301ca169c2d2859b056e0aac1a784ed00be259c05f894d0a0a075c2f5801d0419012600c85a30b520aac21f807b0576037c414807d00fe169c48883b700360f342d2891304ba0fcc072823900922414276805f12ce02fc4a6850503ae17b44af85b7176219641ac401b8b4616a4155843f003201ec15d80df10520ac406880af11a2012c482804d0f2a017c00d404d8b52168c0258905055610fc00c807b0576037c41480af11a2034422582b7056202a402d801b803614e4126404b8b4616a400c807b0576112c15b80490f2a02a42d185a9055610fc00c807b0576037c41480490f2a033c31b82f3026e252a024c5a30b520aac21f801900f60aec06f8829089601fc03e890900d20d1c28e839a803b16d428386ad0a45006e2d285a30b52244c12e83f301ca169c488859b089e0aec15c84ed075e159c36086c50d9216d42db85bb0bb219a432c85ef086e0d6c2d582fb00de0bbc47e831f06361cd44748059003a006c00688650f2a088404e404784ba0fcc2cd8447087e13ac33386288033168c2d482b90562011c00c815f110500662d285a30b52244c1f980e5003216d42f582b7008e166c2d389110d8201242498467116a0ac412e856b09d607ac02d85ab089e0aec15c802b01e9012602385a90b460ae415b82b10556059c4418049009624cc0a88938809701242d185a905620ae402381671106054c0aa896a8093168c2d482b10572011c0b3896f1105011e2d285a9008e187425640478092011c00c85b50cae16942d185a912260fcc2d38911089e111c15c82b100960c4415f82c9120a13b41d7835b00be1e5400f81630201012e03782b905620134025893c809b16a42d1844f05760ae401680f48097058c23e404981e600642da86c10c4e16942d185a9122609741f985a71222166c024804d009622d4277821d0ace071c0d485390b4616a415882ab0496234411f823d12b901362d485a30b4e244423284850d5e24ea025c04701e600642da86170b4616a407e8127110616942d185a91226097422782bb0572015c39a802b031624dc0ab865d1255012602380f3003216d431385eb0b4a168c2d4891304ba0fcc07285a71222113c15d82b90b56012c45a80f50b52168c022802b0092220a025c4ef043a0722024c0fd0049011e00c85b50bd616942d185a912260fcc07285a71222))) (q (q (ReplayFast.packedGroup 6 0x840a085ea8f8b0a4c21580e08f7b066402b47b5878e0f0c167415988320562147c425051d1ec604b8060880b101406546b786861adc2df47af825e040a3cdc3b9073d1e5e21280e08f2b0cdc225477d84d61c423b1c1270e93040413381028e730ef420547358256044a393c3e1069905661dd81588e37089c38d408b8516022c21280de8e370674130824e8d5303ac07786a8826f09ac253813705a11c4e25784b104d6100c1904711896612bc199844a8e1b109406e470b87721084128467d892219f237ac3bd076d1b3e1ca83488a7708d429d46c18916051a35ec26f09560d1a35dc3cb046e02b22f8c3cb0151132e23b84cb089514f6212844e87fb0f841a5419587ee0ff41a5401980320652228c0190be1056600c8158857b006429e425180321142127c019057907a612782a304a1079e0f482ad03cd021611e80848d732fc435046b797761a8235ac2f909491ace11e8b9482ff05fc162453586aa2ee213fc27f0a691ac63cd807d0e811abe3cb807f0e7116f61c485bc85eb095c17a46ad8ff2213c01c87048d53080404646a7973a03e2286c35105890aae155850c8d4b2e440d6469f88d203da34ec173170d1a5625a85468afb07cc2be45eb824e009a286c5810a1912962f584a48d1f125434b468d838a03e22d7c14d0b5d1a2e24684528d13123c0a345b18b620b0a341c3870af11a062ee84648cff2fac162467d847a2e4a287c50f05570aac5d1467b973206b233cc23d09222eb2233c547096a11ca21bc16f102902d605a8874856f053c15b422b84560eda14dc0e9086e119c2a185db00a20a6c04e4675818a032413480748ce7100413180c8851f0a3c070467189b217ac251466d8a4211ba335c00500162752334c101020605340de85f6859308ec1644667877e02b2332c00713b1198601d80508cbb120c280465982a62e3232bc387069e0d22328c2d1069e13da322c19d02c5190e12f82488c8307cc0d8419584ce065415e463f88ba2c4a31bc52108e518d60f881ac8c6714842794631800226c2317c3511551073e0e785ba8c53040c08081bd029a06b415d81468c4f027c03a462580162b3a310c00513c118760ea81b68c2f00044f74131826207640814611866a063a307c3870681181e2ad8557051a062a302c55d0aaa099421f460384d610fa090c1210bf517de0a48213857606ba107c213054a083a2fac23b17490d9e1b3834a8be70be416845f187ae0f7422845ef86c60d2a2f6c55b087e0a8c1e945eb8a9a1a5a2f4c36905a115fe0008a5e8a2715fc28945e785c60b3a2f2c4ef0c7d17662af857f0ab1175e08b80f68bab05cc0a342c983e20b222b4c5690d55174e0048a5e8b97027c01345c585a60d3c16745c382a203ea24dc14d09360454080449b85f2126c16682d308e1170616a89e08b7f148427a45bd8ad2114a2ddc245037116e65c08ba3170a2e442c145b783b622622dac1c3035916be0b488148b5b0f2c03a41dd83ba04122d5c239029116a627a85a7892a186a2d2c1bd0a01168e1c48ac08b3705242ccc0fb0acb08e42b24597977617fa2c3cb9f0359161610081ba8b0708ec2b5457d8a8e096c288457b84c2058a2bcc351068115de04f80728ad706bc0a481bd029a04122b4cbbb0681159e0de896c8acb06f40dc456389b615461be843681ab168c06a404f81ca013a2a5c7490ec507261d881c881eb167c07a45458b4217c229ec22d11a914ee2d38934817f039405f45378b3a161229ac59d0b0d14ce2ce85828a63167c2b244df8b42137a04ec0e70139026607380988137039c04d452f8b3e159a293c59f0ad514962cf856289b7168426d45238ce2190a285c62f0c49142631785d689df18bc2e144ed8cca179a274c6650ba9139e33285c089bb1ac432c44d38d1e1a7a262c68f0bc912ee34785d289731a9c34444b58d721a0a24ac6b70d3911f635b868088a719f422944378cda10da233c66b086d1196334843680a303a402840d781c6035a0e3c323038d062e2d1818a826f169409b418f81e2063a0a0c0f1028101ae2d0806a81db03b45f0444f81d62f7a02cc0f100b1015e0788056818b03b406240c381da030a064c0ed0191037e07580de889716a427444478b52139a056c0ef015902a607780a8887f16942be440b8b4e14da1e9c5a30b310ede2d385348767169c29943af8b4e14c21d4c5a70a5d037607580dc81c303ac070439b8b46165a1a3c5a50af50c862d28578860316942bb40ab81de02aa17fc26d0cdd0a8608f82a10c661ac430242fb84762b7217ac2a1086e19cc31a42ed86f20b42164c1b102960aee30886208573054422986790cea1a9c35b860f0bee042e0a3810b01ed006e2298b930cfa19e433286a70ca21aec00d8344830305d40b98b0c82f705ec15381808097123402542b7849603da158c5210a210aae34786a885331a3c35e427382a20522125c45317d217da110c6a70d1908762468581079e154410ccb830d7506360a781488287080404a408589222e1a025c581098900be35c868a803b19fc229401b8a16154200cc5a90b4a168c15d844f088e10fc15c82b10556261c4a4801d02fa00642ab855517be0bd41798057019212b40b1801b031a16a42d285a30032155417984ad0aae08e400e8987134a092c015c48b171900664a48987003a10fc227804b0b52) (ReplayFast.packedGroup 6 0x96e003825b0c8211744368a8b14e215f4543425b90da096c5458a8312d22a22436c45f0c83002c0038a6884b7116412d457d891e15f212dc4570c82268c1c481f3115e002c0f9838909d62c7c22a8b190afa121c436825b0ada0d3c174464192760d4422b89870c8208ec49b49a388ae261a4d0c1330205250611f83cf1281267e00089e0933b117459d499b94f600044fb4999895a131c2aa469f88ba1a7a325c56d095d076e0ed87ae8a271164594434188ba2c1212dcb1d16362c5c1c481f30c8215b41a082390c96155c12d8512932f2cc42458b64932b1a7c59548f7837a23da288c48b091e2d82174c50309fa06f428f81ad05d214424c9c14d132315b4259498f80122a324c6c48b16cd26260de80668a5314a427e488b97220a6444581ae930f002c58e488b9116153a4c2c0091619260e4c18b6d091e2cca4c1c491091a2cb24c0ca7112ff1244546497d88ba2baa4bdc56d095925ce211839a92e315b443e85570e220a9c0c5492189fe1ebc490496f86ae16fa2dec94d0b690a4e14983d2884f15b44b284270aa915f62de81f3071215f24b2c56d12ca21f24b5c56d0a050b2624782c892430f0c1db4713891a27d2239c1bd08e61402352c7130209169635289208afb19ec2be834f0b4909ce0e082728a9b153425045a58a3e16924b4c3510ad125760018007137123ce00089d28dab122c2dc4641871223cc3204589879e14d2024c58901ae012436a4653900a19344ae865292cf002c53649658aaa258e14383d292c3077c082495f84621bd24aecb850a16160a445c55f1115256e28f84fe92b300245204957801229624a9c00914a125460048a7a929f070c583494d8c3612542df494b80022a224a4c0091511182e08c89208947182c251494586ae2ea2498c17316f1179624589308543055417e80bd0bca0b1a10dc21b054115a61c481f30ad20ac2355cbbb0d55250e11d8b7a9283033c49e493f8a420e242be493d97aa0d0a49dc00b163524e60b9814a926f002c586493585f221a2499c23f166519c624382fd02aa19c2498c151123524be0058aa2925b0d541a1492392460072495c55f09ed0aee11d891b05762e5a022c09705a60112494c3530cfd092e245824a924f00d427385fe91eb054c0a4446b86ae11aa2f2c5e50069219608c80f68587053c24582fd0585196624586588d970bf43614219879e08fc244821911e91a6e0108141004d18260e0823b029e21922f0c5e10d95047e08f86090d3524961aa8ba88293122c0a44923979224860df80f888e7147c23945c38916054411d8b8c8497092c2e1491d837e09ca2e1c1bf0b8523a624588e8923708ec0a44045808a008a032c09700c90f2608c868c8587114c5c0869717e212e45ce83c90585246600189bc8b2f165c346491797921a32053c0a7004124561ab86c292231a7c5b0848f16551a7e243848b16590f2634f84a2814f029c05483c9004924360f1826900e505fe16a817e92132fac455417f823a05fa482c4910d2d23f61dc838491331584244889891ef045407c48f58ac2153a144c289037523ce5d7834091e3123c00e48ed85d20ac2131c281049d032e13180ca91d707cc33d48e984762e6a46bc11d1071235621c843b0709234622284490709162e2c5855491932a2c2908a82918f2934525823b1489231607c86a58d4a17f2235cb9d171e125407c82c508d613d22d3c5a709ed230e10181b6917708040db48b984822dea45ac3db073d22c600289bc87070e341a443818706110c1c04273847a05445e18272915f08fc1e78bb0915b002c528488d911a12442458a90911b29e42448a7487c710ec1f1468780e21a1c03b47d982322a0a2f5c1270bd50aae24682aa8aa316842a8456381d2158a265c19b0995062609387d882af06240ab481d844e2072027c59f009d14be193888c827b0fcc297413b827a0acc09d46c182a61b0207ac3f301e91016136840491030f0c440453b878e14ea2f8c2370be11af620186bc91570b5416248a787fe0d1a29ec09f092e14f404648a5845e01b40f24157897a055a16bc6990a460b5a293c3f30a4d0f9e1f385248aa30c9c2a8806a913b116c225489b862e0bda44cc697111f125427b4437891e10da446c19309b5158e0c983270ac5222e0de8502898700bc261484b8912212a13fc41704fd0b260b782c88423089410840f7829e03da444c22f00da221e1e280ac910b221449181191235221608b811d12f9220e22a83d2910308c427c840a90ff067c02c437586de0dd41284273891609ca43ec56d0ab521ee264832d089504de2588137096521e61a885be90ef123c229487583aa140a38dc281020a1c6c081470b865206541a6870b069521ce243869690e3053c5d480fb097617f2436cb17090e2c62435c15501ed21a6243867090cb2e7c0d7484b8ac21292297c25d0a5d212619787bc90730b5429082c50fda11ca414c1d30205207e1e7834482cb00840138339031d05860b082af02c920761128102902b009c01083bb067209422e3c193064e055a1d0c5c700a10e761d0843b0739201e1dd8398806f00dc13e80d68c2f002430b408b811606ec316c62d050a03841c9880681170a2c04580e1100f107c1a64805879e0d0a400c15d02b6093a324c3410c920b123f6cbf10d09034606885048fb317ac11781028bd7)) (q (ReplayFast.packedGroup 6 0x9fe32a864f0d9a1b24292882504fe242a41dc017107627f408c89ec8b4f169c0d7484185c6179c4d0813300da00a23f2c36d00e91f5e1f082f68c1b0c245be8a90805f123449c8173005e183224fc48710e6136424f4747808e09044d64339845e269a02cc74700b20ce416644f982660b8c27c46a98ada0b344c886a909591f5604f80228edf045c08e8aa68ea31dbc041875087e32ac442043ef864a11921f4c3e907de0fac1f687d687df0fa43ea83f311dd0fa61f483ef07e21f9242ac27d0091198641d89e705aa2c020c2c1850022198241dc9e515fa046c579440f939a27244e343cb881a103c42a4237879608dc1db46e38eae1b8c38f4757802a00443ba46fd90761d5c00986fc8133017c04c484f881e213a48bc4230af91a8e0e285bf0232245c35149f38a121a8a389c30304a11a3e0f085490c8229b428042e58e2627ca038c2e500e107460e885ba872f1a3c2df438f871e0e5c1284aa1813e0232403c497013e117c5528807059d230e0e988c2929b075c0db490d801626d2419c1d30e3706e438d81b68ff3074c45d46b389221aca106c20d054607923bec1cb0031033606683870129026610b808101311a2612787bf0efa0412131c25f04c5106e20d832904a118d60e1894d0c691a0615182af02f10ed61b0838280ef140c0dc83b500ed161e0e0814f0b0d119e29084668ceb05bc34445ef8366181a09fc233027d17062e08ae68b8f027c27ac02700420ce4173449d921a01d20f1c2af0566078a20bc2d513fd101e34784f480e719d40394205811608121dac265080d0e8640383d70bdd02be07383ed00be02ba08fc1c7002a11a408f4049882e010c25f804882af055c021827d093909e6123855d051a06ea06bc279082a035a1b5c013042e0ed404d429f85460abc0be429d800a282a034c5c700d20daa075c0eb0c390a6e14d829d053e02761d0809c8a4f0974293461988260c6c30c448181ca0fcc34080f4834b0694240879485bf0b7c16742d988d20b623f9c1b904151d6e071831f00721d5620a80d28e8f0cd443f43b3879608dc1d9407d8e8e01f43ad80830ea901f603e807f10651d1e3fc874701021fca1b5c32706d50556550853b165605545154aa19606289c0a98af693af2ca459584d9165914ee0a8814f1469102e281853a87230e441a6413b881604ec09f819d0a91230e461810293a70cac128449d893a035a4e8c9d713a204644e94a9d953a046c55049c9823227225bac9f7166e0b5459a4b21884a0e62558cac715960b544ea4aad822e2712554caaf15622a64556825b15352a96212808d073929d60048a8a8b9b0dc416740bf8b9a03ea026c04d017d26b630984ed0171262e153815e86d7064c028426d86d60562061c09f00e209b40614229811e02541e2822892ef053c07d4955883e10941a644c389b2130c2a34947813e023a48fc1290256093a45bc2db05990da61b48158845b0ab411683be88530ee41cc405788520cbc07082a700ad20e60048a7082b305641a4481584be093a2e4c11b107103ae07585c882b303ac0ac437181d60dc2400c0eb1359098e075826286eb03ac1ba47bf81d620023a9c0eb10291c6e075871a8e1703ac385401981d60062228c0eb08a11ac60758be2857b03ac15e425181d60942127c0eb049d1aa60d0879489f3040408182cd059e12a42428457078613e411883b2894b056c0d28100845308a405644418d621efa075c0eb000e251a090c14f024203da15dc14f057503ae0758954856b20ac37d80130ea50aa6418885300861ff2078c151094903ae07589470d5225da075c0eb131503be0a78b8c81d70ad415480ef01d6023407888b6856b251c000891e855311040d482b501d60aa40778a75011d16960df85a495230c241664a75811a0e5410548b782220082226c56d17651106226844101d603bc046808f0a3a0e6240cc819116e01fc4064819810201f440c4977801225da2eac48f0ba922ae26783168dc7005c371437186e20ddc12846b991561ae42df4a6d846a29360ce813e949704940e581028f6b1ed41db48c3822206da0b3c1bb054e0a0c0b389a5013e2f62440c41d069910fe1a6834b077210841cf4301860210fc1eb83ff06951ce637a88c31102075439c83488deb0edc37a83c3069129161ff855493eb0f4c0c584230699269e1e289a693b30b441734059834601624d6c3b907fe094206fc09101bd0b5e16b81c6935715b427f40c3877e030a4d4c19f02bd069e19d81a6934704b408045c983aa268a1b2c36506950b9611482e484c7089413142138476084c48d41fb83f607340db44a38946051a200c09f02c90efe038807508020322172c3bf0b9104d602a813505ca00a24d3c06d01510fd647e834a842307f40894205872a081404a41f783ee269c0db404b837608440dc402f805e012a030c0bd00c10f8e1fa83e306fd18be4d4862f154926a61ab83531641269e0fc822f0119101e20380c8934b080408941a7834e015a4d1c71b0371261e1e383a892d3140c27e83c704620eda49dc0ad011924de27088af896212b4137c26f07fe0c820acc159059d16b62d6850090db0a2c105415985a205641a54829826620a2320c1e10205154607485508ac716842b144cb866e132a0c4c2b30311011e248804682af0c740ab426184c209222bec56d0aa9) (q (ReplayFast.packedGroup 6 0x21c142824f030603a408f885910ce211c41b87ab0ebe16741d6821710a6104c057411f87ee149c3d340e98d8a1b1c2ed837d09be21143ae870706d620d2071c463092614e406a854b084609441cf8319066a01ec17f806b81c610b403586930bba149442984150ff901ae07484150e0201ac42840e98ff615143f840e381c61e9441f870110a2213442983f3075a1542071c0e901c6218c41881570ff903a63fb882f02ae215a071c0d307ee0e9c35f83ad09321fd441580370dfd013e008856d09fa11e42b684fd002214b429484ad095e25ac118845908aa026c10a8305009e09441ef837b0afa21f415380d504c2075c04a85f081a7038c07486f6813717bc3038281041501fe1418018809f004422a84590ada13f42968529095a0be44b584af04ce08c40de849309d614e45d9830506161c9c12882ff07be15f443e837b01aa152c2ca815b033e0924039808f0bde01f4561804f147e291c5298a4f06a60962027c0830d5a0eac54c824304aa017c0ba882e802315b4256896b095e099c27e8231092613ac29c811f076e08dc4af8969089210ec1d182e90a960bbc02782cf0e4e0bfc0c78011121e00a41218255096e259414983d30aa60a9c146815f012601f40f080430dfa0ad44638173152e288405e8aba8087273c4d780bd1389004617f81150052004402180e7002e026c03f80d3013a103418d83a7038e1cca04ec7dd013a23ea0e3c0e7081a0e9c3f588a907da017c01d829a81a71f9c483809d8392178407a407f8e5e1f8c48188ff11f20c942cf807e8137005c10f8469038e28344f189f913fa1a6412d85df0135010e16c832500861cfc3c387890f0a1dfc2d0807f881a1202021c32501d2010c3c9878b04ee1e0a021c015064a11a416b401185fe004416c87750ef61ddc3bc877301d209ea008c0e705fe037c3e2801111c21c7c46f88d911c6224c40b85a107e6010a008c3ed00be004439188e511ce236c44a881b0b3e010e13e807f0eb500462d080110e1e1c7437c831d04fa010c39080e7081a01fc06940118322087c0088803064e027206fc6ed0fa21f2c3e787d304f61f32027c2ef12d615b427e8231095e0ba42a5811f076e0e8c21d896912be08dc2568267092613ac29c834903ae21d4202804f050e154c0d982bd07a6037c4d484b708ba00a412a840f04ea095c39d86ed0fa21f2c3e787d30f9a039c13dc32704ef10341d24275812609d400b82770102274213bc01700be09ec234827711fe27ac2d189e884f726cc05e89e284ef11a408c8901104202c44ee427585b2020c00a89b9137e04644db404f8ada12b4257896b03ae101443a84fd023e257c1a481a905de08c4174854b076e0e8c4b4823705f2099c0a681bd092613ac29c855b1766057c48789a9054e060c014818b096e11740278255081e09d43308277017a26c400b801505b109de442827705b21cf43a0873f064a10341d2874484ef005c07d8927136109d612b873b0dda1f443e587cf0fa61f343d987c701ce087c2d08327081a0fac13a82f484af09dc2cf852704ae148c36f42778ef6017c47142578d8a1b1c2ed837d0a5e1de447080110391095612182550dfe211c4218845107e0fcc26d425584aa14ac192859f0a4e1204363837d0a5e2174206885084ab1c1438085150e11013e014825504ae013c37f85c104f5095e207825700be0b6413b85c106a616c456d42578dc6277c4ed85c10c790956014824304aa158c29883f704ae1f222b1c7450ac61f4a12ac6bf0d8e18541be82550a5e071c37642558e8609542b1c5c11075090e3d287a30dd61e9c3d487ab081a0c6c07483a6809f14ac027825d0a4e1afc363861506fa090c297805f0eb9090e41e882f04ea090a295c85910be214c43183ed09b509ee37586db0e061c2402f827a88cb1034232452380be1cb439487310e3e103436444e58de2017c39742559196225412a87d084ef09dc3ab80150ef61ddc3bc877307d6136e206856285b31b9436b86e10dbe1454374427785b21e2c3c987430f0e1e0c3bc859f07d603d420685dd04ed0b6619384db0d221a6430a852305b21dc43b0873b04ab09d412a824285df15b425684e505de156a272c2e90ada13f44b58231023e0edc21d8287099e0f4a232c31b07490ba62b684e50959064e0f982e8823f15b425684fd0a56119204cc193023d012636886d30bba176c1fb885f00921d7c04c88368c33216c3fb882f10aa2132232c305061609441ef858d0af9103e207876f15390e961d283a687ef0fac29243a78b3e0fac1d343ef8342112a1d3c4650bba149213bc0e9074e0fba04cc3a50131085621c83f712c907d610a810904ee07d22a5c2910031047e10a8109023d11061fb841904a10dee2be887d0b2a20521adca5514ca292412d8a668107152c37086d900861b72040c4410d5e020c040873684f70fac1ad837b0a4901263ef87ef0f3e1eec3e1827b00911396179857c89c719542724411867a2aa21e3c3a3078e1042257c99112d615b427e84af05e6138a208c411010602043a6874b0e6e14543a744118d5e1864208807f0ea21d9c3b4876d0b3a1b2618d84808c33203c40688110a2b103418d859f09011396072805f0eee1e3c3c687810b3a149430c86c889c708c42be887d050e097c12784e509c614541db843b12c919561f683eb0fd1) (ReplayFast.packedGroup 6 0x16ac0dc413b87660ef404840d38ade13fa02ac08d0f2e0242013c58101a5008e011802700aa04e209bc5790d560ac2070c09f0faa009c0d18139054a0382010c027004206640a0411f80122852028c1d700a1046e1da85c6818b03141fd8364822f08bc00c410980022a02043c153010d03b6290850e81cf074412781cd03f206da017c241005d03962af895a81c7001c56640df8916007206bc31504a1035606a800b12b9035606a8a49000a26d206ac009000e23ca069c4870985032e0f885a4818f001c56740af8b2e24b203cc2ff00f102761ea8250813713fc28183c30455026650b814f14c1021e24584a2810707fc0b3408186e616b203ec439074101de112820c80d70d5431a405f846a04ea02ec137020900de12e803680a30de403b404f94961ce2026c42b0525012647885b30ba9010e0db806d011900ee0a78436807329a40b78a70805300a459e80c715f100de09e83f3009900b65618b1d07122c4a014c029037e070455b4029929e2a7a00ac4510699004e1418681049100462b684fd095e00440d0801308ea21ea009c96b095e00440d0856d09fa08c4133824f009e098c142801500260cec23a889d089608dc22e8bf3004e21fa00ac4af0ada13f400881a108fe25a422d8794802712bc00884a9059625ac133856d09fa08c40d0824f009e005c24984eb0a720054028802d08b611741db823712be2fcc22183a300fa00a4049803701a60fc4065824300860ad40098a510d5a0aa401d84650dfd004e41f870100261d62016c56d12d612bc13384fd046200440d0824f002e0054028804f050e09c4254849309d614e42258039088a0c64283845f17e6034c28b80370196039403e80930c32012402e802d00be14cc29b84bf109d017e430886707960e92016c82d0f4200b437d405d9422002450f40518ada13f423a8010809f15b42ab858f0b2611d401cc44b08920eda00bc2910506155a00ac4af002212a4165896b04ce15b427e82310342093c24984eb0a72005c25b84e10b26155c2be824708b611741db823712be110c1d18093006e032c1f480390dc6013c1e3801504fe138c2088358809f00145614039895e25ac133856d09fa08c400881a1049e005c2c98557048e138422d83b70886257c01b8115046e00a40658093092614e44ea811509fa08dc01483c7000e270c0c989ba802f04542578011095225ac133856d09fa08c40d0824f08ea112c22483b708be163c28b8557048e00dc07280170126045401482cb0fae185c01c811b121900e61ad8a6a806f099c0f0815e802f045401480931596280400b808312cd005e00b8818802b099c0768080802315b427e80110a5212b4057852d002a03a407a40158ada25ac27e8231002214a422c8455013611e4256852d015e01ac257847b009e118c133849309d614e403f8611006e016c20280d701be035414385531106093c2048183012a17c4014805f0072020c028837d002a072437340518d8e198c0ba879101321d143a7878d07ca0cfc05883d0802b150c1be8051039200543bc403980be039c0ab81170072067c0ba86c706fa072404e88f8807327bc01c81c901c6042404340398d321a4c02e85dd00a206140ba80391011045e27281c90d2617740ba811f033d017e21a84330862045c16c852302ae017c3774117864a0c9c18f88da81bf15b427e84ad002214b429480af022e15f202fc43500be037c191831b0139055e371801700be037a08bc3df01eb0c1412840e5804a1aea043c0870f71038e3b588bf00be1f0206bc56d09fa12b4008852d0a52115403d857d060a1102043c8a100be1d9203dc42312c500de00884550ada14a408b803700d315f42118964806f045c2b684fd12d608c42578267095a00442968529015e01ac03f861108b2115404d847908f6013c231849309d614e422084190aa60bfc18c8399073e0cf403d8157006e067c04c83ed00d2021c06b83590cbe196c0bb837d03921ccc45481850f25035e1d883ad0ef50266471890311821cc404c88a280d3039427583ed01ae064407186990c9e0d641d6889700d21c9206bc82711ce1ccc454891304fa00e41d6859d0ea900de03d849307e603d435f86c50d8e126431584dd06fa071c0e480d706b210bc1d68723112a00dc40d40d791f2208445f80d70e5d071e03d8493010e0a14127818309be09840d481c7114207d445f41c786b20ec41d6877882af01ec31684eb038e055c0cf86f30fd601a43dd41578a4a0fdc21687e30fb61edc0ab8798838f1afc363849906fa071c0e4c19109bd071e3ee87c10f3a1bc406bc03901ad045e2b684ad060a15b427e84ad002214b429480af04a20f7c2b684ad09fa00442968529015e25ac11884af04a2045c2be837b0b2a056c2b684ad09fa00442968529015e01ac4b58231095e099c308845908aa026c23c847b009e09240eb8025012a24bc54a8aad152505d61f383f70a4e1f8208bc45501aa107c2be4069897a00ec0ba806914de078408b8a62833f237445e889f0e56026447d4175897a00ec521411f8e321c5408484bd163103a62ad841d0aad038e18e84de815f115410a406b8652106c358857c809f15b427e80110a5a14a423184ad12d612bc1338231092613ac29c804f08aa116423c809b042a038c2ab857d00fe0bfc220841906320cd41cf807b00d6))))) (q (q (q (ReplayFast.packedGroup 6 0x20a048c439012101e603c854884af095c0dc41818f2a0602112c40304490986130864085730c2425942b781e6004a150c201100d0a4e0e2835700cd02461fc8801069501961ca86cf01220d3c0324279837e0d4c0bf427797021a5c5c28b9d0525099608c82b684930a1c3214245850205d2085cbc90b66042a114c01d045219ea086c1bf1246043433d42299792043407c4217965e004459540178ada005a0f1c01115110746545845b150d06ce1148348827304e434d41a7855e078c1df41a1968e0b0450240cd83da03320cbc7270fae0e341c980f48027004c4ab417b94e205b600089f082c30d4c0df8bce8027004c2e940e787be035a038c4230c0901be5478865142d018e07d8bc1028900ce01281a70909004e00980e70065011624582b880670b2c22a8839056a04640048a15150a122c15b4013823e004c07380710596116c41c8107029e00140048a83151626f408c8865001617e42ff85fd14a212d427384e9172217d453d803314fe2a4416984710c6e135c2268a8880672a0c0198a4103a2027c07083bf05a6075c12f8a8880670d4c05e806f00660114031415f93222cba073c839086e053c08f40dd8916032206ac00513e103260048a84818b001450140b5800a27ea044c0091161004e009802380122a02009c02301120da400940b1801222b2026c00914fd004e1f080890182041c39383fd04ba03141a783b9009a0374165817901ce1c2c12880f50666035400987c509a202c40b68b25165628ac1508aaa8027004c2ae404d87c20304062810708ae11540bd82cb007202d43eb842701620134316855c816b0f84385817b0e4e0ff41dc80c1018a097401c80c9072605d44b28333016205840aa804d01690326386839f122e02c2044c08907c21c9c1fe83b9059605e40ca815f061203240e3417987c21f5c06b84cf1489057e04482cb0e4e0ff41dc810707c2039c1a780f505b1039e21c843d03320c542c883110aba1554253801380261352044c089020e037625b8461096e0f8439383fd0722146c1ca838b007205ec06e855d0aaa19cc1328249100202c415380f502be1f5c19684b08113115422b8089167628dc5b58b6903e2161c59640899072123c0048a1515120aec53d404b832a0682011c02307c20d341a583b9069e012c12e836906da0b2c06b808901ea002406aca1514fe29041508a84811310f42c8857d0621012e01183e1069a0d2c1dc834f020e012c5968a71165e116c22a80d501ce2cc45948385164a001c46b8ac5011227c2025c02307c20d341a583b9069e01c4165845b01aa035c17c80e700962a0c50a8a7f0c022192073c0d507c20d341a583b9038e07ec064c5910c09012e0b683e1004601c41a6834b0772022c083846100960e4c06a80d7070a03d40e886050192134405840d587c20d2c0ca83ff0fae133c2aa408986ce038410b80d68097041c23083e1069a0d2c1dc834f04f20e7c21f804b087210f40cc859111aa19cc30282e70aaa129c26a81790f7a0acc0cb80250d0e06f40058acb158e05fc4ea407188aa0b2a011c3e1069a0d2c1dc82790116041c25b817b0072008c22b89f50aba1554122867307fe02c42be81fb070a02245388007158a039c02181b300e102261dc83850472022c247814b0c262fc406a81b7077e002404488ac81ab06f40d980d483f70f841a6834b07720c240cc81c681ab0ee41a7838500860e7c0cc82f9058e09dc51740b182c202c2011c10707c212dc1a6834b077211841c8851d0a3608140e381b702ce155419c84fb07fe2004180838501ea07ec3eb832b0046035213bc48f029e09dc07d42dd840a2cc2058c1550f5a21bc05887fe85b305540048a1514e229fc5448a8505fa23a4245813d14f50b5e24586ca8597002454342bd80162b1215ac00915050ac61bc80108553053449a429b92fa2b72149c14f0b350a460b489a4851f22ec47b89a485170db400841918322195c31a428986aa0e5a140c3d706cd09fe4cf8a5884fb0e3c24b427b9542125c07083bb164103860d18aa1092e1094070427797822ed213ac2f9132509c61aa81c30b7909ae046828f012103460f0854906f20342134c01d0d2e19fc5e4847d069e11cc07c426183c21524029801f00f1089e425856105f2194203ac09f06f20b442bb807504d219ba03cc37900f20b420d1c7d50b96068c113813884bf14343f686368417251c04f84970516082c159869a826b049c111807f0225039e1c6817501ce027c09a41d983b21eba12ec3d706c9072617081c884b305cc5e3425785121df206bc2f70626035a12ac265114d090e1e6888a846f0cdc5484231847e06ba0c0ca91088d00e60c08038845710e421d837e813b0d8c04e825103320d32112c6bd068e09ac082421f956a2ae42b08ab6842b0854591893315bd085610f821504822cfa10fcae1047a2bc210bc33105cd085611f823b166508360ce857a80f7156c03d855483eb181403d85ec83930b7412841c7833e0d8c3eb89d30599068618b87d6833f0c1c38940cb8232032a0ccc41908420bda0c9c4c90959060e1868182832323b42da418584ce057a09dc1ed02760ea20c1c2dd059905de18688b682eb094422883930699059e0dd825f036d055e2458153123502761ed809c81eb0c2c07a414182460494127413d858e2f3c31c81bd170a) (ReplayFast.packedGroup 6 0x116406d80cf00d22ca413b8a3281b7079c06d80cf00d205845a38181863628ba0b0c30902c2007413b814d1792001c51184b1051e066c0c041e781b6033c034853b02c301244b68007037a22ec56740db80d2036c1628b2504f205b206dc0cf00d2001c56281550ace22ea067c0cf1652123c5ad40cf8562123c28880cf168e079c0b040cf80d205845a3830916d22d4c575826708be0b345e882a116d6261c1ce80db019e2b3a158c2b1132a0b162b68b2505872ecc11b835c856301a40b68995164a09e61848b2715be2cbc133845f059a2f441508b31130e2b141ce80db019f148406783891045039e07381c8834f18340d340d3876e034a13ac561093d09c603d834f1255071e1b183e10e4e01c40e341a786120b441a781a684cf060c548860d06120d740f389d90ae20f020c5c93705a103be2488a0e806f124401b406981de297c0348af916162bdc17783408257062c53d40ef80d204ac59f8b23092208540778a2c846b062c591412b825601a45468a71049228520fac37b14a102ee2628b91017500de11e803680cf27cc033412b80d207d411a824905de04aa124c49116fe0d1a11aca3d06360cea0fac1f5164e08d4034800113e211744c18ba3000e2e4456282491556027c56f821504622e6c0de87e5165d09265d18b9105ea2b7a11ac0691665085e4b789f3128907d60348b3308ba260c5c08ba30bc62e445db8007158a02ac56f41b188ba281205dcbb7015708fc1e7881f017606c2034c0ab00d22be2055c069015629ec516831b1339069e1a18377079a035a0c5c0491675021e17e808682bf117c545408782e6021a034c0ab00d2297c50a8185091e23c42d9818d027708ec52c4069815601a422e82e9160901a6055813b02be069c22c845f08ba062c1f0872700d2085a0d3c45d06d2062e518831b16a505fe0248aea827702ac0af817f0276117422c80ab034e117c10b80110ada07d40de8235047225c443e855704ce262c0c54235835e187c5c2893115d5085e288853b003a16cc2ea8b5b168e28dc1618b60834f08ec22f81a7002215b41a781f5037a2ef41e6857d049221f20fac4ff01360f0c1db823502260a94159817c82771164083845d03ce069c09d829a834f08ec2e181a683cf060c2b6835c834f144434e8b6082ff11744cf823b0002096450241618c62000418d8a0482bf02ac22e812902e62f1c11d813b86362892094cb6915d6182451b40ab81562c8a07cc001000e2752055caf7025229c40af8459164a2aac0df8b2902fe27c4515813b07fa1c9c56f834f07722ea425d85fd0c7603e416382c5022a0be416984f50fae00940558849022504ee22f8aab164a2c9c0b08353145606fc0038ac502762b7c5d484bb0bfa18ec07d8275058d04ee5988aab164a2c9c1a98b2903ce2cbc1c0852104e204ec459416194562cac0aa82fd02c105fe0df817f04f20d3c1fe8b2682bf04a42898aab15be06fc1ac8a2b034e0c24168834f175212ec27485fd0d4203ec2df814d02bd069e59581550d3e25b20c2c45d150d04ae22e8a36825304a40958b2f05620de422c8b2b02aa0b4422e8b2905f221a4596412b83ea2c9c5388007158a04ac0b640218042044a095c1c109d6027c0d3869b022a04ac07c88c5093a17fc0f6834f1776183c24b4129945629c40b681f5164e2c9456f825b158a0df459784591652117c22e8b2d0ce22cac10b856d06e6171c0958129076e1c440c284fe86fb027c27581c1034e1a6c08a80f9118a17fc0f68bbb0d06125a0fac26d0502117c5928a7116620ff439383e1069e0d841b68b2f000e2b141c9817508ba11640fa8b29032e235c195832f0faa27c21bdc007123102de05b8b04852702f41494375959e123c13b8a22852322ec11c81bd003a2f2407c811505210dae245814886cf00442b680e906e90d96303811282a305445e6435d85720fbc5d9402b847a0544015435b900a2f9c023435988be2cc21a3c23d0319030e48780c2867f124413b433b88ba2db219ac5f31715087610e8b32829305440a440b7866a297c1998a5f15ee2c2c54f845f1612289c56c8241060a02f40178613007e13b405b43378b6622e219ac33515ee2a7c0098af517a2297c56c857f000e279c5608a270402161445d80bd02ce08e40de891f12622694309802109d21ec219acaf915ee297c174c2e915b10cce0048af4866315fc4f341f786a21b2a0e6c35f070503361a6834b00d201ec1ff88fc815b0d2c3cd834c8107080445d808b028607dc046838d111202b41fe8201117606ec0b381cd0106093205dc0cd01750cb629e858486530da445d820102ce09b40f582a5056605f439a4327872a0d32148c291170d0a86100845f013e0a8424b8aa508510c9648285610a990c8e18485e8863f0c240c1809d05a10c7633289c0806f053c2fb4035806e00d218dc14f00910c662d481ae810f1364043410f837a2482042c085021e19f218ac3510d6d0c460d38139061708b434d4149970200745c28bc90b32052216bc35705ad0c161208930860325cc440839a85ff05cc1208bc685df123417742f5837e08c2177c23d0d390ba611d825885ab0b5424b42e78206293408242d5903a21b2134c1bd0e35047608e82d504d1071e1ae81c6813b0d7404e417982f20ff216cc309115d0aee0e2846a845b08cc11640838ff2)) (q (ReplayFast.packedGroup 6 0x20e02281a9003e041c06c80c5132e020c0f880dd001620e42458b5916c62b34002813714060e1c16a894681bb2c942458b44818b011406c801d0a16037408b80c516aa17d457240c5803a142c06281f10bea2eb411c8ae715da1a5c24a83510a422f2c07684f1079a176208bc01f022d037600f8b25169617d457140d981b2037441c40d988b6036208bca2b165e2cac59381f71649036600e85b310720024543894314b103165b78a3b16ca07dc5aa404588aa011204bc437029a191c310404588ae20e40048a8b150e0b2452c401f808a004c00f4045808a01e6419895080a7122c062404581120114029801f020e01e42304083964e122c5a84053820e014c22b845b012e0b0c184855f05a20d3c04e80d9091e2bac5b4800b04762b3c2d38083037a04fa06cc09708ae0af422d808301a902760368838812f007c083805300ea04f4044408383b20264041812d04121a22029c053012d02662008100812f0de4130868e80a70de4029864103c2197203cc13d07be10ec21c82610b22035c184860480eb10e41ef858d0c0901be4a8806d8b72255a00fc26d003d011608b8088803f041c022809700de0584036809d003e0c243068a9105a2017445781e9046e04c4175825101ae076420e841f0f7e116c10784cb0529007e0378045013a041c0e9810502062a440ae813f003e0efa037c045020e01e403780990612183454882d105da22bc1a7823705d601d406c409980de011418482c101a901be03c8061008a025c08383090c1a2a4416882ed115e135c11b809902620bac03a806e8133011418482ed00f2018403982c1053a026411e8b7702510266516803b167501e6022809700a201e404c83090c1a2a4416888af046e0bac12881310332035c20f89470579059e0d1827a813301e4022805100c2025c1848a9105a222bc04c813185861e54157832081330c2404b860d00a20b44457823704a2066454882eb09ae035c20f894700df01bc2488b5715220b4c04c811908e21a145dd81a68133002c56a406f8c1a0c24168809701ae0f341a78bb900de002404c4079808a0c2416080d5008a01440398983008a0c24028807305820afc002801d1416068419b89e0808b01140798079019101160228131165501d603a8168826304c4022816700c105a604f831082cf2ccc59484890d2e04645ce886b145504c6022813106f2179c06a4131808a01845998b2f09121a5c2b08b9d0262055435a82c0808b018402280c8826305542eb89f080df1a5c14b8b9d00dd03665998ac5164e29c4591894115bd027603684f90cd501b6036809c8107025c041409d82c2025c184860d15220b4402e88af02b61e5411b80d705d6094420f809c8107060c13e406d826205841848a9100e6020c168805d115e06643df81a501b2040c036808e82c30de42a480530c820bb40f080d10d7a102a041c083059a0b4416d837080f3002403c8060827f04fc0814079892622340838079106605840b3816914e616e452d416982d229dc10c8a5682d308f40b48659143505a610c801d0b66036c5094167906629ea0b0c493111a29e453e85b914b9036e11e88f480f3098406d8078827f08b417340798a92190403c819d027d04f609e82cd05a20ddc0e4413d860e0c0c0e485cc822f0b0432386111081036e1bc80530c820bb40f08483044a1412067c5eb00850246222809080f3078403c40ad8312010a017c0f3005d01860308a5e813b10644a34097861e0ddc168408386060c1c1b882df04a101ce184818a80d307c40c8406386c201ca030c333008711740178a5f005e010c05b8069005e001c56082010659010e198802f805e058201fc32306120b444578237013900be22e806900c600fc003802f08be010c5b580cf15a1010e16e8ac4805f260c021802f040206ec0b38239049a0a0c108828f022a17ec0908b85147a28dc1828a248087022c5628b2d16662b7c1008083117602343458aa1145606f404b84e900c22aaa01fc03f00d2018c045800708be0afc1f083fd0e4e01ec1a78043159e02b45118ac50332053c24782f90279010e1ff82011176010c27d88fc807f001c034806302d200fc5a380cf158d00fe0318117159e0c6c511402f959e2b4c283830101162af4120802f007e036a08bc11700d105a60348b25158a045e194808281b705cc2c0880b10260a7c33b406388ba036c0318a8081b701a4031800701b62d4c56480cf8402033a06dcb2700c7117422f80db00d2001c0318ad116d6080459880cf822e06ea031c06300d2001c067898302d22b3c1008291037505f624a887882d3012412c814f0472161451140cf80c601a40038b2d158a08040dd8adf04720872031c069000e018c067411784720962031cbd106ea08042c288bb02ce08e40de82590002281448f8a37134a053c0b48062819f001c067806917a22cb456282011176059c22c8b29000227c448f8a2b134a19c4135817d03362cac117809f022e192c0f54181891e09da067c0cf02c3117406dca8714e2123c03482771429033e22e80cf01b62d1c0c08b2481b7036c5ab8b53164e0bfc57240db80d2260c2298bbb02c2079c18482d1000e0d3c06d8805144a053c56f41e7800e055406dc983003a2f2407d81bd1176036c562416196662db418d8a3c81b7007402485b3157e011c56b40cf88ba) (q (ReplayFast.packedGroup 6 0x2c4458a8b1d163614841a88067163e2c340368af510662c3c2b48ac3163629a400089ef15ba1b5411d8b17063206f4041406d96360d4458e8b1501e6235c4f78a69000e2b0c04f816714520b4c0a7825f0c9202fc08a8387037a082c2dd83be80cf11740058b11163612dc14d845d079e2f2c2488b0c801700140058afb056e2d3406e8b248017252405780fd019201b408c845b08aa117400580dd096e019c1a8800508b6115422e85c904be0b4c15e816713e1002e08c82b706a200145b985c904be002c1698a0b02ce2b4a064c0af01fa001422d845508ba2bfc5aa82b702322d5c064846709222c9a064c00505a6105c00580e1159102be22e80af000a2a8c22e80af000a2c6c22e845508b602bc0658005096e28a40648005162a2c7438d81bd042e0a6a065c005162102be22d845501aa032c57d8b4116862abc0578b48819703544ac80cb00c20adc1ab845b01fa0aec351869716e6124441c40fd88aa0ad206ec4910075032e583845516ba0adc22d8a3916e22dbc0658b3d067e2cba057c1c5056e0d5408c86a30d1a02bc5a785fd173a134c34b854109ed035622d845508ba2bd456e8b11162a2c7458d8aa31452071410b40c9961e2b745888b15163a2c6c5518a290386085a05ac3970b8a119a038c3e1069a0ff41dc839f087201c2059c5c315b9029603a8a6881132c642ea8b0c810b2c6c0088b1e80fb185c5344075800e2b0a036c00500c100ee004806d150e0014030803b142901b60028061142a099422a8a82808f06f402340658afa0a1c43e405383b61efc4b080d8809b08cc07f4047869e2262002c0650112021400280b1009a01cc0e780d8800b03ac002404588aa116c0ea81050206029409780b4800b20e4002804500a6041c00484610c8e053421b8a86800b00140228053020e02240348460808b20e406e8047008a123c0048a7f142a2a240fb80c8808b01144ac808500ea0224036834f00a6011c48880dd001229645448535086e21dc5bb814d09d202cc4c4810480cf00240e84005808a0012029c04500fa014c555848b1569014e03e804708b61154083805301aa034c0de8a2b132e2cbc594806715bd014e023807d08b61154083848b00a6034c0de8a35132e2ba45ac8b6300cf02f41aa80670b7d0296082810305ce0ab4322407d808e116c22a81070112034c0de80a5001201f400e850914b2249454440d3809a041408180b58c8a083415187f3036901ce123807281531124054407383fe06ea02ec07300b9021641c80eb010a02960228958810b011c042898e80bb0c2416182d104de0172048c52116e1021624880091512162452c4005800a029405a407d94360d540424047808e008a039c073061205dc168822b07c6226a026c1cb0f5d011e02380e501d62524023871b037a05641a7804d15e222640488ae8809b011c38d81bd02b20d3c0758045009a034c07e807c81af28cc1cb8a3a80fb01f434b85cf092a2ea427b8a3d0ac228d2069cb3311322caa048c0eb009a0562042ca19072e2872026c31f05b22a4406b84a508ee1e52023c83912ae03ac4a4804501d6011c1f083fd0e4e034c46888d5012206542aa88ab05ed011e0228959011201341ab811f008e00244bf800b0012294410282690109011e4d08647037a05344a285d1170a00240238a8c814b02944d840fd89222632069c3f50699021600480819192101a03ecab9156e087c447890480cb01944a8406d85a20b3c170819e80d70c24168406989f201a2032c8390112019406980e500da122c00580c9008a13e4133860d06122a4422d80e70872224403e857105ee2ecc15c84cd02ba1564467844f012a254a034c1330c8e0b8c3a480fd00490196026811f010a0224083800b00d60194036848f00d22b3c03c846080d301b4245800b008a00241f0845b14a229045418a851516065c034870b099225ec4a44065808a04cc32389a108aa05340de80650a22115c1f080cc80cb1154005804504262bac0b786750c52184c0f681f109d22a6c55e806515dd01ae004806b022e01b2035c089010a0204004806d091604ec004804508b6008c5208a8315162a141a98ba500d629643118a8909d200442b6810f175102060448647134205340de800908aa045c1098080822f123c5434085810a263a072c36903f6071c1fe40d7861218340398a9105a20bac11b88ae814b272c50382d7140501e61f08326808b011403c4063814a110c031404590720114069c06d018712444c7409d847a12445d1801d172216cc2b5406f8922194a022c045106601bc1fe83610502027441c848b091e0f8408380c308c2035c1788009150a065c45640c388b60c9c312409d906601bc22a8839091e0b2a037c06f1071025e061811a8103025c5754045906601144a8405f83c2189c3474045804602c408380450102027402f80d3056a022404181bd14ea07c40048a89035a002430d817d1515027641c809d091e037622d82ca81b31efc4d1824e81a7007c02640c58f7e0402041c10502ba027c1df405f8c8207842b6801109fe0dcc490805e8103011404185490c8207840ce80c51222116c04040c581061524320819d03c2011406280818102058c15680d2818b190408a8549029a078406285b9086e116c57540c596522cac2a38b81096a12e4062845b13ad031625080e508dd) (ReplayFast.packedGroup 6 0x19a2011c03d09d6010c0228a41119a1164541845f15160ebc5c085210bc6008c4618a7a804700f40218ba3176e2e4422f8a8b004607d452881ef037a23aa011c45d008600945438207004601ac54682ab0b020e1c04a87c5050a296411f88d280472a040118a8d01562962022c45908be1174545805b09d6010c0298a7b014e2a040118355010206f40f7805d0089014e01e8ba309a62a0c29081c312de13cc53f855f0585013601e86950cd901165408a4114fe0d4c0264025919a1efc03381008047002c007c45f1502010c0578a7f001e060c09381ef0446014c056818f02b60d3c022802505a20c3c25580e90391003e0218a81015e29fc54589bd08b2008c0de81050206017c538814d00b204540928bd30f6a29ec4d5803d15062a24290893f08ce2e34528800f0356081c38b4023807a2a04545804308b22a0c0118a7b1066290407582891511008e01e80af14fe116433d803d1506010c54581ed03e6294405f8115024a02d43da8a8901a2008c00886a901420194443836f061a11041428092817f00f40f680430202044c2d78a70815f0afc05f805308b20132029c04308b207bc00b81bd015d005e021856d00a6049c0f780ad054e005c0228364817f0d3c1a881e2817b00f434b40b9807a114a054c03d0219028e01e80a708b2028a053c03d0172029c534800500c202a400f836915121a5c5ce868d12b102e60538a69000a1f6403040a788be010c054871b037a05641a780a7015f2a24040c03d010102a601e809b14d2029c544806b14fe2a3454180a903da080c54580ed0b020612054c0a71512010c52581b7037604d40de81d3137a29041ab86b902bd026e01e809a814f00f4035804f014729a404dc03b14e1013e02184590c3a075402781fd037213fc280824d0aea0952041ca7b14b200145348459007a01ac0028a6906d22a3411f8ba3172208c40de81ef009a0d3c121834a80ff1c6c52580830446049c4d2807f04ad020e525812703de088c0e98082811b00f44b6407b807a08e40dc81bb037a07b4319853f01d901ae009806b008629a2035c01314d2117407283e108b2117c046801907fa1c9c1a7807b00d6049c026406b87fe0404081874909f6180c452806b04d6044a046c1f5024e088c0f7816506720ff2026c03d137a29fc4848a828033022c5e881cf0282292c45d85850ff208044d28019026a0132025c3e107fa1c9c1c8806d11a223f42c5804a80df292c22c806f0189017e081810502ba050201ec03d00be00044c0404d811a0254333822f009900f601e809b14e100f601e845d091e017c0008a86807b004c01e40a18d520c341b3409b8002017a02ac2a503f2028402a40978566028c185408f88ba2c42036c06d11a20d2a036c34b069a2354400405f80be01b4009c005002501b6036883900bd01b6061805f807a1174488803d008600f422e803d00be01b44f8848f140901b609384590ec6088c081806d06120b0c1688165010b13ec452406d824e088c03685b70c82020c0938053044601ac08980171305020e05381650152063a036c459024e088c0ad8103037a117c3b1898300da01cc0ec80d9008a0214035828d01061572042c1bd08be044c2a5855d0802020e1e68085091e020c598408596760a6c5a38b5304b62b3a041cb29165e2c9418a8b2680e702b40f2406d87c2033404b806309ea22941a488b50695017e01e8a4b00da020c042807300be040c0fe81350375021622e803c810701b401e812708ba01ce172848f01dd01b601e8a4b08b211740368bd100df048c3df81410ae61c42036c03d149601b403980c480db00f4036845d13e2123c18e406d97a2017a035c81d040e1efa033c1410f7e077202fca4b0f7e088a022c263026900f601e8045161a00f42458491162e2c7c58983fd0e4e0ee4534817905e2001c0cb8ac2808b0cf4005403d961a123c58c40238b6e1efc080810503be0502005c02d08ba002c58b802309162c32011c0230016117458b801d0b662b7401e8b0c8047011422e8af48017002c011845d00ce01f2011c45d0016008c0228af5163e28a418482d1161a2b741a7814f06b5011622e807d08ba002c514802315ba011458f805f161e08fc586806f0cb20d3c0358b1680bf28a44198aa3017a2c341e784910e8e14d40a68b1b03aa0412022c00b08ba008c22d8b1d08aa2c540338b1700da2c3c4198aa3161a01142458b1b00be034a036c45d0016019c58b8add0daa2c32033c3091522183407383d90ae2064c17b405f837a0a22011c45d00462c4a018c14f01f621c42ff834f09ce0cd2005c00b005b00b406e8838805b0014009898e8037001458082b716bd002e25b829b0c7e117422d8b1d16221154033800b005a12441e7824117462ee400d829906a62c3c2a78aa303ae25342af809a805b019c31f845d08b62c4400584eb163e00b41e68a6900622c5c042857d0f8a133c2c882f7085203d403a83c5011d00c624580df0b66142c0188b0f0b86160c57a4031891603ac0a48af4805b117422d845500622c5c24580df17462ee42d98bb7069e0d4c1a28aa3005a017c57a803d8bca0524587403188ba13ac58f80850ada0d3c5348031047221f42ab84c705e612b2018c3430c9a178c05c893d170a28a45df803d00620512033c45d1619002e005863f08ba115400580af08b6)))) (q (q (ReplayFast.packedGroup 6 0x6e1b580b6803300fc01c801b0006028c021804108be00645a18b45168e2d2c0b98027001e2d3200cc03f0082117c01c801b0146010c0018019146628dc51a8a3b02e6009c0078a3c803300fc02080390036028c021800300be2d840a982fd00322db4027884b16d1006600c80c680bf00fc02080430036028c01c800300962d6402f801901c5017e001845f16ca2d9c0278b63017a096424a807a8097054c02440418036028c01c800316722cd45168b3b010e2cda01fc01b007200ec0018141162a2c6458b8a29010e028a01cc01b014626145928b29165a000c595801b1646010c51582fd001e2ccc0278275165d006e00d8037000600e45958b2507fa0d3c06c8a2a807302045c2806b02e6017c0408b8500d6000c57481730d82289201bc003165a2d840408b8515d6055c51b401b80362cb45b68a87047a00bc021800100c62812017c03b1631006e00180810442006c59989d7165229c44c28a7100062cac22f8b310b02009c02080668037006c001808105de2e1454280db1429006e0018b67151a01240a98a3c801f117c00c800300e203ac0214003805a000c007401181ae28e2001c003005e01840458a4b1066117c03f8011040205140a1838d02210046001806100fe03e2007c003001e0814052400f961a004458f800f08aa2c6456e824100720322007c011163e2c34001800f15ea0cfc514400f963a2c540088b1f161a000c04184d301d62c6c091807b023d000e008800f027e000c0028b1f013a2c32001c00f027e00fc008801b161a2bdc5928003006e115c598403781062e4410a8ba48007000c5948119025206f40e081bf165e2aac1b680fb0d9e14044f881870de9006e007813f0022006c041806d00762c7c11e86b3012a043c58d80c106da02fa00dc04b001e004400d8af501ba2c2a00dc00f027e000c367801100ee00dc124801b023208540624037829e04fc58f823d006e2e84087836d163501de007801100e5012e22b804a80e728a4037c0dd1479012e007813f0022012c036caf5161619e4584404b8022003c09f804b163e0924514404b801e04fc008804b147a19e451d404b829e039c00e400f808600440258b3316462b7c0418b91046206f40f7800f13e1012e00882150262012c4fb800f8002003a025c011042a012c031c1270049012e008800f0002282c17781b0804302a4555401181ca004200ac1171639004600a802100221174037401180420054002801100962c6c2b681d5023a1872025c021002a004441984eb0095004600a8021106601e400280111546018c17c83e1019a01b44cc406381fa2c6a010c015019603d4047845f08ba049c0f780b100e6008403184f5067201da010c0150196023c22e80b100e6049c0f7876308be03340f2802107ae0f741178753069101ce0f78763023601ca047c08f002903d60658015000a116422b8455134206f407a8b1b0106134c1f0834d04e20d2a07ac4570021032e00a807907fa0d3c03580cb08b2185a065c0d50b822dd405a816c811f00140974079811e005403c806f164a2b8c05a8b3480df2f4403740b188be005a047c0cb002901e6047801580c2005402180b0802b01e4021801507c21c9c0cb806b019a0e4c18b832f06561f5430b4015856e010c56e82b7008603d458d8125002a02e4274829307c2065c09e8313048a2a8a07ac25d039a116c07a8174824b010c15b8b10802b018402182b714510046008825d06be03d41288451122e005207ac43d00220d7c2b6828b07c203d44cc80cc80ef0d2c1a483dd073d000e09280028043049c0f7807706720082092c125000e01aa001c003024a001c5384003824a000c0038a8c800702c4092804308be1acc33e8003037a07cc0f78a08824b254c5618043024a2b12091c1010d4a0454091411b88b2049c136811a828f2bd400f8afa825f2c3c0028b0d000a04ba047c005011d05164aa839303650506592803b162104fe0868b228147028c53d40bf879a02fa09ec44306960d341b088fc827728a417e8b16816302c40524139801201d2011c0a30045033e0678138826f1b5456e413580862bd202fc23b00bd04c608f8222825f02d456e412d81ca2c7a094c6a70179011e11d8046824b02d455e40e183820382091c4d7009903e607c81f4824302d4587411f829a03fa08ec51909fd045e0688b14822324ec1cf410f954606fc587410d80762c3a023c047035d00fe0fd803e82170d44053403d829e03fa01dc03d007503fe01e8b8c81af00f406b40fd807a2452078c03d01e103ee01e811c81df00f40c640ed807a0c92074c03d04c9039e01e810a81c300f411440d9807a1b2a06ac03d0cfd034e01e840681a300f41cb40c9807a2e1a062c03d0241030e01e8212817f00f444540b5807a16e2057c03d179502ae01e891a814f00f436140a1807a19ea04ac03d1735024e01e8bb8810700f45d14081807a2e02033c03d0981019601e814680bf00f40a5405d807a24a202cc1c50061014e27480b8808f00f45cc401d807a0072022c71b008e0562011ca8114e2008c544804308b201140de81d314820d5422f8080808b2854021800f150a196411c8103022206d2011c04303aa22ec0f781f4801f010c0118a89001e03ac53d400f80a6117400780451519014e0118a890086028c0414045808602745384025807a) (ReplayFast.packedGroup 5 0xe1c1e6810b01aa04e417c82d3128e0bdc02b87d4801300240168459162229a4231800f00c22c344bc8975001a020400e8b85179228a407b814f00ca03bc4bb817102d6094c10d400f80061164007813f162603ac414813313422c6c3178aa3037a034c02e851f05a600ca007c459161a003c57a813305f60092007cb0d01022e14514814f01562b72004c459001204fc016806905820c240308459161a0dac58b400980d20b0422c802700c20be40aa8009161a2c5c51485c30496037c078802b001e13bc01a4009803e00840098009151a290448e8a84804f0c24160401b811a00562b280fe802306f41df400f961a182456e40038006026c004800380222c340018b17001e00540598b0e802b00445868003162e0dac007c0610022009c0028aa3001e2c6c00a8b1106ae000c09d80a6801f004403080050036003c25b829b003303ac090401580c2006401780050e3606f40ac834f002a004400280a4802b00441b48b1b040a0052017c01100c2001453480690c2d006603080050031009e030800510660066013801b005e1b5400c402780220014013401b800a006a017c01115b900a605a8b0c804f000c58b401b80222c3200cc13f00231174007c00f08b2004441c8b0c802300bc01d8003162e28a40a9804914d1003e001801906d2009c014803b0036003c58b8b1b008a04b2007c02708be006400d8159069e1c6c0de83690022000c00c802708be02e427481a90146006c0ac834f0e3606f44198037007203440078b64807300a4001801906d22da40258b62801f00a40a98019004e006c419871b037a05641a7845f017213a401b80bd092a089c068800f16e500de5598ba915cd006e00c8027005200dc136801a806f009c014800316c22c0c0c08a348053000c00c836913ae2cac5968b29165e00a45868005003e21cc57b8aab173a0f22014c369165e000c595845f16621484439804d08fa045423682d3006e010a013c00300320da40138b2313ae2cac5968b29165e02f45ce847d00522c3422f804316621484026846d022a0b4c01bc10105520b32014c005003e2bdc3058aaa804f000c00c8369004e2ce45b18029162e00140708b028053000c0138b39008602d45744027804e00dc59d4027804e04fc0148005026d00a600c8369004e04fc014803f00722c6c15b8b70807f006415f8147016d00e605e8b9d02a100a609f8369057e1acc014801f028e09cc58d40278032009c59b80430daa2b9a013c4d9004e03941b4845f017a11f40218039029a04040828115037a11bc359809116e500e610a80fe804f13641b48b3d0086039459f89050ac203b423e849b093d)) (q (ReplayFast.packedGroup 4 0x1c419800982f602d44cd80078012001c41c82b5002603740028107161603a403940078012001c021800b00fe000c0218127015a1d8c11181ef08ba117c0a681bd001a2c9c5918b2515be096c04180a1158a02ec0f680991666044c0f2801717b5003609580c302fe2962005c003000e010c09381030202002c3b1807f037a05340b2800f17b6044c0f680a10019003e18482c3010a0b42006c23514f5001e001800d15ea001c5888add005204fc5898a69017200745dd85b3001e2c5c0018b0d001628a40a98088801f000c18482d1069e201458f88330016099a006c00316262b740038b1114d22c340068b0f003208ec05c8aa30b8609645dd8b17034e2c62006ca6900ea003458d8007162203cc56e8b0d00aa28a40a7800f1546027c0468011019d003e02c8b0c801b2b745868007162201445518a29029e00540184007801a2c6c00d8aa3001e2bd45868a69003a001c5e48ac3013e025c51480cf12ee00461578010801f003c56e401b95ba003458d800f15ea000c00c8b0d16260d4c1b58093014e006c58b83cf05f205344c88b1e8033016c5868b0f021e011a007c019161900360068aa315ba003c57a8a29003e06f40e1871b027d007e0298944801f000c5898351161a07144388a28801b000c5898083176e29a41a88579015e) (q (ReplayFast.packedGroup 2 0x6e40864007800a0004021802d05f62c32002c0010086000c0168b0d007a04d2001c001008628a45158a27056e01ba000c001000e09fa000c001000e0022000c0eb000e00044a58a068003002c0038009000a001c03e8003003a1424011800701f2000445d89b1139606f449240038006001c08489fe8017) (ReplayFast.packedGroup 0 0xb40008043000a08e409a8003161a053c04681bd000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19153 : (runProg 6 (evenMask 217) (s19153,get4 s19153 0) p19153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h57 h66 h69 h77 h99 h101 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u85 := (R u101 (R u69 (R u65 Z239 65) 69) 101)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have good : Claims4 f s19153 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5211,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1400,(R (R Z6850 u35 35) u99 99),Z1400,Z1400⟩,(R u112 Z2387 112),Z3496⟩,⟨⟨Z522,Z5501,Z522,Z522⟩,⟨(R u96 Z1599 96),(R (R (R Z7138 u35 35) u71 71) u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2673,Z3793⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5843,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1950,(R (R Z7533 u35 35) u99 99),Z1950,Z1950⟩,(R (R Z2996 u114 114) u121 121),Z4791⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z6440,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,Z2186,Z3222,Z5030⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5294,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),(R (R Z6920 u70 70) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2432 112),Z3559⟩,⟨⟨Z599,Z5568,Z599,Z599⟩,⟨(R u32 Z1642 32),Z7209,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2756 u50 50),Z3848⟩,⟨⟨Z1015,(R (R Z5996 u35 35) u99 99),Z1015,Z1015⟩,⟨(R u48 Z2045 48),Z7615,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3054,Z4862⟩,⟨⟨(R u96 Z1242 96),Z6656,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2241 u99 99),(R u48 (R u32 Z3284 32) 48),Z5074⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5375,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1486,(R (R (R Z7044 u35 35) u71 71) u99 99),Z1486,Z1486⟩,(R u112 Z2476 112),Z3654⟩,⟨⟨Z697,Z5691,Z697,Z697⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7311 u35 35) u99 99),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R Z2808 u51 51),Z3874⟩,⟨⟨Z1041,(R Z6092 u70 70),Z1041,Z1041⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7734 u35 35) u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3113,Z4915⟩,⟨⟨Z1316,(R Z6744 u71 71),Z1316,Z1316⟩,(R u112 Z2279 112),Z3378,Z5134⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5407,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),(R Z7088 u71 71),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u115 (R Z2626 u99 99) 115),Z3733⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5770,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨Z1859,(R (R (R Z7435 u35 35) u77 77) u99 99),Z1859,Z1859⟩,Z2867,Z4743⟩,⟨⟨(R (R Z1144 u70 70) u85 85),(R Z6328 u77 77),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z2166,(R (R Z7787 u35 35) u99 99),Z2166,Z2166⟩,Z3163,Z4969⟩,⟨⟨Z1353,(R (R (R Z6784 u35 35) u77 77) u99 99),Z1353,Z1353⟩,(R u101 Z2338 101),Z3439,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5233,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1405,(R (R Z6854 u35 35) u99 99),Z1405,Z1405⟩,Z2401,Z3515⟩,⟨⟨Z548,Z5537,Z548,Z548⟩,⟨(R u96 Z1603 96),(R (R (R Z7142 u35 35) u71 71) u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u49 Z2686 49),Z3813⟩,⟨⟨Z941,Z5859,Z941,Z941⟩,⟨(R u101 Z1956 101),(R (R Z7537 u35 35) u99 99),(R u101 Z1956 101),(R u101 Z1956 101)⟩,Z3009,Z4797⟩,⟨⟨(R u32 Z1210 32),(R Z6476 u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2205,Z3236,Z5040⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5309,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1445 96),(R (R (R Z6962 u35 35) u70 70) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2436 112),Z3566⟩,⟨⟨Z614,Z5582,Z614,Z614⟩,⟨(R u96 Z1646 96),Z7224,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2776,Z3855⟩,⟨⟨Z1021,Z6020,Z1021,Z1021⟩,⟨(R u112 Z2058 112),(R (R (R Z7654 u35 35) u85 85) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3080,Z4876⟩,⟨⟨Z1254,Z6684,Z1254,Z1254⟩,(R u48 Z2248 48),(R u112 (R u96 Z3310 96) 112),Z5082⟩⟩,⟨⟨⟨Z357,Z5381,Z357,Z357⟩,⟨(R (R Z1513 u77 77) u85 85),(R Z7055 u71 71),(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,(R u112 Z2481 112),Z3697⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5707,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z1749,(R (R Z7363 u35 35) u99 99),Z1749,Z1749⟩,(R u115 Z2819 115),Z3878⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R (R Z6136 u35 35) u71 71) u99 99),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7738 u35 35) u99 99),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3120,Z4923⟩,⟨⟨Z1333,Z6751,Z1333,Z1333⟩,(R u112 Z2286 112),Z3395,Z5141⟩⟩,⟨⟨⟨Z497,Z5420,Z497,Z497⟩,⟨(R u96 Z1557 96),(R (R (R Z7098 u35 35) u71 71) u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2647,Z3759⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5785,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1866 u99 99),(R (R (R Z7456 u35 35) u77 77) u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2891,Z4749⟩,⟨⟨Z1148,(R Z6348 u77 77),Z1148,Z1148⟩,⟨Z2170,(R (R Z7791 u35 35) u99 99),Z2170,Z2170⟩,Z3182,Z4994⟩,⟨⟨Z1358,Z6799,Z1358,Z1358⟩,(R u48 Z2359 48),Z3451,Z5181⟩⟩⟩,⟨⟨⟨⟨Z158,Z5256,Z158,Z158⟩,⟨Z1411,(R (R Z6885 u70 70) u71 71),Z1411,Z1411⟩,(R u48 Z2408 48),Z3522⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5543,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),(R Z7166 u71 71),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u49 Z2699 49),Z3826⟩,⟨⟨(R u115 Z971 115),Z5870,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R Z1976 u70 70),(R (R Z7588 u35 35) u99 99),(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R (R Z3023 u51 51) u57 57),Z4818⟩,⟨⟨(R u32 Z1219 32),Z6528,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2227,Z3251,Z5049⟩⟩,⟨⟨⟨Z267,Z5338,Z267,Z267⟩,⟨(R u96 Z1452 96),(R (R (R Z7002 u35 35) u70 70) u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2465 48),Z3615⟩,⟨⟨Z622,Z5624,Z622,Z622⟩,⟨(R u96 Z1651 96),(R (R Z7258 u35 35) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2783 u114 114) u117 117),Z3861⟩,⟨⟨Z1030,(R (R Z6044 u70 70) u77 77),Z1030,Z1030⟩,⟨(R u112 Z2067 112),(R (R (R Z7658 u35 35) u85 85) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3100,Z4887⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z6722 u35 35) u70 70) u99 99),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2255 48),Z3326,Z5101⟩⟩,⟨⟨⟨Z378,Z5393,Z378,Z378⟩,⟨(R (R Z1518 u77 77) u85 85),(R (R (R Z7059 u35 35) u71 71) u99 99),(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,(R u112 Z2487 112),Z3704⟩,⟨⟨Z737,Z5749,Z737,Z737⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7368 u35 35) u99 99),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R u115 Z2831 115),Z3882⟩,⟨⟨Z1102,Z6216,Z1102,Z1102⟩,⟨Z2144,(R (R Z7777 u35 35) u99 99),Z2144,Z2144⟩,(R Z3131 u57 57),Z4936⟩,⟨⟨Z1339,Z6765,Z1339,Z1339⟩,Z2318,Z3415,Z5153⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5427,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1572,(R (R (R (R Z7109 u35 35) u71 71) u85 85) u99 99),Z1572,Z1572⟩,(R (R Z2651 u50 50) u51 51),Z3763⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5801,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u101 (R u69 Z1901 69) 101),(R (R (R Z7460 u35 35) u77 77) u99 99),(R u101 (R u69 Z1901 69) 101),(R u101 (R u69 Z1901 69) 101)⟩,(R (R Z2967 u50 50) u57 57),Z4764⟩,⟨⟨Z1162,Z6408,Z1162,Z1162⟩,⟨Z2177,(R (R Z7795 u35 35) u99 99),Z2177,Z2177⟩,Z3192,Z5002⟩,⟨⟨Z1375,(R (R (R Z6820 u35 35) u85 85) u99 99),Z1375,Z1375⟩,(R u48 Z2363 48),Z3460,Z5194⟩⟩⟩,⟨⟨⟨⟨Z184,Z5271,Z184,Z184⟩,⟨(R u32 Z1420 32),(R (R Z6895 u70 70) u71 71),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2428 112),Z3533⟩,⟨⟨Z588,Z5558,Z588,Z588⟩,⟨(R u32 Z1629 32),(R (R Z7179 u35 35) u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2749,Z3831⟩,⟨⟨Z993,Z5964,Z993,Z993⟩,⟨Z2030,(R (R Z7601 u35 35) u99 99),Z2030,Z2030⟩,(R u115 Z3034 115),Z4847⟩,⟨⟨(R u96 Z1235 96),(R (R Z6580 u35 35) u99 99),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2236 u99 99),Z3262,Z5066⟩⟩,⟨⟨⟨Z309,Z5362,Z309,Z309⟩,⟨Z1466,(R (R (R Z7006 u35 35) u70 70) u99 99),Z1466,Z1466⟩,(R u112 Z2472 112),Z3635⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5671,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1656 96),(R (R Z7264 u35 35) u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2795,Z3868⟩,⟨⟨Z1037,(R (R Z6056 u70 70) u85 85),Z1037,Z1037⟩,⟨(R u112 Z2074 112),(R (R Z7700 u35 35) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3105,Z4909⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z6735 u71 71),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,(R u112 Z2269 112),Z3335,Z5111⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5401,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1532 32),(R (R (R (R Z7073 u35 35) u71 71) u77 77) u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u115 (R u113 Z2605 113) 115),Z3710⟩,⟨⟨Z769,Z5761,Z769,Z769⟩,⟨Z1844,(R (R (R Z7402 u35 35) u77 77) u99 99),Z1844,Z1844⟩,Z2841,Z4734⟩,⟨⟨Z1121,Z6288,Z1121,Z1121⟩,⟨Z2159,(R (R Z7782 u35 35) u99 99),Z2159,Z2159⟩,(R Z3155 u117 117),Z4944⟩,⟨⟨Z1347,Z6775,Z1347,Z1347⟩,(R u101 Z2329 101),Z3433,Z5164⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5455,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1578 32),(R (R Z7117 u71 71) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u115 Z2662 115),Z3769⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5819,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1924,(R (R Z7513 u35 35) u99 99),Z1924,Z1924⟩,Z2988,Z4774⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R (R Z6415 u35 35) u99 99),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2182,Z3207,Z5017⟩,⟨⟨Z1389,Z6833,Z1389,Z1389⟩,(R u112 Z2377 112),Z3489,Z5202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5225,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1401,(R (R Z6851 u35 35) u99 99),Z1401,Z1401⟩,(R u112 Z2388 112),Z3509⟩,⟨⟨Z531,Z5505,Z531,Z531⟩,⟨(R u96 Z1600 96),(R (R (R Z7139 u35 35) u71 71) u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2674,Z3794⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5848,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u101 Z1951 101),(R (R Z7534 u35 35) u99 99),(R u101 Z1951 101),(R u101 Z1951 101)⟩,(R (R Z2997 u114 114) u121 121),Z4792⟩,⟨⟨Z1201,Z6444,Z1201,Z1201⟩,Z2187,Z3233,Z5032⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5300,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1432 32),(R (R (R Z6923 u35 35) u70 70) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2433 112),Z3560⟩,⟨⟨Z605,Z5570,Z605,Z605⟩,⟨(R u96 Z1643 96),(R (R Z7218 u35 35) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2757 u50 50),Z3849⟩,⟨⟨Z1016,Z6005,Z1016,Z1016⟩,⟨(R u48 Z2047 48),(R (R (R Z7634 u35 35) u85 85) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3075,Z4864⟩,⟨⟨(R u96 Z1244 96),Z6664,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2242,(R u112 (R u96 Z3300 96) 112),Z5078⟩⟩,⟨⟨⟨Z320,Z5376,Z320,Z320⟩,⟨Z1489,(R Z7049 u71 71),Z1489,Z1489⟩,(R u112 Z2477 112),Z3658⟩,⟨⟨(R (R Z718 u70 70) u77 77),Z5692,(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7323 u35 35) u99 99),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R Z2809 u51 51),Z3875⟩,⟨⟨Z1044,(R Z6100 u70 70),Z1044,Z1044⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7735 u35 35) u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3114,Z4917⟩,⟨⟨Z1317,(R Z6746 u71 71),Z1317,Z1317⟩,(R u112 Z2280 112),Z3380,Z5136⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5413,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),(R Z7091 u71 71),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2628,Z3738⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5772,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1860,(R (R (R Z7444 u35 35) u77 77) u99 99),Z1860,Z1860⟩,Z2870,Z4744⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z6332 u77 77),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2167,(R (R Z7788 u35 35) u99 99),Z2167,Z2167⟩,Z3179,Z4971⟩,⟨⟨Z1355,(R Z6787 u77 77),Z1355,Z1355⟩,(R Z2344 u77 77),Z3445,Z5174⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5234,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1408,(R (R Z6855 u35 35) u99 99),Z1408,Z1408⟩,(R u48 Z2405 48),Z3517⟩,⟨⟨Z557,Z5538,Z557,Z557⟩,⟨(R u96 Z1604 96),(R (R (R Z7143 u35 35) u71 71) u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u49 Z2688 49),Z3820⟩,⟨⟨(R u3 Z942 3),Z5862,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u101 Z1958 101),(R (R Z7538 u35 35) u99 99),(R u101 Z1958 101),(R u101 Z1958 101)⟩,Z3018,Z4802⟩,⟨⟨(R u32 Z1215 32),(R (R Z6498 u35 35) u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2218,Z3248,Z5043⟩⟩,⟨⟨⟨Z261,Z5330,Z261,Z261⟩,⟨(R u96 Z1446 96),(R (R (R (R Z6973 u35 35) u70 70) u85 85) u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2437 112),Z3572⟩,⟨⟨Z616,Z5583,Z616,Z616⟩,⟨(R u96 Z1647 96),(R (R (R Z7229 u35 35) u85 85) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2780,Z3856⟩,⟨⟨Z1023,(R (R Z6032 u70 70) u71 71),Z1023,Z1023⟩,⟨(R u112 Z2061 112),(R (R (R Z7655 u35 35) u85 85) u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3081,Z4881⟩,⟨⟨Z1255,Z6700,Z1255,Z1255⟩,(R u48 Z2249 48),Z3318,Z5086⟩⟩,⟨⟨⟨Z359,Z5389,Z359,Z359⟩,⟨(R Z1515 u77 77),(R (R Z7056 u71 71) u85 85),(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R u112 Z2482 112),Z3699⟩,⟨⟨(R Z723 u70 70),Z5713,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7364 u35 35) u99 99),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u115 Z2820 115),Z3879⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6160 u71 71),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7739 u35 35) u99 99),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3121,Z4927⟩,⟨⟨Z1335,(R (R Z6755 u35 35) u99 99),Z1335,Z1335⟩,(R u112 Z2287 112),Z3397,Z5149⟩⟩,⟨⟨⟨Z498,Z5422,Z498,Z498⟩,⟨(R u96 Z1558 96),(R Z7100 u71 71),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2648,Z3760⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5787,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1869 u99 99),(R (R (R Z7457 u35 35) u77 77) u99 99),(R Z1869 u99 99),(R Z1869 u99 99)⟩,Z2946,Z4752⟩,⟨⟨Z1151,(R Z6356 u85 85),Z1151,Z1151⟩,⟨Z2171,(R (R Z7792 u35 35) u99 99),Z2171,Z2171⟩,Z3184,Z4998⟩,⟨⟨Z1359,Z6804,Z1359,Z1359⟩,(R u48 Z2360 48),Z3452,Z5188⟩⟩⟩,⟨⟨⟨⟨Z159,Z5267,Z159,Z159⟩,⟨Z1412,(R (R (R Z6886 u70 70) u71 71) u77 77),Z1412,Z1412⟩,(R u48 Z2409 48),Z3524⟩,⟨⟨(R Z563 u67 67),Z5544,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1608 96),Z7174,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2734,Z3827⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5871,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u101 Z2006 101),(R (R Z7598 u35 35) u99 99),(R u101 Z2006 101),(R u101 Z2006 101)⟩,(R (R Z3025 u51 51) u57 57),Z4822⟩,⟨⟨(R u32 Z1221 32),(R (R Z6536 u35 35) u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2228,Z3252,Z5052⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5357,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1456 96),(R (R (R Z7003 u35 35) u70 70) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2468 48),Z3616⟩,⟨⟨Z628,Z5635,Z628,Z628⟩,⟨(R u96 Z1652 96),(R (R Z7259 u35 35) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2785 u114 114) u117 117),Z3862⟩,⟨⟨Z1031,(R Z6046 u70 70),Z1031,Z1031⟩,⟨(R u112 Z2070 112),(R (R (R Z7659 u35 35) u85 85) u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3101,Z4899⟩,⟨⟨Z1281,(R Z6725 u70 70),Z1281,Z1281⟩,(R u48 Z2259 48),Z3328,Z5105⟩⟩,⟨⟨⟨Z379,Z5395,Z379,Z379⟩,⟨(R u32 Z1520 32),(R Z7061 u71 71),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3706⟩,⟨⟨Z745,Z5751,Z745,Z745⟩,⟨Z1818,(R (R Z7369 u35 35) u99 99),Z1818,Z1818⟩,(R u115 Z2832 115),Z3883⟩,⟨⟨Z1105,Z6224,Z1105,Z1105⟩,⟨Z2145,(R (R Z7778 u35 35) u99 99),Z2145,Z2145⟩,Z3147,Z4938⟩,⟨⟨Z1341,Z6766,Z1341,Z1341⟩,(R Z2319 u37 37),Z3417,Z5155⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5429,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1573 32),(R (R Z7111 u71 71) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2652 u50 50) u51 51),Z3764⟩,⟨⟨Z883,Z5813,Z883,Z883⟩,⟨(R u101 (R u69 Z1906 69) 101),Z7491,(R u101 (R u69 Z1906 69) 101),(R u101 (R u69 Z1906 69) 101)⟩,(R (R Z2968 u50 50) u57 57),Z4766⟩,⟨⟨Z1164,Z6412,Z1164,Z1164⟩,⟨Z2178,(R (R Z7796 u35 35) u99 99),Z2178,Z2178⟩,Z3193,Z5013⟩,⟨⟨Z1376,(R Z6825 u85 85),Z1376,Z1376⟩,(R u48 Z2364 48),Z3462,Z5196⟩⟩⟩,⟨⟨⟨⟨Z185,Z5273,Z185,Z185⟩,⟨(R u32 Z1424 32),(R (R Z6898 u70 70) u71 71),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2429 112),Z3553⟩,⟨⟨Z590,Z5561,Z590,Z590⟩,⟨(R u32 Z1636 32),(R (R (R Z7193 u35 35) u77 77) u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2750,Z3832⟩,⟨⟨Z999,Z5977,Z999,Z999⟩,⟨(R u48 Z2035 48),(R (R Z7602 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u115 Z3042 115),Z4848⟩,⟨⟨(R u96 Z1236 96),(R (R Z6584 u35 35) u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2238,Z3264,Z5067⟩⟩,⟨⟨⟨Z310,Z5363,Z310,Z310⟩,⟨Z1483,(R (R (R Z7007 u35 35) u70 70) u99 99),Z1483,Z1483⟩,(R u112 Z2473 112),Z3637⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5679,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1657 96),(R (R Z7295 u77 77) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2796,Z3869⟩,⟨⟨Z1038,(R Z6080 u70 70),Z1038,Z1038⟩,⟨(R u112 Z2076 112),(R (R Z7701 u35 35) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3107,Z4911⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z6737 u71 71),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u112 Z2273 112),Z3337,Z5113⟩⟩,⟨⟨⟨Z459,Z5402,Z459,Z459⟩,⟨(R u32 Z1534 32),(R (R Z7075 u71 71) u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u115 (R u113 Z2612 113) 115),Z3712⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5764,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨Z1856,(R Z7404 u77 77),Z1856,Z1856⟩,Z2864,Z4735⟩,⟨⟨Z1134,(R Z6300 u77 77),Z1134,Z1134⟩,⟨Z2162,(R (R Z7783 u35 35) u99 99),Z2162,Z2162⟩,(R (R Z3156 u117 117) u121 121),Z4946⟩,⟨⟨Z1348,(R Z6779 u77 77),Z1348,Z1348⟩,(R u101 Z2332 101),Z3434,Z5165⟩⟩,⟨⟨⟨Z512,Z5459,Z512,Z512⟩,⟨(R u32 Z1579 32),(R (R (R Z7119 u35 35) u71 71) u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u115 Z2663 115),Z3771⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5833,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1937,(R (R Z7522 u35 35) u99 99),Z1937,Z1937⟩,Z2991,Z4785⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z6424,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,Z2183,Z3208,Z5019⟩,⟨⟨Z1390,(R (R Z6839 u35 35) u99 99),Z1390,Z1390⟩,(R u112 Z2378 112),Z3491,Z5204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5227,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1402,(R (R Z6852 u35 35) u99 99),Z1402,Z1402⟩,(R u112 Z2389 112),Z3510⟩,⟨⟨Z544,Z5508,Z544,Z544⟩,⟨(R u96 Z1601 96),(R (R (R Z7140 u35 35) u71 71) u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2680 u114 114),Z3799⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5849,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u101 Z1953 101),(R (R Z7535 u35 35) u99 99),(R u101 Z1953 101),(R u101 Z1953 101)⟩,(R Z2998 u114 114),Z4793⟩,⟨⟨(R u32 Z1206 32),Z6448,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2188,Z3234,Z5036⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5301,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1440 96),(R (R (R (R Z6937 u35 35) u70 70) u77 77) u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2434 112),Z3561⟩,⟨⟨Z606,Z5577,Z606,Z606⟩,⟨(R u96 Z1644 96),Z7220,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2759 u50 50),Z3852⟩,⟨⟨Z1017,Z6008,Z1017,Z1017⟩,⟨(R u48 Z2048 48),(R (R (R Z7643 u35 35) u85 85) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3077,Z4866⟩,⟨⟨(R u96 Z1245 96),Z6676,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2243 48),(R u112 (R u96 Z3306 96) 112),Z5080⟩⟩,⟨⟨⟨Z353,Z5378,Z353,Z353⟩,⟨Z1499,(R (R Z7053 u71 71) u77 77),Z1499,Z1499⟩,(R u112 Z2478 112),Z3672⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z5704,(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z7334 u35 35) u85 85) u99 99),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R Z2813 u51 51),Z3876⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z6112 u71 71) u77 77),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7736 u35 35) u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3115,Z4919⟩,⟨⟨Z1327,Z6748,Z1327,Z1327⟩,(R u112 Z2281 112),Z3393,Z5137⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5414,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1549 96),(R Z7096 u71 71),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2645,Z3756⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5775,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1863,(R (R (R Z7454 u35 35) u77 77) u99 99),Z1863,Z1863⟩,Z2879,Z4745⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z6336 u77 77),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z2168,(R (R Z7789 u35 35) u99 99),Z2168,Z2168⟩,Z3180,Z4975⟩,⟨⟨Z1356,Z6796,Z1356,Z1356⟩,(R u48 Z2349 48),Z3446,Z5176⟩⟩⟩,⟨⟨⟨⟨Z141,Z5248,Z141,Z141⟩,⟨Z1409,Z6863,Z1409,Z1409⟩,(R u48 Z2406 48),Z3519⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5540,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),(R (R (R Z7144 u35 35) u71 71) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u49 Z2692 49),Z3821⟩,⟨⟨(R u3 Z944 3),Z5865,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1962,(R (R (R Z7569 u35 35) u85 85) u99 99),Z1962,Z1962⟩,(R (R Z3020 u51 51) u57 57),Z4812⟩,⟨⟨(R u32 Z1216 32),Z6516,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2219,Z3249,Z5045⟩⟩,⟨⟨⟨Z262,Z5331,Z262,Z262⟩,⟨(R u96 Z1450 96),(R (R (R Z6983 u35 35) u70 70) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2456 48),Z3589⟩,⟨⟨Z617,Z5586,Z617,Z617⟩,⟨(R u96 Z1648 96),(R (R Z7239 u35 35) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2781 u114 114) u117 117),Z3859⟩,⟨⟨Z1027,(R Z6036 u70 70),Z1027,Z1027⟩,⟨(R u112 Z2064 112),(R (R (R Z7656 u35 35) u85 85) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3092,Z4883⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6704,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2253 48),Z3322,Z5088⟩⟩,⟨⟨⟨Z360,Z5390,Z360,Z360⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z7057 u71 71),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2483 112),Z3701⟩,⟨⟨Z724,Z5745,Z724,Z724⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z7365 u35 35) u99 99),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2821,Z3880⟩,⟨⟨Z1095,(R Z6176 u77 77),Z1095,Z1095⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7740 u35 35) u99 99),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3125,Z4929⟩,⟨⟨Z1336,Z6758,Z1336,Z1336⟩,Z2295,Z3399,Z5150⟩⟩,⟨⟨⟨Z501,Z5423,Z501,Z501⟩,⟨(R u96 Z1559 96),(R Z7101 u71 71),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R Z2649 u50 50) u51 51),Z3761⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5788,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1870,(R (R (R Z7458 u35 35) u77 77) u99 99),Z1870,Z1870⟩,Z2958,Z4758⟩,⟨⟨Z1160,(R (R Z6368 u35 35) u99 99),Z1160,Z1160⟩,⟨Z2172,(R (R Z7793 u35 35) u99 99),Z2172,Z2172⟩,Z3189,Z5000⟩,⟨⟨Z1360,Z6808,Z1360,Z1360⟩,(R u48 Z2361 48),Z3454,Z5189⟩⟩⟩,⟨⟨⟨⟨Z160,Z5269,Z160,Z160⟩,⟨(R u32 Z1418 32),(R (R (R (R Z6892 u35 35) u70 70) u71 71) u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2410 48),Z3525⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5547,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1624,Z7175,Z1624,Z1624⟩,Z2736,Z3828⟩,⟨⟨Z989,Z5872,Z989,Z989⟩,⟨(R u101 Z2017 101),(R (R Z7599 u35 35) u99 99),(R u101 Z2017 101),(R u101 Z2017 101)⟩,(R u115 Z3030 115),Z4824⟩,⟨⟨(R u96 Z1229 96),Z6548,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2231,Z3253,Z5053⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5359,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1457 96),(R (R (R Z7004 u35 35) u70 70) u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2469 48),Z3619⟩,⟨⟨Z634,Z5649,Z634,Z634⟩,⟨(R u96 Z1653 96),(R (R Z7260 u35 35) u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R Z2786 u114 114),Z3863⟩,⟨⟨Z1034,(R Z6048 u70 70),Z1034,Z1034⟩,⟨(R u112 Z2071 112),(R (R Z7688 u35 35) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3103,Z4900⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R Z6732 u71 71),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u48 Z2260 48),Z3331,Z5107⟩⟩,⟨⟨⟨Z398,Z5396,Z398,Z398⟩,⟨(R u32 Z1522 32),(R (R Z7069 u71 71) u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u115 (R u113 Z2602 113) 115),Z3707⟩,⟨⟨Z746,Z5752,Z746,Z746⟩,⟨Z1834,Z7387,Z1834,Z1834⟩,(R Z2837 u117 117),Z3886⟩,⟨⟨Z1114,(R (R Z6258 u35 35) u99 99),Z1114,Z1114⟩,⟨Z2146,(R (R Z7780 u35 35) u99 99),Z2146,Z2146⟩,(R (R Z3152 u117 117) u121 121),Z4940⟩,⟨⟨Z1342,(R (R Z6770 u35 35) u99 99),Z1342,Z1342⟩,(R u101 Z2326 101),Z3418,Z5158⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5430,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1574 32),(R (R Z7113 u71 71) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u115 Z2659 115),Z3765⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5815,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u101 (R u69 Z1912 69) 101),(R (R Z7492 u35 35) u99 99),(R u101 (R u69 Z1912 69) 101),(R u101 (R u69 Z1912 69) 101)⟩,(R (R Z2970 u50 50) u57 57),Z4767⟩,⟨⟨Z1167,(R (R Z6413 u35 35) u99 99),Z1167,Z1167⟩,Z2179,Z3202,Z5014⟩,⟨⟨Z1381,(R Z6828 u85 85),Z1381,Z1381⟩,(R u112 Z2375 112),Z3467,Z5198⟩⟩⟩,⟨⟨⟨⟨Z186,Z5288,Z186,Z186⟩,⟨(R u32 Z1426 32),(R (R Z6899 u70 70) u71 71),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2430 112),Z3555⟩,⟨⟨Z591,Z5562,Z591,Z591⟩,⟨(R u32 Z1638 32),Z7202,(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2754,Z3842⟩,⟨⟨Z1005,Z5980,Z1005,Z1005⟩,⟨(R u48 Z2038 48),(R (R Z7603 u35 35) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u115 Z3045 115),Z4860⟩,⟨⟨(R u96 Z1238 96),(R (R Z6592 u35 35) u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2239 u99 99),(R u48 (R u32 Z3274 32) 48),Z5069⟩⟩,⟨⟨⟨(R u3 Z317 3),Z5366,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1484,(R (R (R Z7008 u35 35) u70 70) u99 99),Z1484,Z1484⟩,(R u112 Z2474 112),Z3639⟩,⟨⟨Z676,Z5685,Z676,Z676⟩,⟨(R u96 Z1658 96),(R (R (R Z7298 u35 35) u77 77) u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2797,Z3870⟩,⟨⟨Z1039,(R Z6084 u70 70),Z1039,Z1039⟩,⟨Z2083,(R (R Z7702 u35 35) u99 99),Z2083,Z2083⟩,Z3108,Z4913⟩,⟨⟨Z1307,(R (R (R Z6739 u35 35) u71 71) u99 99),Z1307,Z1307⟩,(R u112 Z2274 112),Z3339,Z5114⟩⟩,⟨⟨⟨Z471,Z5404,Z471,Z471⟩,⟨(R u32 Z1535 32),(R (R Z7081 u71 71) u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u115 (R u113 Z2614 113) 115),Z3713⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5766,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨Z1857,(R (R (R Z7414 u35 35) u77 77) u99 99),Z1857,Z1857⟩,Z2865,Z4737⟩,⟨⟨Z1139,(R (R Z6304 u77 77) u85 85),Z1139,Z1139⟩,⟨Z2164,(R (R Z7784 u35 35) u99 99),Z2164,Z2164⟩,(R (R Z3157 u117 117) u121 121),Z4948⟩,⟨⟨Z1350,(R Z6780 u77 77),Z1350,Z1350⟩,Z2333,Z3436,Z5168⟩⟩,⟨⟨⟨Z518,Z5462,Z518,Z518⟩,⟨(R u32 Z1580 32),(R Z7127 u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u115 Z2664 115),Z3773⟩,⟨⟨Z920,Z5834,Z920,Z920⟩,⟨Z1943,Z7525,Z1943,Z1943⟩,(R (R Z2993 u114 114) u121 121),Z4788⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z6425,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,Z2184,Z3210,Z5028⟩,⟨⟨Z1397,Z6842,Z1397,Z1397⟩,(R u112 Z2385 112),Z3493,Z5206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5231,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1403,(R (R Z6853 u35 35) u99 99),Z1403,Z1403⟩,(R u112 Z2390 112),Z3512⟩,⟨⟨Z545,Z5534,Z545,Z545⟩,⟨(R u96 Z1602 96),(R (R (R Z7141 u35 35) u71 71) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u49 Z2682 49),Z3810⟩,⟨⟨Z936,Z5858,Z936,Z936⟩,⟨(R u101 Z1955 101),(R (R Z7536 u35 35) u99 99),(R u101 Z1955 101),(R u101 Z1955 101)⟩,Z2999,Z4795⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z6460 u35 35) u85 85) u99 99),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2189,Z3235,Z5038⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5308,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R (R (R Z6950 u35 35) u70 70) u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2435 112),Z3564⟩,⟨⟨Z612,Z5580,Z612,Z612⟩,⟨(R u96 Z1645 96),Z7221,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2774,Z3854⟩,⟨⟨Z1018,Z6012,Z1018,Z1018⟩,⟨(R u48 Z2050 48),(R (R (R Z7653 u35 35) u85 85) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3078,Z4875⟩,⟨⟨(R u96 Z1247 96),Z6680,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2247 48),(R u112 (R u96 Z3309 96) 112),Z5081⟩⟩,⟨⟨⟨Z356,Z5380,Z356,Z356⟩,⟨Z1505,(R Z7054 u71 71),Z1505,Z1505⟩,(R u112 Z2479 112),Z3677⟩,⟨⟨(R Z720 u77 77),Z5706,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7353 u35 35) u99 99),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u115 Z2818 115),Z3877⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R (R Z6134 u35 35) u71 71) u99 99),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2110,(R (R Z7737 u35 35) u99 99),Z2110,Z2110⟩,Z3119,Z4921⟩,⟨⟨Z1329,Z6750,Z1329,Z1329⟩,(R u112 Z2285 112),Z3394,Z5138⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5417,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1556 96),(R Z7097 u71 71),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2646,Z3758⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5784,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1865 u99 99),(R (R (R Z7455 u35 35) u77 77) u99 99),(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z2888,Z4747⟩,⟨⟨(R Z1147 u70 70),(R Z6340 u77 77),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2169,(R (R Z7790 u35 35) u99 99),Z2169,Z2169⟩,Z3181,Z4992⟩,⟨⟨Z1357,(R (R Z6797 u35 35) u99 99),Z1357,Z1357⟩,(R u48 Z2351 48),Z3447,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z5250,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1410,Z6880,Z1410,Z1410⟩,(R u48 Z2407 48),Z3521⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5541,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),(R Z7152 u71 71),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u49 Z2694 49),Z3823⟩,⟨⟨(R u3 Z953 3),Z5868,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1967,(R (R Z7579 u35 35) u99 99),Z1967,Z1967⟩,(R (R Z3021 u51 51) u57 57),Z4816⟩,⟨⟨(R u32 Z1218 32),Z6524,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2225,Z3250,Z5046⟩⟩,⟨⟨⟨Z263,Z5333,Z263,Z263⟩,⟨(R u96 Z1451 96),(R (R (R Z6992 u35 35) u70 70) u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2457 48),Z3613⟩,⟨⟨Z621,Z5597,Z621,Z621⟩,⟨(R u96 Z1649 96),(R (R Z7248 u35 35) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2782 u114 114) u117 117),Z3860⟩,⟨⟨Z1029,(R Z6040 u70 70),Z1029,Z1029⟩,⟨(R u112 Z2065 112),(R (R (R Z7657 u35 35) u85 85) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3099,Z4885⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6715 u70 70),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2254 48),Z3324,Z5091⟩⟩,⟨⟨⟨Z366,Z5391,Z366,Z366⟩,⟨(R (R Z1517 u77 77) u85 85),(R Z7058 u71 71),(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,(R u112 Z2484 112),Z3703⟩,⟨⟨Z735,Z5746,Z735,Z735⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7366 u35 35) u99 99),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u115 Z2830 115),Z3881⟩,⟨⟨Z1101,Z6212,Z1101,Z1101⟩,⟨Z2136,Z7768,Z2136,Z2136⟩,(R Z3130 u57 57),Z4935⟩,⟨⟨Z1338,(R Z6764 u77 77),Z1338,Z1338⟩,Z2314,Z3412,Z5151⟩⟩,⟨⟨⟨Z504,Z5426,Z504,Z504⟩,⟨(R u96 Z1560 96),(R Z7103 u71 71),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2650 u50 50) u51 51),Z3762⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5800,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u101 Z1899 101),(R (R (R Z7459 u35 35) u77 77) u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2959,Z4761⟩,⟨⟨Z1161,Z6384,Z1161,Z1161⟩,⟨Z2176,(R (R Z7794 u35 35) u99 99),Z2176,Z2176⟩,Z3191,Z5001⟩,⟨⟨Z1374,(R (R Z6809 u35 35) u99 99),Z1374,Z1374⟩,(R u48 Z2362 48),Z3456,Z5192⟩⟩⟩,⟨⟨⟨⟨Z161,Z5270,Z161,Z161⟩,⟨(R u32 Z1419 32),(R (R Z6894 u70 70) u71 71),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2411 48),Z3528⟩,⟨⟨Z565,Z5549,Z565,Z565⟩,⟨(R u32 Z1628 32),(R Z7176 u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2748,Z3829⟩,⟨⟨Z992,(R Z5956 u70 70),Z992,Z992⟩,⟨(R (R Z2028 u71 71) u99 99),(R (R Z7600 u35 35) u99 99),(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,(R u115 Z3033 115),Z4846⟩,⟨⟨(R u96 Z1232 96),Z6552,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2234,Z3258,Z5061⟩⟩,⟨⟨⟨Z308,Z5361,Z308,Z308⟩,⟨(R u96 Z1458 96),(R (R (R Z7005 u35 35) u70 70) u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2471 48),Z3632⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5666,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1654 96),(R (R Z7262 u35 35) u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2787,Z3866⟩,⟨⟨Z1036,(R Z6052 u70 70),Z1036,Z1036⟩,⟨(R u112 Z2073 112),(R (R Z7699 u35 35) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3104,Z4904⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z6734 u71 71),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,(R u48 Z2261 48),Z3333,Z5108⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5399,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1523 32),(R (R (R Z7070 u71 71) u77 77) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u115 (R u113 Z2603 113) 115),Z3708⟩,⟨⟨Z749,Z5760,Z749,Z749⟩,⟨(R Z1843 u35 35),Z7394,(R Z1843 u35 35),(R Z1843 u35 35)⟩,Z2840,Z4733⟩,⟨⟨Z1116,Z6284,Z1116,Z1116⟩,⟨Z2156,(R (R Z7781 u35 35) u99 99),Z2156,Z2156⟩,(R (R Z3153 u117 117) u121 121),Z4941⟩,⟨⟨Z1343,Z6773,Z1343,Z1343⟩,Z2327,Z3420,Z5163⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5453,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1577 32),(R (R Z7115 u71 71) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u115 Z2660 115),Z3767⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5816,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R (R Z7503 u35 35) u85 85) u99 99),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,(R (R Z2971 u50 50) u57 57),Z4768⟩,⟨⟨Z1168,(R (R Z6414 u35 35) u99 99),Z1168,Z1168⟩,Z2180,Z3206,Z5015⟩,⟨⟨Z1388,(R (R Z6830 u35 35) u99 99),Z1388,Z1388⟩,(R u112 Z2376 112),Z3488,Z5201⟩⟩⟩,⟨⟨⟨⟨Z187,Z5291,Z187,Z187⟩,⟨(R u32 Z1430 32),(R Z6919 u70 70),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2431 112),Z3557⟩,⟨⟨Z593,Z5564,Z593,Z593⟩,⟨(R u32 Z1640 32),(R (R Z7206 u35 35) u99 99),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R Z2755 u50 50),Z3847⟩,⟨⟨Z1014,(R (R Z5994 u35 35) u99 99),Z1014,Z1014⟩,⟨(R u48 Z2039 48),(R (R Z7604 u35 35) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3052,Z4861⟩,⟨⟨(R u96 Z1241 96),Z6644,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2240 u99 99),(R u48 (R u32 Z3280 32) 48),Z5071⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5374,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1485,(R Z7037 u71 71),Z1485,Z1485⟩,(R u112 Z2475 112),Z3641⟩,⟨⟨Z694,Z5689,Z694,Z694⟩,⟨Z1712,(R Z7303 u77 77),Z1712,Z1712⟩,Z2807,Z3873⟩,⟨⟨Z1040,(R Z6088 u70 70),Z1040,Z1040⟩,⟨Z2084,(R (R Z7704 u35 35) u99 99),Z2084,Z2084⟩,Z3109,Z4914⟩,⟨⟨Z1315,(R Z6742 u71 71),Z1315,Z1315⟩,(R u112 Z2275 112),Z3341,Z5132⟩⟩,⟨⟨⟨Z472,Z5406,Z472,Z472⟩,⟨(R u96 Z1546 96),(R (R (R Z7086 u35 35) u71 71) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u115 (R u113 Z2616 113) 115),Z3715⟩,⟨⟨(R Z773 u77 77),Z5768,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1858,(R (R (R (R Z7425 u35 35) u77 77) u85 85) u99 99),Z1858,Z1858⟩,Z2866,Z4741⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R Z6308 u77 77),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z2165,(R (R Z7786 u35 35) u99 99),Z2165,Z2165⟩,Z3158,Z4950⟩,⟨⟨Z1351,(R Z6783 u77 77),Z1351,Z1351⟩,(R u101 Z2335 101),Z3437,Z5170⟩⟩,⟨⟨⟨Z519,Z5480,Z519,Z519⟩,⟨(R u32 Z1582 32),(R (R (R Z7128 u35 35) u71 71) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2671,Z3774⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5839,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1946 u37 37),(R (R Z7532 u35 35) u99 99),(R Z1946 u37 37),(R Z1946 u37 37)⟩,(R (R Z2994 u114 114) u121 121),Z4789⟩,⟨⟨(R Z1199 u71 71),Z6432,(R Z1199 u71 71),(R Z1199 u71 71)⟩,Z2185,Z3211,Z5029⟩,⟨⟨Z1398,(R (R Z6849 u35 35) u99 99),Z1398,Z1398⟩,(R u112 Z2386 112),Z3495,Z5208⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19153 ok19153)
