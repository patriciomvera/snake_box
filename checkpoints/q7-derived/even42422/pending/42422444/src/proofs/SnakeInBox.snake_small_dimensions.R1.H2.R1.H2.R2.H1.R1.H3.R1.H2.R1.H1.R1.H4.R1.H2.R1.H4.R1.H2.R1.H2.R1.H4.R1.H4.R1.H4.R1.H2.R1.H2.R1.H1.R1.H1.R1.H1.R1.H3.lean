import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23169 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 1135014318682636312) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 8855392028460266979400) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 1044926379994693654) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011328954544) (lf 9076897071433748742214) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 113811198713999) (lf 7822320286348798918672) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622825) (lf 8560054936911655288840) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951430) (lf 1126034055449444374) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 114852675792889672121417788)) (node (node (lf 2080612379) (lf 9298122867041077215256) (lf 2080612379) (lf 2080612379)) (node (lf 1548473) (lf 7453250294686092181516) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 7748524314949199642662) (lf 16980353229) (lf 16980353229)) (lf 3490077)) (node (node (lf 127004935774343) (lf 7600959365160463040542) (lf 127004935774343) (lf 127004935774343)) (node (lf 1486246157188956235) (lf 8560181040999756775438) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15638257831) (lf 945866977925742642) (lf 15638257831) (lf 15638257831)) (lf 3440993))) (node (node (node (lf 1188972293469110281) (lf 900827140340645946) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702673) (lf 78068681285646) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 108856349179926) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936101522781667380) (lf 129756465823826) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 97316511015053) (lf 6420169582758764707864) (lf 97316511015053) (lf 97316511015053)) (node (lf 1126004373065261226) (lf 7453376393276635529224) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16711885013) (lf 9224137733462011756570) (lf 16711885013) (lf 16711885013)) (lf 14093889002893308837950)) (node (node (lf 981886983952621706) (lf 7822176177757792567324) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 954875284611965122) (lf 9224263826554996965388) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114587351) (lf 945849385739501610) (lf 17114587351) (lf 17114587351)) (lf 3309867)) (node (node (lf 15637749927) (lf 7600959370658021179432) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 747678904554274836) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 1108013059601662002) (lf 136905372803241) (lf 136905372803241)) (lf 3309933))) (node (node (node (lf 13624270987) (lf 5756068777307456864272) (lf 13624270987) (lf 13624270987)) (node (lf 12685058197) (lf 8707493781512778776584) (lf 12685058197) (lf 12685058197)) (node (lf 121510330785941) (lf 1126007667169984534) (lf 121510330785941) (lf 121510330785941)) (lf 1144050661371723958)) (node (node (lf 679987) (lf 9371657641756916432920) (lf 679987) (lf 679987)) (node (lf 12684992669) (lf 639588114377064460) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439131) (lf 9002902905366661087258) (lf 121510733439131) (lf 121510733439131)) (lf 3219847)) (node (node (lf 17044242358287) (lf 7896107269240841109532) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486466154191170060422) (lf 909805195020648462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1777873) (lf 9002920928561263624234) (lf 1777873) (lf 1777873)) (lf 3375425)) (node (node (lf 102815948431499) (lf 9371909852132142661672) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854107422429315212) (lf 765693303869227028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 9002902928456405270596) (lf 15906726091) (lf 15906726091)) (lf 3424633))) (node (node (node (lf 918820095555379338) (lf 9297861653864642740240) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107989974287311014) (lf 1062924286098063368) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9003002018649834291348) (lf 14093533206) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 68727732068411)) (node (node (lf 30238650343447) (lf 9371765728147973521432) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 1062926485121318924) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 93469628776486) (lf 6241869909) (lf 6241869909)) (lf 3326221)) (node (node (lf 12148121769) (lf 9372080982320913285148) (lf 12148121769) (lf 12148121769)) (node (lf 128107668906183) (lf 8707628892800135020558) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908965) (lf 909834881834975282) (lf 1908965) (lf 1908965)) (lf 3490121)) (node (node (lf 103915460059277) (lf 9298239972726016966702) (lf 103915460059277) (lf 103915460059277)) (node (lf 936862535504150670) (lf 84665750994966) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104127590573) (lf 7748542346939895201862) (lf 139104127590573) (lf 139104127590573)) (lf 3441023)))) (node (node (node (node (lf 9597689991) (lf 1135014318951071772) (lf 9597689991) (lf 9597689991)) (node (lf 855780697969082510) (lf 8855365009061525962828) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 16174948553) (lf 93461844148246) (lf 16174948553) (lf 16174948553)) (node (lf 7852679251) (lf 8707908148962381332554) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600770206283894702214) (lf 7600977371862391160848) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 67623924949035) (lf 882780298319118344) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901719) (lf 7305658335394219212826) (lf 8120901719) (lf 8120901719)) (lf 139105067245757)) (node (node (lf 6107144219) (lf 9372026936926361485336) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 909804095509250060) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 8560235097389424853030) (lf 6376087631) (lf 6376087631)) (lf 3490079)) (node (node (lf 1035927981531660455) (lf 7822347315643144585246) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8043708269824413548682) (lf 9224263827654508593166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 1098989367538040882) (lf 1908841) (lf 1908841)) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 1135014320964337722) (lf 92918464454791) (lf 92918464454791)) (node (lf 16174686381) (lf 891806193365336106) (lf 16174686381) (lf 16174686381)) (node (lf 119861130453186) (lf 129749620244502) (lf 119861130453186) (lf 119861130453186)) (node (lf 1135043461982748852) (lf 9224471030620763357266) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7674638256168252850316) (lf 7895909108658213191704) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124085) (lf 8560199052099731406856) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 945840589646479386) (lf 16711884953) (lf 16711884953)) (lf 140204310257855)) (node (node (lf 85837127663781805736280076) (lf 7600842270470639566876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 127552744914956) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 1098971775351799850) (lf 778333) (lf 778333)) (lf 3522863)) (node (node (lf 128104447402121) (lf 7600977385056530694184) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629963) (lf 891794094777614356) (lf 130306960629963) (lf 130306960629963)) (node (lf 8855486620552901755048) (lf 1126029657402867762) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408241))) (node (node (node (lf 7453250302387237781643) (lf 7600743184681767469072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 7231763262812585050120) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 1062958370958917654) (lf 134704738771141) (lf 134704738771141)) (lf 113643749955258445950943320)) (node (node (lf 3557007381) (lf 9371702677753190219800) (lf 3557007381) (lf 3557007381)) (node (lf 4228341815) (lf 8559928838321111941132) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 8707809043382299934746) (lf 122610245066955) (lf 122610245066955)) (lf 3449251)) (node (node (lf 122608365592719) (lf 9298077833243826683932) (lf 122608365592719) (lf 122608365592719)) (node (lf 48933166964805) (lf 1098956382188781582) (lf 48933166964805) (lf 48933166964805)) (node (lf 942187) (lf 9002956957358282653738) (lf 942187) (lf 942187)) (lf 3547567)) (node (node (lf 1053944579064430763) (lf 7600959373956556062766) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 43435743043599) (lf 1044916484390141972) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 8707773037675025088580) (lf 15772246187) (lf 15772246187)) (lf 3244411))) (node (node (node (lf 25840603766799) (lf 7379454313390888255504) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 693629112761401352) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 15570108438) (lf 47834326425623) (lf 47834326425623)) (lf 140204578660539)) (node (node (lf 47832447049751) (lf 8855337958876459368472) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325167) (lf 7305604284502109274124) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 945847186716246054) (lf 8389369941) (lf 8389369941)) (lf 3440913)) (node (node (lf 125356406571176) (lf 7895963155152276619294) (lf 125356406571176) (lf 125356406571176)) (node (lf 128107668906181) (lf 891790796242960398) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 13153894450) (lf 16443547845) (lf 16443547845)) (lf 3244363)) (node (node (lf 130304007577741) (lf 9298086854736732602422) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465229) (lf 1044919782924828694) (lf 5436465229) (lf 5436465229)) (node (lf 8855504637150434525356) (lf 9002920943954426413126) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 878285499884830736)))) (node (node (node (node (lf 13355835527) (lf 878297596123529256) (lf 13355835527) (lf 13355835527)) (node (lf 3288719401) (lf 7896161339924160348238) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 945849385739436054) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 9224416983027188301898) (lf 7986896947) (lf 7986896947))) (node (node (lf 7600842271574514024582) (lf 9298086833846011674640) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103916399583387) (lf 1044909887320375304) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901705) (lf 765696602404110362) (lf 8120901705) (lf 8120901705)) (lf 9445872513900345131228)) (node (node (lf 120407194837147) (lf 7600770212876601507868) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 9395650572) (lf 1613893) (lf 1613893)) (node (lf 8523604047) (lf 129753513033766) (lf 8523604047) (lf 8523604047)) (lf 3309863)) (node (node (lf 1384489) (lf 7822203205952626606120) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9002956941965119864846) (lf 1679437) (lf 1679437)) (node (lf 13282160193960348811304) (lf 1062964968028782642) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3260771))) (node (node (node (lf 900812294652502150) (lf 963882483530252364) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 32439284441139) (lf 1318962) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 137447141163030) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 137454792163436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 221205) (lf 6198817661073102192664) (lf 221205) (lf 221205)) (node (lf 8389107741) (lf 8560235080896750436360) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195851) (lf 1098962979258777626) (lf 67626341195851) (lf 67626341195851)) (lf 1056895)) (node (node (lf 103914386137229) (lf 9371729701549977747484) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468220762757857351) (lf 7231790287708884205582) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056849) (lf 9224254835848416624682) (lf 1056849) (lf 1056849)) (lf 3522871)) (node (node (lf 15637881001) (lf 9298086847040151207976) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323533) (lf 9932292116) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925227) (lf 1108019656671526962) (lf 1925227) (lf 1925227)) (lf 3506545))) (node (node (node (lf 1207006483456327693) (lf 9297843639466133225488) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 65424633159703) (lf 666607513118081032) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 1126008766681628694) (lf 121510330671253) (lf 121510330671253)) (lf 136905775456441)) (node (node (lf 99516339658901) (lf 8855220865286147522584) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341879) (lf 666609714020384780) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356763) (lf 129752707727386) (lf 138003676356763) (lf 138003676356763)) (lf 3178761)) (node (node (lf 270367) (lf 7896161312436369653788) (lf 270367) (lf 270367)) (node (lf 48933166948361) (lf 7305604285601620901902) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876163) (lf 129753781469226) (lf 1876163) (lf 1876163)) (lf 3293509)) (node (node (lf 1417261) (lf 7822347324439237607470) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 1125981278890770452) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314408012) (lf 115461874925636) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3416479))) (node (node (node (lf 1216014782356914191) (lf 7379481334988652527632) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639157) (lf 84671522357256) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 15838576662) (lf 122609976631495) (lf 122609976631495)) (lf 1144052860663316666)) (node (node (lf 84628054252200188107194376) (lf 8855364980474223640600) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 466993) (lf 747674507313201164) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 1107976775717503014) (lf 8389369885) (lf 8389369885)) (lf 3375385)) (node (node (lf 1368103) (lf 9297942726354516951070) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 1062927584633176078) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986815079) (lf 909835981346619442) (lf 7986815079) (lf 7986815079)) (lf 3457359)) (node (node (lf 130304812884109) (lf 9298113876334496874550) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448841) (lf 1107970178647539734) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 115462009143366) (lf 1974385) (lf 1974385)) (lf 878301992559493136)))) (node (node (node (node (lf 22541666230281) (lf 1135014320159031342) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703081) (lf 8855401042256591503444) (lf 7583703081) (lf 7583703081)) (node (lf 6107603027) (lf 1098971775351734294) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 137452510462026) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072140) (lf 9371900831738748370960) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001528610987) (lf 1107960283043086344) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384969) (lf 8707628899397204787226) (lf 14564384969) (lf 14564384969)) (lf 9445872510601273245884)) (node (node (lf 837756402579759242) (lf 9297870667660967264284) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 178126521434181) (lf 7748524300655548481548) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070927) (lf 9224480013630762303526) (lf 14967070927) (lf 14967070927)) (lf 3522857)) (node (node (lf 10920940896786848227336) (lf 7822239234749645635624) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 59929625468997) (lf 135249460641806) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835915977) (lf 1126015363751493682) (lf 136904835915977) (lf 136904835915977)) (lf 3211625))) (node (node (node (lf 11476770955) (lf 1135023667417153620) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 6124949611188743929864) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 1062957271447273494) (lf 134704738771155) (lf 134704738771155)) (lf 136905775440087)) (node (node (lf 417815) (lf 7822131139562495524888) (lf 417815) (lf 417815)) (node (lf 16980091067) (lf 129751499767816) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 107762474844186) (lf 67626072629275) (lf 67626072629275)) (lf 2105599)) (node (node (lf 8117288054694580748428) (lf 9297978754052024352796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393167559) (lf 765690004797308942) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 9224263843047671382058) (lf 1827033) (lf 1827033)) (lf 3473723)) (node (node (lf 1342130966965354539) (lf 9298113868637915480104) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8707854109071898132676) (lf 7231817312605183361044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8255266891) (lf 7748524331441874059332) (lf 8255266891) (lf 8255266891)) (lf 3162487))) (node (node (node (lf 95118293049483) (lf 7379400270195359711248) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802505322663) (lf 74770146312200) (lf 135802505322663) (lf 135802505322663)) (node (lf 8117540287063797563540) (lf 1098989367538040854) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445854497302812229816)) (node (node (lf 116558702772373) (lf 7822239225953552613400) (lf 116558702772373) (lf 116558702772373)) (node (lf 12819325111) (lf 882782497342144524) (lf 12819325111) (lf 12819325111)) (node (lf 138003407790235) (lf 9076897047244492931098) (lf 138003407790235) (lf 138003407790235)) (lf 3195149)) (node (node (lf 1319071) (lf 9371900838335818137628) (lf 1319071) (lf 1319071)) (node (lf 119310502125765) (lf 91268994875406) (lf 119310502125765) (lf 119310502125765)) (node (lf 128658297356482) (lf 137450362978346) (lf 128658297356482) (lf 128658297356482)) (lf 3227975)) (node (node (lf 130304007577771) (lf 8855392014166615818286) (lf 130304007577771) (lf 130304007577771)) (node (lf 122609439694991) (lf 129752305074196) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057873069) (lf 134153572876356) (lf 132507057873069) (lf 132507057873069)) (lf 3539325))) (node (node (node (lf 113809185431691) (lf 7822239221555506102288) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416622761) (lf 91268592222216) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 16375513110) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727732084845)) (node (node (lf 972878685320454292) (lf 8855392002071987912728) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 96718788214909369626001440) (lf 9002758782482003574796) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 8560172046994641551398) (lf 14832853149) (lf 14832853149)) (lf 3522841)) (node (node (lf 1324114369164197927) (lf 7822239229252087496734) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 50033081294923) (lf 1125977980355887118) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986798631) (lf 13288128562) (lf 7986798631) (lf 7986798631)) (lf 3473755)) (node (node (lf 11142112670088899641358) (lf 7822347338732888768584) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965201) (lf 882796790993436694) (lf 7583965201) (lf 7583965201)) (node (lf 132507057856721) (lf 129755660517446) (lf 132507057856721) (lf 132507057856721)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 1597575) (lf 878304192388087836) (lf 1597575) (lf 1597575)) (node (lf 105015105904783) (lf 9298113886230101524552) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432137) (lf 1062940778772611094) (lf 14027432137) (lf 14027432137)) (node (lf 9445818463007429755056) (lf 9224471024023693590598) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 96217938911367) (lf 7896107262643771342864) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622809) (lf 93467615510536) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 1126035154961088534) (lf 1777753) (lf 1777753)) (lf 114852675792886373586534460)) (node (node (lf 32437673631771) (lf 9371909843336049639448) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548465) (lf 9224137725765430362124) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 8560181054193896308774) (lf 14832738461) (lf 14832738461)) (lf 3522845)) (node (node (lf 100617059360903) (lf 7822320294045380313118) (lf 100617059360903) (lf 100617059360903)) (node (lf 1486246157188972619) (lf 8707754993589701623822) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16577781959) (lf 1044946171204288562) (lf 16577781959) (lf 16577781959)) (lf 3473761))) (node (node (node (lf 1188989886728896521) (lf 918841538850160698) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686383) (lf 78073983025166) (lf 16174686383) (lf 16174686383)) (node (lf 981902380739748034) (lf 111055640870934) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905641074869) (lf 134154512400466) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697059469) (lf 6715317487938654404632) (lf 114908697059469) (lf 114908697059469)) (node (lf 1126004373065261210) (lf 7748524298456525225992) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 882790193923768346) (lf 14564368537) (lf 14564368537)) (lf 140204578889951)) (node (node (lf 1286173) (lf 7895963154052764991516) (lf 1286173) (lf 1286173)) (node (lf 1026932878649893058) (lf 8707773006888699510796) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967038111) (lf 1044928579018047530) (lf 14967038111) (lf 14967038111)) (lf 3326251)) (node (node (lf 97318121824393) (lf 7896107275837910876200) (lf 97318121824393) (lf 97318121824393)) (node (lf 121509793849541) (lf 765693303332192276) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789159081) (lf 1126027458379579442) (lf 132506789159081) (lf 132506789159081)) (lf 3342701))) (node (node (node (lf 11476885643) (lf 5829855753602429288464) (lf 11476885643) (lf 11476885643)) (node (lf 16443220149) (lf 5682236760618164142088) (lf 16443220149) (lf 16443220149)) (node (lf 134704470319301) (lf 909835981346619414) (lf 134704470319301) (lf 134704470319301)) (lf 1117028512710705334)) (node (node (lf 1220629) (lf 6715371531134182948888) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 6272532573176966791180) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139083) (lf 9224263834251578359834) (lf 138003542139083) (lf 138003542139083)) (lf 3252619)) (node (node (lf 86441664369572614550765582) (lf 8855337961075482624028) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8486466157489704943750) (lf 1044913185855029262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445732885817342951584) (lf 9076707904856236048426) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408193)) (node (node (lf 129204227498123) (lf 9298239969427482083368) (lf 129204227498123) (lf 129204227498123)) (node (lf 8707854109071898083468) (lf 882786895388885012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 9076689904751377694788) (lf 15906726059) (lf 15906726059)) (lf 3449251))) (node (node (node (lf 918828891648401546) (lf 6198817656675055681552) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135252682399910) (lf 9126985736) (lf 135252682399910) (lf 135252682399910)) (node (lf 1761367) (lf 1108000964973576214) (lf 1761367) (lf 1761367)) (lf 68727731871803)) (node (node (lf 47830836387863) (lf 7600959361861928157208) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292319) (lf 9395421196) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 882796790993535014) (lf 6241869901) (lf 6241869901)) (lf 3211535)) (node (node (lf 15369347241) (lf 6715371534432717832222) (lf 15369347241) (lf 15369347241)) (node (lf 128106595147913) (lf 93468018163726) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 945863679390810162) (lf 16443613413) (lf 16443613413)) (lf 3539273)) (node (node (lf 130303739125901) (lf 9372026949020989390894) (lf 130303739125901) (lf 130303739125901)) (node (lf 999913480378695822) (lf 882790193923571734) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104127393965) (lf 8560199086184591867974) (lf 139104127393965) (lf 139104127393965)) (lf 3473791)))) (node (node (node (node (lf 11208302727) (lf 878294296917508126) (lf 11208302727) (lf 11208302727)) (node (lf 855780697969049742) (lf 9150512914241415659596) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399313) (lf 882798990016725014) (lf 14027399313) (lf 14027399313)) (node (lf 7852679219) (lf 127556905664586) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 7822347307946563190800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67623924949019) (lf 891787497708077064) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 7748380193164053757978) (lf 5973401625) (lf 5973401625)) (lf 139105067180253)) (node (node (lf 3959676955) (lf 9372080980121890029592) (lf 3959676955) (lf 3959676955)) (node (lf 1630403) (lf 945832893065084940) (lf 1630403) (lf 1630403)) (node (lf 6376054863) (lf 8707809049979369701414) (lf 6376054863) (lf 6376054863)) (lf 3522847)) (node (node (lf 1035923583082487942) (lf 7896161313535881281566) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8634004080183119200394) (lf 111060204470286) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642313) (lf 1107996566926999602) (lf 66528037642313) (lf 66528037642313)) (lf 3162467))) (node (node (node (lf 92919001325703) (lf 954873085252239432) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879653521) (lf 11408850977) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 409622) (lf 1744981) (lf 1744981)) (node (lf 1117027413064843444) (lf 129757942218856) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 7674638256168252850312) (lf 8855139800492854706200) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 8707773004689676255240) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 1044919782925025306) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 1153061709118619870)) (node (node (lf 86322065875085) (lf 7822203199355556839452) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 129751768203276) (lf 47834058006599) (lf 47834058006599)) (node (lf 778273) (lf 1125993373518676010) (lf 778273) (lf 778273)) (lf 3391797)) (node (node (lf 11879653513) (lf 7822347321140702724136) (lf 11879653513) (lf 11879653513)) (node (lf 121509793849485) (lf 909808493555531796) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150634525732254580904) (lf 16375513138) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3441009))) (node (node (node (lf 1155085) (lf 7822104113566684741648) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 7305550239107557474312) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 13288128534) (lf 119311307415701) (lf 119311307415701)) (lf 136905775554793)) (node (node (lf 5704491029) (lf 7600842268271616311320) (lf 5704491029) (lf 5704491029)) (node (lf 4228341807) (lf 78074720927756) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 115459056353306) (lf 138003676356819) (lf 138003676356819)) (lf 3482023)) (node (node (lf 999903581619609754) (lf 7822347314543632957468) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 57729259987013) (lf 1125977980355657742) (lf 57729259987013) (lf 57729259987013)) (node (lf 194621209395302) (lf 127554758180906) (lf 194621209395302) (lf 194621209395302)) (lf 3178821)) (node (node (lf 1053937981860438154) (lf 7822320302841473335342) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12322848423588720623630) (lf 9932521492) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1126029664986939562) (lf 111063828348996) (lf 1126029664986939562) (lf 1126029664986939562)) (lf 3277179))) (node (node (node (lf 43432789811215) (lf 7600815242275805528080) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825541145) (lf 7231817306008113594376) (lf 3825541145) (lf 3825541145)) (node (lf 65426780905495) (lf 1099005860212703254) (lf 65426780905495) (lf 65426780905495)) (lf 138004481663163)) (node (node (lf 1253401) (lf 9298059816646293913624) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 7453178237092054122508) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 1044926379994791974) (lf 6241820701) (lf 6241820701)) (lf 3457297)) (node (node (lf 15302230184) (lf 9297915704756752678942) (lf 15302230184) (lf 15302230184)) (node (lf 128106595131529) (lf 909805195020877838) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007269) (lf 1098986069003108402) (lf 2007269) (lf 2007269)) (lf 3293515)) (node (node (lf 12684992653) (lf 9371873831031705026614) (lf 12684992653) (lf 12684992653)) (node (lf 5436465225) (lf 1062934181702746134) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368015970476) (lf 9076707920249398837318) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 878287698908119056)))) (node (node (node (node (lf 13356032135) (lf 900827139132686376) (lf 13356032135) (lf 13356032135)) (node (lf 3288719377) (lf 8855392031758801862734) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 1044928579017981974) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332435) (lf 129755928952906) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187857) (lf 7896161305839299887120) (lf 1187857) (lf 1187857)) (node (lf 138001394393259) (lf 1062924286098292744) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973286937) (lf 7231889373497756303386) (lf 5973286937) (lf 5973286937)) (lf 9445872513900345131196)) (node (node (lf 120407060603019) (lf 7822131141761518780444) (lf 120407060603019) (lf 120407060603019)) (node (lf 46734412161093) (lf 1098955282677383180) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 134151559610406) (lf 6375989279) (lf 6375989279)) (lf 3326247)) (node (node (lf 57727112241161) (lf 9297942731852075089960) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 127552879132686) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282196222757367775272) (lf 14093533234) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3309923))) (node (node (node (lf 900812294652559497) (lf 1135019269370642508) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3959873587) (lf 2105394) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 891820483057057814) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113038991888536552793096246) (lf 137455463252086) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 417813) (lf 6420178589958019465240) (lf 417813) (lf 417813)) (node (lf 12685107381) (lf 115457848393736) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 1107970178647736346) (lf 67626072694859) (lf 67626072694859)) (lf 1056893)) (node (node (lf 121506572181645) (lf 7822239228152575868956) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468229558850879559) (lf 7453151216593801478158) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 663585) (lf 7453376411968333201450) (lf 663585) (lf 663585)) (lf 3277113)) (node (node (lf 15637749897) (lf 9371873823335123632168) (lf 15637749897) (lf 15637749897)) (node (lf 130306960629957) (lf 1098959680723664916) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255283307) (lf 1126034055449444402) (lf 8255283307) (lf 8255283307)) (lf 3539313))) (node (node (node (lf 1207006484530069517) (lf 5829873768000938803216) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 93696104730989123407757334) (lf 666607514997129224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206549) (lf 945866977925742614) (lf 134705007206549) (lf 134705007206549)) (lf 136905641238745)) (node (node (lf 117110136316053) (lf 9297942723055982067736) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243487) (lf 693631310174011404) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855819) (lf 9224434971037418749978) (lf 138003407855819) (lf 138003407855819)) (lf 3211529)) (node (node (lf 270365) (lf 8043735265026314502172) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 84671925010446) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 9224434979833511772202) (lf 1925351) (lf 1925351)) (lf 3342661)) (node (node (lf 59926403964941) (lf 9298086850338686091310) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858267791) (lf 7305793440084505690132) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314407980) (lf 9002956971651933814852) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3441021))) (node (node (node (lf 1216014783430656015) (lf 7822203192758487072784) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639145) (lf 9224065665972369047560) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 1099008059235991574) (lf 135804653068499) (lf 135804653068499)) (lf 1135045110511911098)) (node (node (lf 101715094446217) (lf 9298086838244058185752) (lf 101715094446217) (lf 101715094446217)) (node (lf 1056825) (lf 7231871351402665394188) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 1125991174495420454) (lf 14832853205) (lf 14832853205)) (lf 3408153)) (node (node (lf 30239724216359) (lf 9371729702649489375262) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262138234951729288) (lf 9529868302) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 945864778902454322) (lf 7047274567) (lf 7047274567)) (lf 3391829)) (node (node (lf 8707709976289488486540) (lf 9298239977124063477814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448785) (lf 1125984577425457174) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132188794928) (lf 9002956972751445442630) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 900827137522073616)))) (node (node (node (node (lf 40133852274697) (lf 900827140072210486) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703057) (lf 9298239993616737894484) (lf 7583703057) (lf 7583703057)) (node (lf 7718215763) (lf 1107978974740693014) (lf 7718215763) (lf 7718215763)) (node (lf 68727329415253) (lf 9076897073632771997770) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 82209907429036952849072136) (lf 9298122862643030704144) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001528610971) (lf 1125974681821003784) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 93468823470106) (lf 16711885015) (lf 16711885015)) (lf 14093889002893577470014)) (node (node (lf 981871590655615114) (lf 6715371533333206204444) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 178126521466949) (lf 8560181039900245147660) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587355) (lf 882798990016790570) (lf 17114587355) (lf 17114587355)) (lf 3162411)) (node (node (lf 11879653543) (lf 7896026211044618059816) (lf 11879653543) (lf 11879653543)) (node (lf 59928551661581) (lf 9076897040647423164430) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915945) (lf 1062977062656868402) (lf 136904835915945) (lf 136904835915945)) (lf 3342697))) (node (node (node (lf 13624254603) (lf 1135024766928781398) (lf 13624254603) (lf 13624254603)) (node (lf 11363464596172608782356) (lf 6272523563778688778248) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311307530389) (lf 13153894422) (lf 119311307530389) (lf 119311307530389)) (lf 136905775308983)) (node (node (lf 679959) (lf 7895918115857467949080) (lf 679959) (lf 679959)) (node (lf 12685058221) (lf 137448081276936) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961242) (lf 9224254827052323602458) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105597)) (node (node (lf 8117414157133615939732) (lf 7600896313666168111132) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118210990497927) (lf 78068681195534) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 8560199070791429079082) (lf 1827025) (lf 1827025)) (lf 3506491)) (node (node (lf 1342130966965370923) (lf 9371900844932887904296) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8117504253868195217548) (lf 84672327663636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8255266859) (lf 8560181070686570725444) (lf 8255266859) (lf 8255266859)) (lf 3211639))) (node (node (node (lf 112711552868493) (lf 7600761199080276983824) (lf 112711552868493) (lf 112711552868493)) (node (lf 104465954168998) (lf 891787497707847688) (lf 104465954168998) (lf 104465954168998)) (node (lf 9003002018649834406036) (lf 1126010965704917014) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445854497302006923448)) (node (node (lf 116560313385109) (lf 7896026202248525037592) (lf 116560313385109) (lf 116560313385109)) (node (lf 12819325103) (lf 891789696731103244) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 765703199473877030) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301)) (node (node (lf 1319069) (lf 8855401011470265925660) (lf 1319069) (lf 1319069)) (node (lf 128106595147973) (lf 765690005334343694) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 9076897056040585953322) (lf 15906709733) (lf 15906709733)) (lf 3260743)) (node (node (lf 12684992683) (lf 9298113871936450363438) (lf 12684992683) (lf 12684992683)) (node (lf 122609439662223) (lf 137448886583316) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127639725) (lf 137452107808836) (lf 139104127639725) (lf 139104127639725)) (lf 3359103))) (node (node (node (lf 87420906365063) (lf 9297978747454954586128) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416622745) (lf 765686706799460360) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962176198) (lf 16509747222) (lf 999917878962176198) (lf 999917878962176198)) (lf 68727329366077)) (node (node (lf 972878685320454280) (lf 9298113859841822457880) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564861) (lf 9224119711366920847372) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 8707745999584586399782) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 100617059377319) (lf 9297978755151535980574) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829174317131) (lf 7305793436785970806798) (lf 58829174317131) (lf 58829174317131)) (node (lf 6912794663) (lf 1098987168514752562) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 97318524510375) (lf 8855365006862502707272) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448525) (lf 891803990382395414) (lf 14027448525) (lf 14027448525)) (node (lf 132507057856689) (lf 9224434995226674561094) (lf 132507057856689) (lf 132507057856689)) (lf 878304192119652376))))) (node (node (node (node (node (lf 1597579) (lf 900827138327379996) (lf 1597579) (lf 1597579)) (node (lf 105015105872015) (lf 8855401035659521736776) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 11140382742) (lf 16174948557) (lf 16174948557)) (node (lf 7986913395) (lf 115462277578826) (lf 7986913395) (lf 7986913395))) (node (node (lf 113810124955783) (lf 8855337954478412857360) (lf 113810124955783) (lf 113810124955783)) (node (lf 1531963) (lf 9002776794681489833992) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 747682203894595610) (lf 5973401685) (lf 5973401685)) (lf 139105067245805)) (node (node (lf 50029859676187) (lf 9298140881439586730008) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 882782497342373900) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 108862791794726) (lf 16980353181) (lf 16980353181)) (lf 3359007)) (node (node (lf 127005875364007) (lf 7896107270340352737310) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 108861181181966) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 1062960569982206002) (lf 16577781927) (lf 16577781927)) (lf 3490145))) (node (node (node (lf 1188989886728962057) (lf 927848738104918074) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686313) (lf 1318934) (lf 11879686313) (lf 11879686313)) (node (lf 117661972979906) (lf 115454224252950) (lf 117661972979906) (lf 117661972979906)) (node (lf 139104664330421) (lf 135254024044626) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697043081) (lf 7600761203478323494936) (lf 114908697043081) (lf 114908697043081)) (node (lf 1126003273486385306) (lf 8707754990291166740488) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16711885001) (lf 891797393312727066) (lf 16711885001) (lf 16711885001)) (lf 140204578889919)) (node (node (lf 15944730714125) (lf 9297915703657241051164) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276696404162) (lf 111060070252556) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17114587343) (lf 1062942977795964970) (lf 17114587343) (lf 17114587343)) (lf 3359023)) (node (node (lf 101716168335497) (lf 8855337967672552390696) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871749) (lf 81367216078868) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063176) (lf 15838576690) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3285391))) (node (node (node (lf 13624369291) (lf 6420151563962208682000) (lf 13624369291) (lf 13624369291)) (node (lf 16443154581) (lf 6272532570977943535624) (lf 16443154581) (lf 16443154581)) (node (lf 117112149942421) (lf 945864778902454294) (lf 117112149942421) (lf 117112149942421)) (lf 1144050110474928310)) (node (node (lf 1946361877) (lf 7895963151853741735960) (lf 1946361877) (lf 1946361877)) (node (lf 16980091037) (lf 639588116256112652) (lf 16980091037) (lf 16980091037)) (node (lf 121510733373595) (lf 111061009776666) (lf 121510733373595) (lf 121510733373595)) (lf 3318163)) (node (node (lf 105014032031887) (lf 9298059818845317169180) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 1062927584632946702) (lf 1646665) (lf 1646665)) (node (lf 876647) (lf 9224281857446180896810) (lf 876647) (lf 876647)) (lf 3473729)) (node (node (lf 102816082649227) (lf 9372026945722454507560) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 891794094777843732) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 9224263857341322543172) (lf 16846250187) (lf 16846250187)) (lf 3187075))) (node (node (node (lf 918828892453707914) (lf 7379409277394614468624) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825655861) (lf 1107960283042856968) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1126015363751493654) (lf 48934106488855) (lf 48934106488855)) (lf 114248065300118170422165562)) (node (node (lf 47832447000599) (lf 7822320290746845429784) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325175) (lf 6125012663782550487052) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 891803990382493734) (lf 8389369947) (lf 8389369947)) (lf 3244303)) (node (node (lf 15369412781) (lf 7600815249972386922526) (lf 15369412781) (lf 15369412781)) (node (lf 128107132035269) (lf 9224137726864941989902) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 1044942872669356082) (lf 15906676933) (lf 15906676933)) (lf 3162443)) (node (node (lf 11879686285) (lf 9372080992216517935150) (lf 11879686285) (lf 11879686285)) (node (lf 999912930287337614) (lf 891797393312530454) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298240007368016167116) (lf 8707773038774536716358) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506559)))) (node (node (node (node (lf 13355786375) (lf 927848736225869854) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 9298086866831360507980) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948497) (lf 891806189405683734) (lf 16174948497) (lf 16174948497)) (node (lf 8255365235) (lf 9003056054142271029322) (lf 8255365235) (lf 8255365235))) (node (node (lf 7600842271574581174410) (lf 8855364976076177129488) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 67623924883483) (lf 909801896485994504) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973385289) (lf 8560036932408750424090) (lf 5973385289) (lf 5973385289)) (lf 139105067180221)) (node (node (lf 6107160603) (lf 6420178592157042720796) (lf 6107160603) (lf 6107160603)) (node (lf 1663171) (lf 1044912086343630860) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 115459861659686) (lf 8523604055) (lf 8523604055)) (lf 3162407)) (node (node (lf 1035927981128999046) (lf 9298239963929923944478) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8634058123378647646346) (lf 9224281842053018107918) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642281) (lf 1126010965704917042) (lf 66528037642281) (lf 66528037642281)) (lf 3195235))) (node (node (node (lf 756688309946753158) (lf 963880284506996808) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16174686377) (lf 108856349179937) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 134148203626518) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041811574325428) (lf 135255500439656) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7674638256168252833928) (lf 9297861658262689251352) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 111059801817096) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1062934181702942746) (lf 1794139) (lf 1794139)) (lf 1153061709118423230)) (node (node (lf 121506572230805) (lf 8855220867485170778140) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630151028807) (lf 666610811652964366) (lf 56630151028807) (lf 56630151028807)) (node (lf 729169) (lf 7453367404769078444074) (lf 729169) (lf 729169)) (lf 3359031)) (node (node (lf 15637815465) (lf 7896134297435675148328) (lf 15637815465) (lf 15637815465)) (node (lf 130305886871693) (lf 1044916484389912596) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579047833768) (lf 16509747250) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457393))) (node (node (node (lf 42333143965709) (lf 7895891089861657165840) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258023) (lf 8559928836122088685576) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771093) (lf 1098987168514752534) (lf 134704738771093) (lf 134704738771093)) (lf 136905775554777)) (node (node (lf 5704687637) (lf 7822203197156533583896) (lf 5704687637) (lf 5704687637)) (node (lf 4228309039) (lf 666609712141336588) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066907) (lf 9002956948562189631514) (lf 122610245066907) (lf 122610245066907)) (lf 3514795)) (node (node (lf 8191210140627843104910) (lf 8855364982673246896156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 40136939708425) (lf 693632411296284686) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 9003056036550084984874) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 1053944578930204810) (lf 8855337970971087274030) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12322848423588720590862) (lf 1098959680723894292) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1941613) (lf 9002920942854914785348) (lf 1941613) (lf 1941613)) (lf 3375485))) (node (node (node (lf 43433863553039) (lf 7895963147455695224848) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 7305604282303086018568) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 1108013059601661974) (lf 119311441748167) (lf 119311441748167)) (lf 1144052860663447770)) (node (node (lf 84628054252200188107210772) (lf 7822347312344609701912) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9371806279240076607646) (lf 84671790792716) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 1062940778772709414) (lf 8389369933) (lf 8389369933)) (lf 3490065)) (node (node (lf 15302295720) (lf 7379481342685233922078) (lf 15302295720) (lf 15302295720)) (node (lf 8560262142083443769540) (lf 945833992576712718) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876165) (lf 1107993268392067122) (lf 1876165) (lf 1876165)) (lf 3342667)) (node (node (lf 15906349229) (lf 7896161326730020814902) (lf 15906349229) (lf 15906349229)) (node (lf 7583965263) (lf 10334978070) (lf 7583965263) (lf 7583965263)) (node (lf 9298226494919463764140) (lf 9224281872839343685702) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 878288798419763216)))) (node (node (node (node (lf 891803995215036551) (lf 1135014319756378152) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 7583703087) (lf 9371909873022863589454) (lf 7583703087) (lf 7583703087)) (node (lf 63227757764691) (lf 1062942977795899414) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255332403) (lf 9224434997425697816650) (lf 8255332403) (lf 8255332403))) (node (node (lf 9346855575561) (lf 8855391997673941401616) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393243) (lf 9127215112) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 7305676349792728727578) (lf 8120901657) (lf 8120901657)) (lf 9445872513900345000124)) (node (node (lf 120409073885339) (lf 7895918118056491204636) (lf 120409073885339) (lf 120409073885339)) (node (lf 1459212463857270853) (lf 1125976880844259340) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523603999) (lf 135251071254566) (lf 8523603999) (lf 8523603999)) (lf 3424553)) (node (node (lf 10920940892388331929608) (lf 9371729708147047514152) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 42336231399437) (lf 129751902421006) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 1098993765584617522) (lf 136905372803303) (lf 136905372803303)) (lf 3342691))) (node (node (node (lf 9597722763) (lf 963883583041880142) (lf 9597722763) (lf 9597722763)) (node (lf 7717969971) (lf 5239505895649074839560) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400518164) (lf 909834881834975254) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204444672231) (lf 9224480056511715786868) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 679957) (lf 7379409281792660979736) (lf 679957) (lf 679957)) (node (lf 12685107373) (lf 127552476479496) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 1125984577425653786) (lf 50033349713947) (lf 50033349713947)) (lf 1056889)) (node (node (lf 121508719730837) (lf 7896026204447548293148) (lf 121508719730837) (lf 121508719730837)) (node (lf 1468229559387750471) (lf 81373390077966) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 106390194915959185433296928) (lf 108863060230186) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309881)) (node (node (lf 8560118009301034123400) (lf 7896161319033439420456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130305886822541) (lf 1107966880112623636) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 1126035154961088562) (lf 7315742795) (lf 7315742795)) (lf 3178869))) (node (node (node (lf 1207006484530167821) (lf 6198808649475800924176) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 93696104730988573316399126) (lf 693629111150755848) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470204565) (lf 1062960569982205974) (lf 134704470204565) (lf 134704470204565)) (lf 9445854497302812360920)) (node (node (lf 117110136348821) (lf 7379517368183718068248) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341871) (lf 765688905285681164) (lf 8523341871) (lf 8523341871)) (node (lf 120410684874907) (lf 134150754304026) (lf 120410684874907) (lf 120410684874907)) (lf 3293449)) (node (node (lf 270361) (lf 8855392004271011168284) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877768) (lf 747675606824828942) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892547) (lf 134151828045866) (lf 1892547) (lf 1892547)) (lf 3162439)) (node (node (lf 59926672416781) (lf 9371873826633658515502) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609439695047) (lf 7748524305053594992660) (lf 122609439695047) (lf 122609439695047)) (node (lf 13429734148749316948012) (lf 9224416979728653418564) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3473789))) (node (node (node (lf 1216014783430770703) (lf 8855220860888101011472) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639129) (lf 6272640657369000624136) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 1108015258624950294) (lf 135804116164807) (lf 135804116164807)) (lf 1144052309766652090)) (node (node (lf 119307280490633) (lf 9371873814539030609944) (lf 119307280490633) (lf 119307280490633)) (node (lf 401441) (lf 7305658327697637818380) (lf 401441) (lf 401441)) (node (lf 14832853197) (lf 7305793449980110340134) (lf 14832853197) (lf 14832853197)) (lf 3424537)) (node (node (lf 1324114368627277863) (lf 7379517371482252951582) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 8560262142083443769480) (lf 1098956382189010958) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 1044943972181000242) (lf 7047274535) (lf 7047274535)) (lf 3490133)) (node (node (lf 1433647) (lf 9298276005921082507318) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 765703198936973334) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161131920359472) (lf 9076743949046417866822) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 954870333050617872)))) (node (node (node (node (lf 40134926016521) (lf 963877534855512118) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702701) (lf 9298239994716249522262) (lf 11879702701) (lf 11879702701)) (node (lf 63228026216531) (lf 1125993373518610454) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681396) (lf 9224471026222716846154) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 82209907429036952849055752) (lf 9298239956233342550032) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001260044443) (lf 7453367386077380771848) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564384921) (lf 9002776804577094483994) (lf 14564384921) (lf 14564384921)) (lf 115457138711704186634616894)) (node (node (lf 981886983952629915) (lf 7379454319987958022172) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 117111747322053) (lf 108861046964236) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 891806189405749290) (lf 14967070879) (lf 14967070879)) (lf 3195179)) (node (node (lf 12416524455) (lf 9297978760649094119464) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082885) (lf 9224470993237368012814) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388489) (lf 15570108466) (lf 132506789388489) (lf 132506789388489)) (lf 3178861))) (node (node (node (lf 10403045515) (lf 1144031966183538774) (lf 10403045515) (lf 10403045515)) (node (lf 12416622741) (lf 630578717978099720) (lf 12416622741) (lf 12416622741)) (node (lf 121510330785989) (lf 1098986069003108374) (lf 121510330785989) (lf 121510330785989)) (lf 140204310323415)) (node (node (lf 417819) (lf 8855148807692109463576) (lf 417819) (lf 417819)) (node (lf 12685058205) (lf 9224470989938833129480) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 8560181047596826542106) (lf 121510733439179) (lf 121510733439179)) (lf 2105593)) (node (node (lf 8117414157133615939724) (lf 7600959364060951412764) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489772093634) (lf 882783596853772302) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810649) (lf 8707773023381373927466) (lf 1810649) (lf 1810649)) (lf 3522875)) (node (node (lf 102816082665643) (lf 8855401018067335692328) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707800064226900869260) (lf 7231871355800711905300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7181262891) (lf 8707755023276515573828) (lf 7181262891) (lf 7181262891)) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 7822122127965194256400) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252682408119) (lf 909801896485765128) (lf 135252682408119) (lf 135252682408119)) (node (lf 9002984002601856041108) (lf 1044950569250865174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445854496202495295672)) (node (node (lf 116560313417877) (lf 8855256894083166552088) (lf 116560313417877) (lf 116560313417877)) (node (lf 12819325087) (lf 909804095509020684) (lf 12819325087) (lf 12819325087)) (node (lf 8191345281055680184474) (lf 7305676356389798494246) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260685)) (node (node (lf 1319065) (lf 9298239962830412316700) (lf 1319065) (lf 1319065)) (node (lf 110514274869385) (lf 7305676343195658960910) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 9224471008630530801706) (lf 16443580645) (lf 16443580645)) (lf 3293511)) (node (node (lf 11611234445) (lf 9371900848231422787630) (lf 11611234445) (lf 11611234445)) (node (lf 999913480378728646) (lf 747682203089190934) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 132507057823917) (lf 9224471022924181962820) (lf 132507057823917) (lf 132507057823917)) (lf 3383707))) (node (node (node (lf 96216999387271) (lf 7527172381168909221904) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622837) (lf 7305676339897124077576) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270019068102) (lf 16778215446) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 114852675792889672658419804)) (node (node (lf 7969822190145161560200) (lf 9371900836136794882072) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564857) (lf 765688905822715916) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 107763280150566) (lf 16980353237) (lf 16980353237)) (lf 3391773)) (node (node (lf 96218610196615) (lf 9371765731446508404766) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328519692063703115) (lf 107761669537806) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16577798375) (lf 1107994367903711282) (lf 16577798375) (lf 16577798375)) (lf 3375457)) (node (node (lf 97318524510351) (lf 9298086864632337252424) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448521) (lf 909818389160312854) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011597586608) (lf 135253218738246) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 900827138058944536))))) (node (node (node (node (node (lf 13020250246) (lf 963877533110681628) (lf 13020250246) (lf 13020250246)) (node (lf 792729753094504590) (lf 9298239987019668127816) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14027432081) (lf 1125991174495322134) (lf 14027432081) (lf 14027432081)) (node (lf 8255348851) (lf 9002956974950468698186) (lf 8255348851) (lf 8255348851))) (node (node (lf 6420178585566483398790) (lf 9298059812248247402512) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 32439015923739) (lf 9224137723566407106568) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401673) (lf 7231871359099246788634) (lf 5973401673) (lf 5973401673)) (lf 139105067245789)) (node (node (lf 3959660571) (lf 9298239960631389061144) (lf 3959660571) (lf 3959660571)) (node (lf 9445588753034933305504) (lf 891789696731332620) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 111061815083046) (lf 1826911) (lf 1826911)) (lf 3440927)) (node (node (lf 819750800968704134) (lf 8855337962174994251806) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8634058124478226456770) (lf 9002902898769591320590) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15503777959) (lf 13556596786) (lf 15503777959) (lf 15503777959)) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 963877535123947578) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879686289) (lf 2105366) (lf 11879686289) (lf 11879686289)) (node (lf 119860996235458) (lf 127550328553494) (lf 119860996235458) (lf 119860996235458)) (node (lf 1135043461982748884) (lf 9076897078030818508882) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 6493974569610265067656) (lf 7822122132363240767512) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1126004372998013082) (lf 108860778528776) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564270233) (lf 909811792090644506) (lf 14564270233) (lf 14564270233)) (lf 140204578693311)) (node (node (lf 85837127663781805736280084) (lf 9371702679952213475356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026937276964839618) (lf 9224317869750525509644) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114587295) (lf 11408916522) (lf 17114587295) (lf 17114587295)) (lf 3457327)) (node (node (lf 128105521160359) (lf 9298059825442386935848) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 882786895388655636) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063144) (lf 1099008059235991602) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375473))) (node (node (node (lf 13624500363) (lf 7379382255796850196496) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675520925844) (lf 639585917232857096) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704470319253) (lf 1044943972181000214) (lf 134704470319253) (lf 134704470319253)) (lf 66528440393833)) (node (node (lf 5704458261) (lf 9297915701458217795608) (lf 5704458261) (lf 5704458261)) (node (lf 1564735) (lf 7305550241306580729868) (lf 1564735) (lf 1564735)) (node (lf 138003542139035) (lf 8560235090792355086362) (lf 138003542139035) (lf 138003542139035)) (lf 3350935)) (node (node (lf 122608365592731) (lf 7822338307344378200092) (lf 122608365592731) (lf 122608365592731)) (node (lf 44535120453701) (lf 9529638926) (lf 44535120453701) (lf 44535120453701)) (node (lf 942183) (lf 115460130095146) (lf 942183) (lf 942183)) (lf 3522881)) (node (node (lf 837765199746654346) (lf 9372080988917983051816) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535523139599) (lf 909808493555761172) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846250155) (lf 8560199085085080240196) (lf 16846250155) (lf 16846250155)) (lf 3219847))) (node (node (node (lf 1171471) (lf 7822131135164449013776) (lf 1171471) (lf 1171471)) (node (lf 3825655849) (lf 1125974681820774408) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 1062977062656868374) (lf 65426781003847) (lf 65426781003847)) (lf 139105067163867)) (node (node (lf 3691241495) (lf 7896107267041817853976) (lf 3691241495) (lf 3691241495)) (node (lf 12819226783) (lf 693631311784656908) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 909818389160411174) (lf 6241820749) (lf 6241820749)) (lf 3326223)) (node (node (lf 12081004712) (lf 7822176178857304195102) (lf 12081004712) (lf 12081004712)) (node (lf 114912455598217) (lf 882783596854001678) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941733) (lf 1062957271447273522) (lf 1941733) (lf 1941733)) (lf 3195211)) (node (node (lf 15906250925) (lf 7896107283534492270646) (lf 15906250925) (lf 15906250925)) (node (lf 1712209) (lf 945840589646282774) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 111063962566726) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539327)))) (node (node (node (node (lf 11208351879) (lf 963877533244899358) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 9298113888429124780108) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 909820588183601174) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7986896979) (lf 9076843030437243453514) (lf 7986896979) (lf 7986896979))) (node (node (lf 7600842271574581174406) (lf 9150512881256066826256) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 94905178124558541550665754) (lf 945830694041829384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 91269800181786) (lf 5973385241) (lf 5973385241)) (lf 139104664527037)) (node (node (lf 6107389979) (lf 6715326497336932417564) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 1062926485121548300) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 127554489745446) (lf 6376054815) (lf 6376054815)) (lf 3211559)) (node (node (lf 1035927981531652230) (lf 6715398561528040243240) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478159274122) (lf 115458251046926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129453998121) (lf 1044950569250865202) (lf 62129453998121) (lf 62129453998121)) (lf 3228003))) (node (node (node (lf 900812294115631238) (lf 1135017070347386952) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16174686353) (lf 108860308766770) (lf 16174686353) (lf 16174686353)) (node (lf 64327672045637) (lf 135247849472022) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 9224471042715391262824) (lf 2023543) (lf 2023543))) (node (node (lf 188437) (lf 9371648634557661675544) (lf 188437) (lf 188437)) (node (lf 4094009373) (lf 9224281838754483224584) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978123) (lf 10335174682) (lf 67626206978123) (lf 67626206978123)) (lf 1153061708849987774)) (node (node (lf 121508719730843) (lf 9297942725255005323292) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736550504854519879) (lf 6272559595874242691086) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1056857) (lf 107763548586026) (lf 1056857) (lf 1056857)) (lf 3424567)) (node (node (lf 12416524425) (lf 8855364989270316662824) (lf 12416524425) (lf 12416524425)) (node (lf 130306155323589) (lf 1062930883167830036) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052578913616040) (lf 16778215474) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3482023))) (node (node (node (lf 1206988891270283277) (lf 8855121781696298680336) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 65424633258007) (lf 78074452492296) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 1107994367903711254) (lf 134705007206597) (lf 134705007206597)) (lf 136905775456473)) (node (node (lf 46731190542357) (lf 7895990173451506008088) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309023) (lf 6124985642184786214924) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356811) (lf 127553684439066) (lf 138003676356811) (lf 138003676356811)) (lf 3547567)) (node (node (lf 999903581619609742) (lf 9298086840443081441308) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729259986953) (lf 7231817309306648477710) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 9224416965435002257450) (lf 1925349) (lf 1925349)) (lf 3227973)) (node (node (lf 1053944579064422538) (lf 9298059828740921819182) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 114912858300615) (lf 1107966880112853012) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722712141) (lf 9224281871739832057924) (lf 62129722712141) (lf 62129722712141)) (lf 3391869))) (node (node (node (lf 43433863667727) (lf 9297915697060171284496) (lf 43433863667727) (lf 43433863667727)) (node (lf 94300641405253634983526424) (lf 8559982879317617229832) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804250415315) (lf 1126027458379579414) (lf 135804250415315) (lf 135804250415315)) (lf 1144052860663447738)) (node (node (lf 84628054252200188107210760) (lf 7896134288639582126104) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516129) (lf 9224065668171392303116) (lf 516129) (lf 516129)) (node (lf 6241755165) (lf 11140481062) (lf 6241755165) (lf 6241755165)) (lf 3522833)) (node (node (lf 15302295724) (lf 7822203200455068467230) (lf 15302295724) (lf 15302295724)) (node (lf 7969930299079227113608) (lf 1044913185855258638) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 1126007667169984562) (lf 1892455) (lf 1892455)) (lf 3359055)) (node (node (lf 15906218125) (lf 8855392018564662329398) (lf 15906218125) (lf 15906218125)) (node (lf 5436465169) (lf 1098962979258581014) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007367613317292) (lf 8560235114981610897478) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 878294295977984016)))) (node (node (node (node (lf 1122313) (lf 963877534318641198) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 9298239990318203011150) (lf 3288670225) (lf 3288670225)) (node (lf 63228026200147) (lf 11408850966) (lf 63228026200147) (lf 63228026200147)) (node (lf 7718199347) (lf 135253487173706) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175837705) (lf 9298113855443775946768) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015911211163) (lf 1098953083654127624) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 8560054946807259938842) (lf 14564384981) (lf 14564384981)) (lf 9445872513899808129212)) (node (node (lf 120409073901723) (lf 8855148809891132719132) (lf 120409073901723) (lf 120409073901723)) (node (lf 178125984563269) (lf 7305793435686459179020) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070935) (lf 137450094542886) (lf 14967070935) (lf 14967070935)) (lf 3457321)) (node (node (lf 89464347826477860678582280) (lf 7379517376979811090472) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710733) (lf 9224434964440348983310) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789404873) (lf 1108000964973576242) (lf 132506789404873) (lf 132506789404873)) (lf 3178857))) (node (node (node (lf 10403029131) (lf 963886881576763476) (lf 10403029131) (lf 10403029131)) (node (lf 7718002739) (lf 630578716099051528) (lf 7718002739) (lf 7718002739)) (node (lf 119311307530437) (lf 945863679390810134) (lf 119311307530437) (lf 119311307530437)) (lf 140204444672215)) (node (node (lf 221207) (lf 7600770210677578252312) (lf 221207) (lf 221207)) (node (lf 12685107357) (lf 9224416946743304585224) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 7305793443383040573466) (lf 67626072694811) (lf 67626072694811)) (lf 1056881)) (node (node (lf 6936696433977169445004) (lf 8855256896282189807644) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1468229559387799623) (lf 693632409685639182) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1827037) (lf 9002902914162754109482) (lf 1827037) (lf 1827037)) (lf 3359035)) (node (node (lf 1342130966160048171) (lf 8855392010868080934952) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 130306960629901) (lf 693635709831168020) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742763) (lf 7453376426261984362564) (lf 7315742763) (lf 7315742763)) (lf 3277173))) (node (node (node (lf 95117487743115) (lf 6420169578360718196752) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669479) (lf 765686706262425608) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 13556596758) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445854497302812360888)) (node (node (lf 98966516727957) (lf 7600878297068635340824) (lf 98966516727957) (lf 98966516727957)) (node (lf 8523341855) (lf 76969169567756) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855771) (lf 137449289236506) (lf 138003407855771) (lf 138003407855771)) (lf 3326217)) (node (node (lf 270353) (lf 9298113862040845713436) (lf 270353) (lf 270353)) (node (lf 114912455614661) (lf 7748380186566983991310) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 135251339690026) (lf 1925315) (lf 1925315)) (lf 3211591)) (node (node (lf 11879686315) (lf 7896161322331974303790) (lf 11879686315) (lf 11879686315)) (node (lf 113813078204559) (lf 115458653700116) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845393964) (lf 129755526299716) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3506557))) (node (node (node (lf 96216999387275) (lf 9297942718657935556624) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622839) (lf 747672308289945608) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 1126029657402867734) (lf 135804653068487) (lf 135804653068487)) (lf 2072701)) (node (node (lf 828750302635262088) (lf 7896161310237346398232) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1056817) (lf 7748380185467472363532) (lf 1056817) (lf 1056817)) (node (lf 16980353243) (lf 7748515307749944885286) (lf 16980353243) (lf 16980353243)) (lf 3473689)) (node (node (lf 1324114369164148775) (lf 7600878300367170224158) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1663051) (lf 1107963581577969678) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 1062958370958917682) (lf 7986798663) (lf 7986798663)) (lf 3539285)) (node (node (lf 25841409253391) (lf 7527172404258653405242) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416017) (lf 91262820859926) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279994892218925104) (lf 127556637229126) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 963877532305375248)))) (node (node (node (node (lf 40134926082057) (lf 1135014320695902262) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702697) (lf 9372081028500401651824) (lf 11879702697) (lf 11879702697)) (node (lf 7718264915) (lf 107756703334422) (lf 7718264915) (lf 7718264915)) (node (lf 13724918087124272185396) (lf 127557442535506) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 79724190736521) (lf 5829873772398985314328) (lf 79724190736521) (lf 79724190736521)) (node (lf 855787295844155546) (lf 8707745983091911983112) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564368585) (lf 9076563780872066908186) (lf 14564368585) (lf 14564368585)) (lf 14093889002893577273406)) (node (node (lf 981886983818403978) (lf 7600815248872875294748) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8412670172896167502018) (lf 9002902897670079692812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967038159) (lf 909820588183666730) (lf 14967038159) (lf 14967038159)) (lf 3244331)) (node (node (lf 11342766217) (lf 9371765736944066543656) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323595) (lf 693635708220522516) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803273) (lf 1099005860212703282) (lf 136905372803273) (lf 136905372803273)) (lf 3244397))) (node (node (node (lf 11476787339) (lf 1144052856904466556) (lf 11476787339) (lf 11476787339)) (node (lf 16443187381) (lf 7305541231908302716936) (lf 16443187381) (lf 16443187381)) (node (lf 134705007206611) (lf 1107993268392067094) (lf 134705007206611) (lf 134705007206611)) (lf 1144050661371723990)) (node (node (lf 679963) (lf 9297870665461944008728) (lf 679963) (lf 679963)) (node (lf 16980091061) (lf 5460875833932270125068) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139091) (lf 108861986488346) (lf 138003542139091) (lf 138003542139091)) (lf 2105585)) (node (node (lf 8117414157133615890572) (lf 7822320292945868685340) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486430125394151096454) (lf 891790796242731022) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810641) (lf 111062083518506) (lf 1810641) (lf 1810641)) (lf 3350935)) (node (node (lf 96218878664843) (lf 9298122875837170237480) (lf 96218878664843) (lf 96218878664843)) (node (lf 8707854109071898132620) (lf 91269397528596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 108864805060676) (lf 16846266603) (lf 16846266603)) (lf 3277175))) (node (node (node (lf 774704907479523466) (lf 8855139796094808195088) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 135252279746726) (lf 1044909887320145928) (lf 135252279746726) (lf 135252279746726)) (node (lf 9003002017000365523092) (lf 1062964968028782614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056315)) (node (node (lf 3691192343) (lf 9297978751853001097240) (lf 3691192343) (lf 3691192343)) (node (lf 17114325179) (lf 1044912086343401484) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 8560054953404329705510) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293453)) (node (node (lf 1319057) (lf 9372026939125384740892) (lf 1319057) (lf 1319057)) (node (lf 128107132035271) (lf 7453250295785603809294) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 891820483057057842) (lf 15638241477) (lf 15638241477)) (lf 3342663)) (node (node (lf 15906218155) (lf 9298122879135705120814) (lf 15906218155) (lf 15906218155)) (node (lf 8191291231262545068174) (lf 765696601867108374) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 9224480030123436720196) (lf 132507057627309) (lf 132507057627309)) (lf 3408255))) (node (node (node (lf 113809185431687) (lf 7600959357463881646096) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416524441) (lf 7453250292487068925960) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101254) (lf 1108019656671526934) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 114852675792889672658288700)) (node (node (lf 1269787) (lf 8855401009271242670104) (lf 1269787) (lf 1269787)) (node (lf 1564849) (lf 7305676342096147333132) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 9224254833649393369126) (lf 14832803997) (lf 14832803997)) (lf 3473693)) (node (node (lf 100616656707719) (lf 7600896314765679738910) (lf 100616656707719) (lf 100616656707719)) (node (lf 1486246156383649867) (lf 7453376396575170412558) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15638257863) (lf 1126008766681628722) (lf 15638257863) (lf 15638257863)) (lf 3408225)) (node (node (lf 105015105904807) (lf 7896161336625625464904) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948559) (lf 945847186716147734) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011597390000) (lf 137452242026566) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 963877532842246168))))))
set_option maxRecDepth 524288 in
private def p23169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ba04dc1570135050e0a881429de30fd477c4eef8d723bd235dc6bb1ddd3bae0af8ef69d53057c7784e9986123baa4c7c309131d3a2e1848ea88d7f1aec74c40ad82be02b2053c15f014d02ae0af80aa8277056c09d432386120c8a054c15f015104e60ad8138826f056c09b413d82b604f21c5c30d0715053e0ac814e829705640a546018d7e18022ffc6bf0bfd17f635f85fc86430c24190432786120c9a212c30f0849108e18784228d7b16f41c0431f86120c7a1a0c30b06810cfe185833e884f0c3c2134387861a0e1a1c7c30d071d03f60ae80fc81f3057407c4389861a0e221c6c30d07191a6635d86988cbb1af432e46af8d721aba32dc6bd0cb5196635e86588caf1af432b46558d7a19520a6c15902991ab635c86ac8d571ae435546978d761a5a34ac6bb0d291a4e35d86928d231aec3484d3d80723c7a3a1c2c10e851d1e0238e8a8e2b1f0c38a43e585f21d243a343e18b7216ec2d98d3c841b0f9429d83e0840f081c17f820c9dcb0e4c18b47dd8f4e1c963ee87248f171e2c2a54e47807e3b92362c6c5070612b47238429861e10a278fc5c303c60732723c4631c8d396e72d83829e3b0804007818e9d873b0c1994f1b9d820c5a78cc34b1e2f10b418c4f1586960c52373c73f0dcd3c4e23583369e23191c3194f0f832605da3dfc4d5071d1d6e19b86330eb61e943df47cb8f4a1f2a786c00b000d390672087229cdf0e4c7374f0b9c721d32784c74b06353c1e25c8e6a9e0b16e425c83829e071c7c19b47918f22152a519ce7102ed289e51380b914653c0673881788f2b1e542a5478d8f1a152a77fc3911cd93bf61a583169c8b152c72283329df7054c067826b01e13be635b82190b1e17da77bc22701513bd628d86ae86e7148423c40fb805603ea1b8c3710a820dca779c40309ea150a2fac6b70be93bc620580a89ddf189427e8694827f056c09f468185621a02776c55b0a4e0bac35786ad0afa3a6a775c56506453ba624c851f07fa150a385c30505fa1c2a3bec5350efa050a773c30f088e109a136c26d092a1bae29a86eb01d93b9610081ce8eeb0d6c3ba47638072001a377c6ef0e921d8a771c7b10ddb1e1c3764ee18aba3b7e2be85589ce715ac7394edd89e20ac434181270faf1f5c380c7870e011c2e2c3820a8d9f1b3c3854edb8ac6179a76cc28d03710c962b683249daf010400346f78dee1c5e3d787168deb1f0c37a47758abe1692374c6f50f861ba2366c6cd0ee91cc636787308e5b1f7439641298ee604a23bec7050ef91bae37a87c30f011b2e36586ea9dab1e9c382c7dd0e093b461848ed09da7011c0034ed18aca0c9a3ddc7c70f75015e02b80069d9f15ac3144ecd8076001a765c56b02d9393601f8e4c9c7b1b3c37747d19c8a152a3d6c54b1c7a0dfa37ec00f000d17be37e87d10de517ae36587ac8b5f17bc2a785ea8b5b16bc2a685ac9d9300a400347198d9e1c62763c045000d3b1619a8ec386323b0672987548f9f1f443e74ebf9c8206e23a8c77b0ea13af62c385588df31b3c37c4ebb8a6a1e0c36587ad0be53ae618b874b8a961d2c3e2878a9d6f00dc0034e67872a399a368c7c50da13ad601e80069d671ae4292854286870c2c1a147418a6a1d0421a4eb18a6a1a7411d877c9d5f056c15b82d9060d3ab621284dc939315840b648b380da01ac459499f843a07ca1efc30907fa14644c783df0a860e1424f83268c071afc301498f89e613d41934981916e01a4465496d81d2235a1efc3fd07be150a3edc7db00da01ac4b647db930201a44e447c186120c92132c26505f11cee380828f0d9a1cea1efc35907bd1e1601b805e8d931b243e047738a6a1bf43e8877e8593267c16a898e84630b24118474382b6140c02e813c8e831dfc395c7d10ee50aa636687850a6909963a0823b8fba1f6a118c2a904ca08c417c823b0e561f443a14eab8516346a754c55f06493a9e2df85ec9d4b16fc2f44ea38b8e1562750c5810ab13a7e2ad85589d3b159c2b683b881ef057407b4e9b8b7e156274cc5010d313a5e11e819d02d93a5613f8e9389463a3a731ce6303713a460ae84a701f53a3e0ae80fa8dc71b8c3e387668e1f152c38781749d1b01d4372c7590f7a1b92745c30d0b920e3a350c6b10a1a1a8239bc7dd0e6d0cf6185833c9d131ac43504e878d6e17d417c87ad0f5e1d122e9c6b30d6e174a3e4c7bd0f913a16184835b06793a0e01c81dd00bd3a062b585589cff1e9c3b7c7dd0edd39f638d879d8f8a1e72739c24502dd1d761a58e728e3f1dec3ae46c38d861c7a391c1f703751b1e36387229cf71c8c18b86c70ea539e62de83831cc606ea73bce5b06651c4e36387129ceb1f1c3714e73866605d43ae877b0e2139ae735854a8ed31ef43b44e718a961c3e38787c70f1939be2da8e6d8d8a0e0271ece3d0ed1022e04f8009006a022a735c7931cd31dac1c14e678702399672a83169cc71c843b5c77b0ed51b163b5854b0d8a1e4a730c0351cbf00440034e5d866e396e3ab87669cb30e4c72bc381063639563b28e538f8a1d2a728c19102e91b0638e86c10e1e05d2727c0351c9b00240034e4b806a001a724c3930635391e2a583371c8b1e343abc7c70ead1c7e38f81b89c7f152c71f81ba9c871ef438f478f8f1e152a720c54b1c7f1c7c71ec7bd0f1d38ee38e8e398f8e1c3a71bc5850c81) (q (ReplayFast.packedGroup 6 0x17662ec85fe8b3b17742ce8602a05f04c406b45ef8bde03b2816c4a90cb905a62b08168a057134c2135029876a0c8a813c03903960b6c0e6502589ea13ec213502380ca018411380aaa04314f40998faf8882037406c827b1d1d3a7e2df8e9e9edb069c12b818c944f289c7d74f23944e3db2779ca271e453ba65138ef29d5f289c77443df944e0f7a2a1ca271d5d0c1e5138542854f289c18342a5854a0bec153501f87223ac61e2838a922b17242ac490f8a2a0b5c75848a9922a038445448a3921e038c4514f3189ae046a3ddc5c7053a0732319c5710f121eec2c98f310c6505d60c9817483770a340dd501d92d226b4035886c9e2715dc789501b8c1a152a7f1c5c71fc540662ba878ea02f15d438750158072018a809c3950f594046009818ca01f1d4418c500d806e04ac032500b8ae60cca3bfc34b0efd40263c985d4a00f00247d85005808a13541c65003808e0732800c3c91ced0cbe231832e9fff004c1a04ffd83ba05aa094c2b1009b01340944ffb8016067c0184ff98f061e2a7fbc28903753fd60cf816a9eab16f47aa479b8e261e6a7f9c5630ab13d567aa837e9fe3170c2ac4fef8b8639127f6c71f06653c463028f109fd700341a04fe9801a001a0f1c5c303c600e40e54fe78f9e1cca37fc5eb0dfd3f963a583189cd339a43904fe380860a740e74fe18f1a1e242c94e779cee0dfa3f1c5eb0fc53f660cf8fd89fbf0e443d64fdd8b7e3a027edc5c100760eb41c54fd98016062a7a3cf4702e93f5e1a58f1a9fab3b041994f1b9e360cca722c5670ab11dfe2b98e448e8b17041c542f182ae1dfc3a286cb0dea026c17880f0827304e409e82bd01b53f4e29e8539094612747564fd1858207ca7e7c013031d3f363c9878e9f97154400346c38d861d627e4c2e104b93f1e0a2820501213f1605b8b469f8702c405b8bb09f8302dc6154e5183ee39427dfc06d01353ef605c8c049f7702f45384cb9817a32e27dcc4631f6f10ac2124fb589ae10a2799c1d11e652d3e05e8b4e9efb0e4c7be4fb3861e3ada7d8c30f1d693ebe15d821d060d2f5e5eb80b31b253eb633a866f09ee3e0a7d5c6470c3939463c7878d1c8638e40db81d11ca205aa7d4c39707262c127d3c2290bfd3e9605c8c608f7b1e3c2a587690e3e1ef27d1c0bf1f4303046574f938b023e4a7cfcb67069a291a7cec0bd1b253e6e0588bd69f330f241bf4f97869a29ba7adc4ad1eb5119e23383349f2b0ffc19f4f938342062a132c2650d3d3e461a98ee49f1f1da41c0423f836208fc7654e498eca394c72447a58f4a3432029c1d300a53e362b081b306c616a27c5c1d31de93d567aa876c9e9309447a44eed87263bb27c4c5711bed3e1e29086ae9f0b19cc33782e51ddd0ae633a866d05721a627c1c2bf0d31331e13b865898bb0e0c2568426887f10fc21347bd87921ef2622c0b91889098e66380b718b9097e13182fd04bd1ef63de83329f030e4c7bfc78f0a961da43a88f7d87023dee25684271ef310ac18d4f778abe0d6c1914eed9e82152c1e287511dd93dd626b84269ee7110421347bf868a1efa7b8cc05015e2efa7b2c4631ec93dbe14086589edb12fc26585429ed712fc7b4c43d084d3d9e22184249ecb12b421444198f1e152c3b4875108310286050805e9e07152c1e48f029ec710142ff4f6187fe17fa7afc71f06693d760608773817630aa1a8c3510ee53d6e14287b68b5b19642d64f598aba15621b5c36b1d153d5e37087529eab1b1c0db4f5386ae0cfa7a8c0bb18953d3e05d8b469e9b0fec19147dd8fba07e27a5c1f704a205e27a4c57902f13d1e71d81b69e8b07dc0bc47718ee21dfa7a1c7d106693d061c987ac9e7f1d2c7724f3d8182338a79dc3090abe156272ace5506fd3ce63c781f71c8606da20cc31b08320e0279bc1f7036d3cd61a78334816b030405a8bca977702d45dd4f33832205aa798c24903220632536c35314d93cbe0cf81669e5b191c30f4e5d879239741bf4f2b84e60972791c2951e453ca611f819d1d953c9e2b6816e9e4b101c0554f2385360c1a790c4a901b53c7e120816e9df71414162813e9df302ec5f44ef785c6053a77ac09500a51efe3df833e9ddb0cfc1a283168d0f1a1c3394e659cca0dfa76ec19103ea062a644c0370612001a5fbc6470f1a1eec3194981856a07ca459c0bf19111f1e05d8bf68f8b19dc2f885d08f8715b419347bf878a0dfa3dec37f068a0e4419147b7806e04ac08f47b5872e0dfa3d7c0bf19191e960608cee8f3f0f2419b4799825603723adc5770eb509b60aa826c8d731ae4776478782a63b723bdc8b313011d8602287be8e93123c77d40fb84fe03ea340c6b30d01192635a8648824f054c093469d8d621a7234fc6b10d3d1a6e358869a813b055c04e409982ae02622fbc6b70bed03c60aa80f081db055407640ef82aa03ba33fc6b30cfd1a0e35986828cfb1acc33e45f38d6e17ca39ec7490e791ca63a487288e071d24381473f8f0e1d82384c7870e111b8639f86e08daf1cfc36b46df8ef61b7a36ac77b0da91dc63d787708e4f1ebc393472f8f861cba137c7a504dd1e5e3d287b68f271ef43cf46db8f7a1b6a3c4c7c70f311b4e3e386d28f071f143da47818f8a1e5a2a5c7930a9514d63c485348eff1e0c29a47458f0214d2399c77f0a690be63a282f884df1ccc13747358e6a) (ReplayFast.packedGroup 6 0x1172891c47508493df62da8f7ca2430744806511b8cf2175a7c0c5b51f012d962dc85bd16c93e3e7c7874e96ab03045aa505983c241621d5c3ab060d3a4e06b8e9301b9423e2de8e508c6718143194ffb833e3fea04ec48f01391c5e0ab87169d77055c75d4f438ae63d0a2cbc2230b2d243e0a8890e9e8316d47a046f384ce1bca1e0c19f07810ce62b683388bb315d42ec5089808e4222842c2db21093eae847838a9e5b18147d546b58c0a3cb2136c6b504d90c861fd83208133086c04c51178aee445a864c273219143761d290dca09307fc8244cc78b6a331a788c5711e21119e2bb84668f0f1acc3c3510f8b86443a2f9c3f90be544162be9104a20715f488150d389e2434a87cc00f21f143ce2e090f288ab15a422a87c0a18b142c862503783be40da86fc03b21bd42be01d90ae9edb15f47b650338b8a40ca0acc03f02b11e6e0e9879aa09715848254f8d8af60cd23b0c57f1f190576187876081f7057407d468189e21a02888c5c9223541a62b3911080bb0b0402e46e98b0e41a2292c5250dd143362bf90cc811f159c04750c185d643027ffc5871ffd42b682390aca05b0a0c81650938612424a31dc49b0c75177620685dca053159481447bb80861eea2cec2830b39180e2808602a23f15b41914915861a245288ec353063142760c6818f033a066c84e511b808e0e3288cc2c309fa1a5a75ec30b1d7941662e39058864314fc2a083fd06460c842b4845a81330fe404c8ee30be5445e2358334a22b13dc34a511384f6034c123511183de05aa395c2150be91bce16a848b01ca18c429ac17301de094c39686f0886b146c356409d819e03c421a872b0de5006e00d83f7013a14d2341c4f10d051396272867c8e2f085c00c826b05f21c5c0cc510f83be07223c1c78b0f061882319c6470c651ee63c187b88e7b1cf43ec510d88ea10a22f9c21b0be53aee10d83f91d75442e2e0803b075a0e32884c443084d441e0d9816aa20b157432585a4a207157432585a6a1ab12cc7364e3d8b66435237fc6ff024d027637c8e3d01e2049404e468789ea1a1a880c57b0aea37da87fc55521fb002475a50fb8a2e11ea7a1c34b1e85013e0a98157009d43e6100818a8223044487bc4f9027943d601880aaa0cf1724833405d80ba420a227c22701591126224844f060d43ce1d2838ca1e30d041fe8342a1df16fc33a50ed871a0fec1c750eb8b7e1a1433950e987fe1802873c30f1c8943962b68445064d3fae1ae8feaa1c7135421450e1840607f415350df874e0e2281bc5c30ace421a15cc5c5057140961fd9025085240dc213432586120c9286ec7450a320e3286dc57f06b6157c2d450d9834216a286bc64b0c51435633c86071f9b3f342eb4e638d7a16f473150d3856219fa868c55d0c9616aa040c4010101433e13c82710319023e0f7816e811b0234000808ea19b0d8c006833ea19700b4018840b1dd54326182830104e205b40b3856703e5431e10d83f90be91ba6185830d07fe0f72240c6e9013511f6240853908f943162898511101e0bac41e50c380d20b4c0a150c18a4e053a85fc49f092e0d0285ec1ed03ce0a9a85dc1e503d60a9a35dc2bf0d7542462e08e4486730c2c19c9091064613ec1924f95a0ea3e54300503f844640fc83a903ca17316042d450b78b0a156257ec39515f942d63688022a167100428c83e2a16316040c650af875a07bc03150ad833e002c2b085811f2605b47fa90ab831a0b841388a26a15315b40b643c180163fec13d8275078205b2853c03903ba07327fdc02d1d523fea852cb731b0e0f246bc50a389ee1a5a850c1cb0002062c2a6816aa13f07340e781db03ae42760ff82a6a13706842b0800102d606fc7c950998342158413e816ca0d71584835509583ba425284bc5610afa3a8a84ac1cb039a409c8424081844202040545093894a128419250919d5e147c1928497060d423e2b687c3071a0c8c24f851909e60ff4183505b8a2e416a846c395062d422e0ef85670bd942160ee8ffd20f242140b75087800207340e5816b02de41fc1599086a10b0acc8424e55872a395418d50898b92400c0e5908785b6421610f82a6a107140c09f508189fe04fa83fc16f04f205aa83ec1af02d941ee1a98316a0f307747fe827902dd40f6009903ca0ef0254011507588121802839c19f20d941c66ba834d1ac941be27d8306a05f0904817506d82d60aec0b6506b834205aa834c013068540ee2b385c303b60c0c17d81c9039a00fc0b7816b04160afc0d0903aa0cf011c1c543c18a9a06321dec3c10a7e0ef2832c6410c8a126c32e50638dae1d4a830c34d062d417e00581a5030d3f3e2c38fcea0bb134c214505b89323ba282cc2930399415e27a83baa0ab072c16c82732099414e0e7904d03954146291814ea09f0b740a750038b92400a826c225056a0a9a825c1a10b0216aa824c18b030e154c16c81cea08f057c0ae800b033e00b20acc15f02b20804043504588ae39cc22c50438aee0cd2820c5e70bd20afc2808694a07f0ffc1118600a07b161c19f503b8bda179c81cc4050c0140de24b90358a3e0c1a819c4d30719331e1c9837e8c7718ec66350318936196a3cdc5b7036d1d161d287448c070b0c2f1869681fb12a414180fc8bbb08bc05645d98326164c3cd81768b3b12a407c45978b3a17642ac85970c01))) (q (ReplayFast.packedGroup 6 0x44f2913c4a50ca948963168627094a09f432d42c3858613f434a51298aa644a2911c497206948860b085a8a0b7416c3e0521f9e4218aa90ec3950701486e20485e4a4330a8416e811aa0df15cc19a505b864e416c2134ee58f820c8c24b906e96af2d5c7724bf581722fd21d3c3a70645485e0fb8d26a42b091476552138ad615846a652118256019288dc39b223546c601e91b09ff7002c7fd50478016411a262c04509893f5e2b98fd6813b13ac04e4ebb8d6e3aea2cbc4090b2d243e358890e82b700e40ad4f4b8af23d2a8ccd1991c25468618691a0a157002c855519d9c66467235fc0470d7d40ce2e2903287830c141e052018ac2480286bc55d21ad3c3e2ba8f0ea3eb16148fa4ed98b763b628f8c55d23e12bbe2db8aee9c6316dc718520f861e3a8a8c6c573231946662da9198a2e315cc8b84e298c2e38a20f0c03903c106ee2dd81baa32f0fb439550dd8b8243728b9c045232d43e602291728037055c00d4f2b9d1e036a78ec12b02313b4e1868ed282b3003c01f80070aaa155c0ac4e61861639820accf1d21f2391c0ac82d91e55483611282c303e5482e29c84dca3ff0ad414f516d8d0a19b20acc585001e08040ac916d23fd48260ef8e72a28b10247d35055801e056482a4499881212641b74f938ac23e4a0d4c5810352451284ac03921293fa61858fe8a40f3a3c29e813ca40b06cc0b65203807e073282ac03f20a948060018f92a3ff43e410091f520a53a9e3428ea6a3fb0d2c691415b8b8e056a824c5bd1bcd411e8399047033e3fd40eb9048a32f17148cb51738b8a45ca8fdc1df0f7542c60d090b0a3f3125c32151f782da05bc0ce90baa3eb0964102818ea093412415351f38b5608b42ff4f938b023e4a8f8c64b0c4d19962d98664a3df47bc6f685bd1a7147be2dd85b91a6547b660685bb18a147ae34285e4a3d316e46d751e7872217b2040c081005d4796200822b015513162e084c4a3c716ec63e51e185fe3bba8efc5bd182d47762de8d26a3b716f42dc8c1ca3b30bac35751a98d0a46a487551d78d0a18b28ead1c31d2e0a9a8e9c57118f538c62dd8e309aa72bbc1f08d52a3a3384c2dc8e3095df16ec2de8e1495d72bac2dc8aee898b0f3c1ea8307075213141c651cf8b76316a570c39515c1473663e85b918ad472e2de8c56a39341040b751c78ae2387a8e2c5c5071d470e0ed8f1ea157411c85546cf9d12050c36787e6a383192c3154f47848a3d1c73951bf83ba39ca8dec39b0bad3d1e0b681d103223d1a8ddc1dd02dd46e6325863ea36f171c0e751b589720e0288cc62b223218a28d9c35f0bfd46c615390e1235f0a5c0e350aba0e63f640cf8ff5031a05b410e82e1219e0a9a719c6110c2a38ca7c9cf93034205b4855816aa35b2de43038b74a357433c51351a98cda469e16f86ae82b742540ee815aa34b18b431391a384fa40c28d0c5c50ab1365e6cb86051b29467e679860d19e146766d6860d1b5d466e2ba8bfa9cb316d472c4c678ac2319a8c7c56b18e539261598246876f39f42ea43b187620eda663ce49198d1dde2da918e8e0716d468343db8e061dda1e9c3db07a60c1a3dfc7510ed61efc18b51998b7a35428cbc4d907194656804831aa32716dc68f519183ea0f1403a518f8b6e34fa8c6c5751a09462e1458d3884ef09dc32e4e5b8792396c3cf46218cee18828c4c539029d31ae2b0856b18d545e62b99178a2fb074c8be4f579eae01528c3c56d160946162b68d66a30715b46b25179a2f21e2a35fc56b0ace153c26c87bb053a0e340ed86bea30300b4754803098cf159c63346f98df21f628bfc1970e321eca3adc39b1df9093e305864708d6093c3ad4e8d9d1a0cca8bec5b7037145ee0da8166a2f3394c77e51778ae6387a714c60b0c2a38a28bac60b19d145ce26c838ea2e315ec6874fd5869a3f5264ccca10b663262758c3911d620cca139c18f04e6062a0d7c1af047a059a8b7c6170c12367a8b6c257031d45ae6d285b71a4d41562a7854d04023c7487c90551c8d3f567ea9060a2d30d3419951678c12185c5ba4f358ae63cd21eec5370a7e0f7207bc0f700594026804874ea2cb0d3476146bf8d7e19ca8b1c5b31bf103de07b80f9094e00ba8b0c49708b1457e29b853d08f50ede1db8306a2bb0d141e2903c9e4b04ac06c4b578b6a1d2a5aacb5516ad019602f8f2500c92e3613d849d1d1d2d963a5911c82bf2d945c685bb16bd056e0ad815f00bd29361a58a4ca2b72dcc05c8b46a2b3125c230515785760acc8015155972a16d45c55153880e0ee2332c6790cc94546052806283c304c40f0805ea0470ee4811413b822a04ea8a7c2d9054d0eae1d083aaa2970b648a5514d8a9a45228a5c2db1f9d04ee15b813aa29311b485f84249e7f16d41a68f3e96c72e2c2de8b62a28f12e47365035871e43b481a5145801606328a1c00b1f654506173814ea27f0884055513d8446082259bc0b9017a2cda82cc03920b144ee29d84de9fa73f4c07c41f183e207a41534a4d869a293289cc15d09aa40141fd83e38852147c1f151378a9a190c320849d0a4211ea7e2cfc516a53d3e7a78b8ea26b13cc27d838ca26716f41c15131899211fa894d129071944be1a58f8ca25b0c647608466a257145c23f503389a640cc894d025071d449e2508424a24b13cc183445f8b72152a22ec45f0a7a) (q (ReplayFast.packedGroup 6 0x3edc18c52af8b6e074c75f4e57884a12b472b41fb808607340e58297052207ea956c5b5072645e2800c3932001407e38f87510666407c18b4aa386962a8a24ac7110e1a1c7c36a87510f020ccc8378023004a0c5c18c85930b22142c24a84e71d753ac63c691790eae3ac2551c35315454aae0608c60a55303047d252a7818202e4629513589aa44d42144ddd8c2a182c6ee41fb83f60a9a952c56d25414a8e2608f72a54302e461d461f9ff2187a891c44522452e865da8ba108ea004c8928428a53f11147ba4ddf8c2a18446ef529d817230d294dd29917694a461a592911df94a662238f74a52f1dac7be41398272036294ac5770a9544d62a784d5008a44d2949c34b0eb64a46760906ea51f10a489ad135084d49a61cb8e3c974b0bac0a545ef97462e9414380cf09d617bc093519785660b64151517fa22a14ac16280dc9de308b42d086009dc749340f944c38b8a130a76ac26702e6094a375c15509d6033c3754e899de200742c7917e8d9f145403786ce8e533a2439481f89cff465c03782d31da90f361f691971cfe0f32167c2cf0a26050a4cfc99f043a0bec10442a585460a9416d81ca9cbb431c7719268890315242a38e5c85e7182430b8a9685e30bc417982f701e31204078528d856a0a9c14c81f29fcf111c212468385621a0a154c51107d60aa23a0c15309e23f9c34045a3845a168a189c48d06261d02945c3691d154a2632983068b47168c83a528782a20fbc03585130ef9266e2a7862692c70a0c2548e8e918b101c22748c38452177c0f983bd057642a2458c8b112c6231407488c292c70384071899a916325a445880e512c549a61fc9268a50b11cc214528385660b6c15350d5872a3f5a7d0c61321a9332e7d08ccaa357004c2c3818b202242a491e82e185c246aa5c6cb8d01b1480685082a7052e480289ec44322794a0618182fb0416071a76aced5028549fe544834b151549f623f8424a0e341c493dc34f06a6357a93ccc33188e0d4c52d4bc597aa03045e24f3d9e7a33da93bc0b91b5949d60598bb4a4e711c4183527183ee0262937c0c11bc11f5e3eb81268987130c1c6437987d20de41e5526d8f8e33a2935c0c119d949a610d809a9e9b0c0c18282468dd3111451243df8b0e1ba48788519060d0f4e28c84f3086e0f4c18383df1e99491608d82b7054106962b992448347068c0d282a6a447148423f4d538a3e0c8c1fd8ee486c70c3c74f4057801a0c2c3f181b300ae00be1b1800d005d2bbe180827924590f8657783e11aa616d46a24a25944a109282dc2b3054d0cbe1978424944b289482d51ab944a46aa772ca251dc9112e512844aa26b289489a5035944a40d289eca25227944a65129128a4032894911514f944a453a826ca25209947de5129200a3ab28948fb51b1944a47521d8ca2507613e4e5128f92898b2894262514d944a46c284aca2521290f4e51283d2a067289481943ab944a0eaa0f8ca2503e111265128448a13b289484e50bb944a42ea84fca25213d42f651290bca06f289481b50e1944a438219cca25067140965129024a0a728948295089944a4222843ca25210d421651290849f5728947d54a27944a289a791ca251e453bce5128ef29dd328947744eaf944a3aba1efca2507bd3ace5128eb2860f289418342a7944a0a9a892ca250a9a0d0c28c90f1084a45348925267845241d237bc26701ca006407686f70331113e02d844ea4cb010486e52638ae23c2272ac5491ca949862df90b69d0b15fc742493588ea3ed2454c8a9126946662d9854a8eef1ddc8cc525f874a17042f246658c0e1992753c5631d4d006e249801a8d870744361525d872a1af272bc42b1cad3fc62ad8ff09d97077c76547b58b6a1ed292dc5b523a105de2bc8176a4b3264c4d8806f12d538ee71d8722a4af15942f65255874a3a6279dc5811e75494e36a802297ef0d6c745466b8cd63d624f3c57117ed26164c289e701c625d24c2c0e501c22612928c1a10b0206222ecc6470bb1493e1c88e629c7738ec7a2524d8b7e3912734ce69036d492e023830d000e05c400a4f1b869a15ec78d5249803e212a76bd0f9053d28c61868ed6944b289405c8a308897112c2288306a40b158490242818502491e11281b49daf002476b5093a126196a790c4a11e4141362b0904ca48b0d2c7625243872a395a826c9c9209a05ba920c4ad1dcd449e0208090a063196c8189126a47f063410f818e8d27002c0098370887f1a4c851843f0d2d128e24e84a30849034e25180d2a45306844e451078312061c2a992289d8f05840b1862c8fc71584883452b857e1a521aac30d1d8d0bd6195835485df14cc17a82ef0a5617d43f1869e9d97159c0b5473d8e7a0a3a2f0cecb02da178434c41138226001a130c2d904c148f62b6816aa4770c3c786422f881a08ba91cc03903ba071a91bc1d7246b06ac0b54fd1844a3f42919c587215548c615e813ea29f09c48a743b7876e06da917c6d50ea2009418c80eb0856036a916c0d701b613fc09e522b8afe1562069c0d301f148a600081cea447011c2e4909ea26b44d4911508b8b86422a850c19b21411f9e00781868297149c0a545058a0a04f2398c7310fcd42860eb90a10a9e05aa394c7290fcd08be11780a8a143075c0fd90a0a27b10942b4905a82fb192c2c2800f030605f4320910305d2) (ReplayFast.packedGroup 6 0xfac3a0497592ee25d44bd90858a160fac35987409de33a9c2df85630d0a179c20286271de205aa828c24523ad099613382648f8b47c43e29104867b160c23a833c9fdb13341834fcb8a2e11fc29e84de9f7f0d347c64f3784b2095c1534b8d971a109276dc5c509a60e1a3a2c3a50aca495424f8326864715941d2874521ba0c9c19183fd0895034e13d80d29d9307443f14eb1869615cc7584d3d807641a476490ae83570a9c85d81ab02cd078e2b38d3d210a078a629c299054d2fde12280dc973f15c41a78fed20351286250928a8d8307dc3608f3695f73f2c0b74ad18026161c0c54a0f82561e124bcc4d5008a0e241ea83cf084e10a45d9849709fe0c1a4acc94912af02f44a8c0b917d9252661580b7195d05de1268176928f15fc1ad855f0b4a12845fb48e1894a0dba460c6850ad20c8c75392670bc91cc63428eda8d432b440578ad681070c3c021829d1fc6001c090808305ce4142134c8e101d22302129c63105a209a407286a10e62094a350c6310d4124ce1fb873289df038c072897889db24cc4a8863112b1139e27384ed09d213ac4a444ed89ce251c2788a0e89cf139c27684ef12ad265600e801f0fd122666138879816e32aa408c0b9173d202e40587ef00d22042286c2d30d9d12a624d847e87e3084400c8fbe86270fc4273831284cb1ac413242cd8a1614344d9428389520a0c32d42c985920b44166899490cf219c924888090cf007400c88e485ab2264433884b10f20b5407086ce95f31dcc6c94ae598a602e46c040ed819e03b2350c2d10d411ca60b9872885af0b5c34e4acf95f22bdc5678afb25322b9223dc53b0a8211ea4cdc66713350e761ce8306a44f489c32a84370f81475e2b191d6a2db16fc8b652b1a26a1ba2956c045099214ec29b815d071217041e1501b8aee406a932d265008211241e88744850309147399215050218aa88bc34b222d410e09580d69d830c6476090429ff3010481946b58c0a3fe435a52a5864a100c1df4f8785be18f47c34ec58a8e3b1294bc54f0c554a5676f85590b060dd2897c34b1f6e44ba93cc4051dc948fe26a928ea09f148c827522b899a4a12900c00d1fd6164c19f445789fe115a8fac585001e47d491f82a6a333181c8cc51f9801e47d289bd02d226d46e62c2924ca36712e47374e9d9d3a05aa8cdc51709bd463e16c82e30231453e94182e70231451e0608a90a2870c2c0098006a24b090415350f18b0a067412b8188a00316d480040a1806a0282830c25d05f6091a7cdc0bf1f353f7e1e48fdf064d0d0e2c18475085210941a190f10a3213cc85f830681db09a407280ec87e70acc8a7404d87e60132094c6b307d204a2829c51907f60c1a81ec1d7054e0b7c17481ce9fc3129432c4f978afe16ac8d985a69eff087c18282ff0b8e414a1e9c35b0afe157c23a833d17ee0f4c2144ea18ac247dc7504e65861648aa722c03b2065389e2b690aa99b312848fc4cc78afa46e265ec605252931fe1cd81d30bad31be1e483328b27147c2c94c6d884e109425e846f060d0cee29190e2863b011426a9129226a0d54636831d0676108a636c39d07461f0421b830708e20f5419e4c6b87364182170c5710c0a191c7f041858b72451a0c1c183030a0b82601c5570aa2300a633c0430b86077c7658c03839a072c0b7907f043e4a0a5f3c6110c16389a5d6ce97238648025d0c1ef20192d0e0fb81930f031b043914021812a0082386c3951cc9164e19187c107f6112a19cd03d1ffe0fec19c44958fa2402a1ccc0c117cd09b62b9834b0e221c3438f86d50ea21e04805906f004a3bf42c983e90a1612541cc826c95bf18443058cd894db29b41a58f9694db29b465e45d987363c2222fc04720650dfe018802d08160db21bdc0b9017a2fb41bd80b9255244d462b437ba5524a9405c837f18ce2b7c30585d90ace31242b9837b069631dc958845e95bf159c8c745d981720dfc63392a9254a176456f84751f6a10a421291250856004c006856718ee300c53085b90aea2d9256fc56718e9176605c837f18ce15c495492a50ad615442a7854d1c8a31cc56f8013001a300c53083530bb12b7e2a8854f0a9a391475b800715c2010c7bf85bd18290dfe2b092a9254a15ac05c914306fe11d459f8adf18d12cfe308860b18fd2b7e8a1847523a63e021bfd2a52552450c23183930b6a15842b580b915be182c7c08b3f06fe2d0c8bc8571189d2d0e623857718d92cfe59f8c470af6300259fd17923352b7e635929118990dfe95492a5228611cc5d08561252e1c842da855101720dfc75b80071d6a010c59f8adf1686304c66381d3037210ac1448f7518dd2cfe95280b9072616d48bc8c4a86ff118c1c985b50002002c0078bad24f21d3c36d876907020dfc2568bb302462d0c8bc8adb14b62cfc04a80509687311c1e48b42a4f30c4418b92791e86418452f4bad801e00040958bad08422eca8a1c429084a12b42158e5895c30e4c5704bb38236413c08f4bad82561e648a18b8c975302e46254ba1a55244d4952856b016602e45d58bb30c1615442a7854d1c8a15845d78bad1f024ab42ba857117422ea295ad2b10a95387630a860b1c391b161e486c486f73ed47ba846308564a441a58f4306f63b0a71ac6150c1638d294bc751252d176612685d8a56715d47c052b18e3e1d4419a8fb788c6)))) (q (q (ReplayFast.packedGroup 6 0x189c77882bb04fa16fc2f2864d02520a9c352916d0cde0a6c28b85070a76006c0b0874309ea414c16e928307e60b1c31785cd0c32197c06c80e101de03b434e89c11192271c4d989c50916055423c40ed8fbe1f843e786f5011226fc36788c701da2672077c9bb12ce264428689aa81c318bc32f80e102aa03bc00b801f00324a54462888310fe221c442851905a903be135814304ca03bc378823b0d3a25f429a897284cb122c247898a828709ac0a1826505ae1f8437a80ef0916123c508426584d628544ea89eb091614d20a1c26b04ca09a403781430e0e1bd439780ef1daa122c24789ec84d324c44f289dd13c61acc24783ed0dd5099616b850d0fc21bd4077848b091e275a070c0e1113e2284452850d115d038613280e1119a23f428688b881c3054c27580e1099609a424289030a1a233a132c15311e623d446588d70562084413244cb87da242428688d084d30134487890a81c3149445d40d9a3ae158c34286271de20aec13e85bf0bca19342498129054e1a948b684cb0cde0a6c28b82690b06141c29d92830e8613d482982dd07e60b1c31785cd0c32197c451815301b2113c02d80a9002e05841dd806711620c4404e80e10a2a13bc292c8bf117a22dc28cc3ed06d9145648188ff11b6233c10a872889df03a424288d711be237423cc3ed0099038646c88f701d222e204ec26b013a13bc4c580e113d9036677891d70576158c342862704fa0a9c2df866f05361d0c16e83f3114645b427a90532506186406c8ec720d222c41dd87c106220dd400b847881b3475c2b186850c4e09f42df866f25063bc415d82a705ba0a6c3a1916d095a0fcc14c839101b2139e046828503a207bc1b98b331cc62cba249c39f07520c1c26786a322d911e63bd884304d602721b9c08d09ce2d1c3bd88430926033c1b9847889cf023445183dd16a6049456544a591461294477896d116d129635880cf1421124e3bd8843019e01a6488885b00d224a223cc90d00d6215a1eec77b019e210a1b9c77b108601bc03680cf10a50db6242804c862712343a0414b80363f72094c1e71de10226274867c809b1acc27480888037475c77882bb0ac61a14313827d0b7e1554186800506160c24187896f191e006c094814b009a118c13482ff23fd0bde29e8541077509a613e82a707e60b7c8b686450cb614f4905414b8b7e19cc337851b09ba14fc27a85e5026f08a4300412986da100c90d404d8d0a475c2b1862704fa3bc44b7830f061a0aec2df804d05ba0a9c11485e502962462026c68523ae158c313827d1de225bc15d85bf20a207bc09481370bca08a415382df0b3a158c34286270c3212940268837100e033c3ff412984fa07bc1878309061a040c8b682df2179040e27a84dd0a760eea044c7330f9e19f2026c80f106220ec41b882d107a054428a86b30625006e8eb8ef10576158c342862704fa1a1c11482a7058e167c2d085df0ca647c42c48005191e25bc1878003061616fc2e686190cbe09148348137011219cc3378f850a3614944e8837323b20244117859d02060f7400d87fb1052209441088031046124c35983e90e81006e00d87f90fea1fc43f487ed0fde1fcc3f582ad091a099c07480cf0bdd006e273801b0d660bdc2978839102a207c4048801019e1bda00dc15702521f3c33e882f1032205440f880910662004243821304ce0aac00d804c825309a409482ad105d0f76862850f101909a609488130e2e1ff2094c157090e24ca081c4e7101e20c441d8837106a1fdc4168827100e05442898103091a04a2044cef10d0e177c342896f23ae0aec12285630c4e1684834813709ce09f411482a70b3e17e432991f1061e000c18685cd0c32197c16f82dd07e60b6c8b683dd09ba141c28b85190b3a022487a86f30cfa1f343e987050dea09a44078817103a1fdc40287fe87bb0c3c185830d04fa14dc1ee8479011208bc2ce86f30cfa1f343e987050dea09a44078817103a1fdc41e87ff0a2a201607090c284d309a4415880510361ff4076c48501d909a62438269168e1dec405801f04d603ba379c82f107e206440a881f107620044ca86f28d0f1a148eb85630c4e09f47788309061a15542df85e51d8e42f483485a908060eec27a868705be45b2647c2bb0b7e076415382990cde27448db49898a6e13d48d4497b81d239fa4b7d1d71de20aec2b186850c4e09f42df894f0bca25bc4bd8161131127461748a269313001490a90bd20d2420c16f82eb023125ee184830d0b7e1a14337916d053613d40f883ba92df1a142df85630c4e475c13e8ef10576253c4b7866f053642f24b7c5bf0bca100c2a0855504fa25bc85e497584ce05cc744496f84fa1a94910865a929f16fc34282291de60a9c339866f0d4e1a94263894f0a8217e432d494fa512180248cc5bf0d0a19bc8b684f50a3a045c26e463789ea145c183408980060014048808904424a0a252c30f061611f424d90fb0c6e45b21b6c4a506d9235660280b7191d22a68b690eb0d4e416a439c0bd14a9210e16a8843131201a44e8484380d601b44b742d591160b54439477b8ef62124421806f1089228e45488a301d2039444f46cf929e258448c892f12720b4436748b5a3c21802358c0cf09dd09a613480e901ca22dc45a889f210a22fa134c8a312ea143c071826911aa235c46f86b112ef) (q (ReplayFast.packedGroup 6 0xb4c3138653060e133c2688f230ab216640f78325020504a634285bf0ac6179431380910ca6006c8f882d323ae09f477883070ab216648b688a90d4e07a40ec81290d0a16fc2b185e50c4e024432991f105a603848eb8ef105763b5a0a4c4e501121a0c4a940a982a61acc3a0836d090e280202dc6b90a3a45b2004c407044e113c02d80a9060e0a9c1b583bb0292002489341f1a3ae158c342862704fa3bc414f85bf012247c400d85590b0204942cc85e50ca60b4c0708143009a173417782eb060e141c0f842eb8b9a1a142df85630bca189c0488653003647c416980e123ae3bc40a1804d0ab2166413e8581024a0a7c1778e650b120f9c29d839f23520984334808d05ae28744f089f3131a287c07486310a190b5e10c82830bee1ec439f82d7048a0baa177c9fd13d2274c4488269142d07c604885630d0a189c00d85bf0ab216642f2865323e20b4c0708143009a16240f88a07113a287450d89e1091a0fac00e821700da0bd4377809a83e31a148eb85bf0ac6189c13e809123e2006c2ac8581024a166473285e50ca60b4c0708143009a16242e682831d1607c2175c06d16690a0e443889b10f621dc19581731a0907c610c81f10f621cfc3d3876f07da0a0c16bc9db13be273c242801d05e90a0e1f6806d079602641bb8282859319cc28d866e83e30fb42fb41438b7e158c071c59b0ab103861fd90531d6645b2026c5630d0a189c048865323e216fc0268e6524460366895916c809b024400d85630d0a189c2df804d0b321562026c0e30d0a475c2df85630c4e09f404891f1217204942c485e51de2173430c865f04c203641f3840701c2274407e8143135a25a44d189b5137e144c02641438286142c28789648287050c1b689b11386269c4c9925906560f320a1c99912ce26444d5897b136d03f60a8815710c5038606c83e701fa02442b182610d0a475c2df862704fa47c485c81250b12179477885cd0c32197c337829f05aa0b2416b82cd028607c435980e10c62246c4cb83131331038607089ba85af26b44e089a3136a26fc4de82ef0a220136246804c81b302442b1826101b21a142df85e523e20b4c77881ef077507c64e386311339036634291d70b7e158c313827d012247c485c81250bca3bc41b58455118a036207ec0910ac6098434285bf0bca47c416991d70c4e09f485c81251de245b487591a905be14ec45481f1044e0eec1b5845501b303f445880d885a716fc4c4426181221a142df85630bca006c35c8425123104961308f8481b3158c34285bf0bca3bc431391d704fa173432f81250cde45b416a829f01b202345a3429f85b6289a06cc61901b10a0e02583ba824b475c2b186850c4e09f477889d1011a16fc2f285cd0c32197c122805d024904a674583ba824b03645a340e38122158c34286270ca616fc2f291d71de20aec1cf83a921f20c1c267916d21d61d1c353829e81b31dec80e848b0761024634285bf0ac617948eb8ef10576189c13e85cd0c32197c06c865b0506468c9128541090604a44e882d707320eb482e90f90e8602440718161076103c652a8a37024a2942071c743032200cc07180f102aa007c17582d30a2a13bc28583eb009a0bc444e44ef929a13bc50b42f182aa142c026895d13c213ac067806d05e114564ad8a1d09df1d2437c868085a722544aa8a1b1432284c1fb86b305a50bae00f858f228e2ac2078c19100660e141fb80f1114e23e447d88f711da1adc169c50b0e8103c61fb815701e2241c47f84ef11e103c600e858f156202fc53740e38e86038c1c288e511d6239c47488e302ae1452048c227089e02a4153800900820bac04840e382aa1d0c28c8ba500de280444089ff13f2280c4e589830d6e13c4071406f89d6033c0378885140a281c4fd89cd130e1acc071c2d301c64a1a037c6b701e221c443f886507da0b4c037888302aa142c071877c81e3086413580190fb60fe4078451990b2250c49e8941128a24fc28ac3f909df142c1b644dd91d6033c50143b189de137443489a7134626944d084f10761137628a84dd07ee1acc34187410faa17ac2f989bd0a1626ba28ac86d10d6421443744ef923e247442a89211246249428583eb02ae013226ec9b9137e26c44e184eb0761132e06788931116225c440850b12ed124e42f80cf112911e634080cf14350ec62858eba870b21344208849108e421442842d78ac61a1406c922523ae189c13e865b0b7e179416b8673070a0e66778832503de0bda16bc1290ac61a1431391d704fa036432d8539234d04a68eb85630d0a189c13e85bf0bca03648d1865b0a7a14e48b6922505ae04a4192824505ee41741cc80b9016e2eec65443999f360e645f042d7a2da1a142df866f23ae3bc42b1862704fa1364779832503d20bda16ac1150e8504a61d6842509b9036634285bf0ac617941c8801b23ae3bc415d862704fa18bc326849302520a9c352866f22da0a6c14c83f325060b7425684f520a61d0c0b080d909ba3ba41d88307067a0c947718407048a18e42ce803306e6139c5d8877b016e26145368bb881b3475c2b186850c4e099406c4269843625d2132c2450b39050e0a189b51332259c07480ee8287038434e87df0fca1f3c3848089137e26744b59259136203a416740e19382271c4d989c5124e121435983ed0e8103668eb85630d0a) (ReplayFast.packedGroup 6 0x135c041420f84e24182105c1db2079081e2dc8fa083e349ec93f41e98bc2059a06cc0d91e4d006e158801a83b30d749004199800a300a0cbc5b718fd05d600983de82e7160486c40ed8ada03b20aac30d1a79054e2b38c66829b184471a414b8c2e2f9a0a4d0371da5050e2b2925e82770ddc92d41298aba4702092c4f520a5045e29391d8820b15ac7a34103a14246c207ec64b0aba189c15f91c081e3190c290864081df090c34790d681db40a41da81ef20d2023c2d18ea501b103a681f8ad081c340dc00340d9a47a3b4488f86bb0b4616ba067c5730f2102a6322864122be11ec291849b060d02762ba81748137081c11090270415024605b8c28811347cc2d2406f8182351a035c3c91c2501a62de8e6880bb0304711405b85920c1a026c0b917610076284801c80673d74712401fa54e361a00ec37909c61dc200dd0d309e21f5a00cccb91ad1002634285630b7e189c778801b001208a400c85590b2a43a200cd1d71de2002411485630d0a189c13e801b05760a9c01983f305ba007400c840d02961654300401d9de2158c3428627001208a42cf907480331a142df91d71de20aec2b1862704fa002411482a7003a0064026801b00660b7c8b682c70b9a186432f8601003e14fc1f3862f02c203f42ac8639048a04ec2ce88b101de03b434d89c1138e0b341b6404da3ae3bc415d85630d0a189c13e800904520a9c00d803305be45b42ca866a806716fc2b186850cde1a9400f85950ab1007e30085410cb5007617482db0cdd00660468ef10012177c2b1831f23ae0aec342862704fa08a4153894f003616fc30c85590b2a180429f85410cb618bc85b86a50b0618e4337916d053212b412281ef0276167400f801906e62ec400e84e716662afc1ca8b30803b0644019877b016e261400e8a6d14d500660c88033011a3b6c026877b1086006402d81931809016e0638a5080331dec046819100320f744c2801d178a0d2c04e404d96aa064c527401f811a06440198c69156a00743bd8b92803b007c4c24019857600cc451801521ee016400340098ac61a1431385bf012247c43298e6500320b2423f868523ae16fc2b1862704fa02448f8801b0ab2160409285e505a6194c00c82c9060e19cc1f3866f1dde0b1c77882bb01c2274400486b90b3239940a1804d0b12173432f8265011a1864019801500b600740aa826b00ba01a417781f1044e033c03782d7003e22741788a1c80d31acc15886810faa1f642f583e50252084410b887480bb228c081401d8ef6007402e405b82261d0a00ec05b042e00743ea80890d06229a02ec2ef117e241c46f890111a603a42898e7e80b70e1442684851095006634291d70b7e158c313827d012247c400d85590b0204942cc8e650bca194c16980e11de2050c02685890576173430c865f053e002403480c300ba036400c86b905be19a435782a70a0e083c2ce803300b601ac3bd809b0bd60074094884e81371f543bc8149120a07c445688bf1202138420981050975007636585eb013604a400e88e880d7016c0aa80a901e201ac17781490faa17ac09484ef142501ae53c806b025209840b9819680d71ec43d486ed0f9e026c1f8814900d625c2078c49302521ea43e7814905060bba02dc5330a6214b402d8385099602a408b885c80b70fdc1fc83ef13f5006606c91d70ac61a14313827d1de201a406181ef0b7e179402e82bb0122194c00d91f105a6038414f80090ab216040928599028601342c485cd0c32197c8b6859d006600641f3852d060e016c26884cf011a0eec188837301e21dec1c28b4707de1292078c533018602a408b84ed013a03c208bc533019e14641fa83eb09dd02a6433801f019e146200cc0c300ba09f414f85cd0cbe02a410c812902a61ecc3d480670e321f3c08b877b04d60664433801f0032022444340a98152085c10884931089045e28e82dd022e0532054c2610152065e0f4892c8153099c0b980a912b6257c12988aa815307643e98715032e219c06788ff120e23c428580a884c323744f780cf126d03662b186850c4e16fc048865323e2399411d80d883d3276406788d083b311e4341890682a71adc0f4812902a61ec43d487cf0d060bbc0f884dd044e033c27582a91215040e08181d9128a21844ae892f04d224e211dc521234d01a6048868523e216fc034823b22da14848d4423b80d2158c34286270b7e024432991f11cca44aa113c48f091a23aa0f8ca03143627c444b826913b507a62fb87a70f621ea411d86ed0f9e07c404481e905dd07c642e8867013507a64b0893905a2144434f41d98cfa02242948955129624ac73f891282071f343ea87050bd6040c094c2190bed040e4a68937122e217c03582ce80d3158c342862723ae09f477882bb0b7e17940488653003647c416980e1053e00242ac8581024a16242e686190cbe07c408183e70a760e7c8d4866905aa01a409484ed01121f542f58ead1de6083c2fb895f126e18c44ad41298d0a16fc2b185e50c4e0244329801b23e20b4c07091d704fa3bc415d829f0012040c1cf853b235207c42e68619025101a634285bf0ac6179431380910ca6006c8f882d301c2475c13e8ef10576002413091a91cca173430c806902531e1c07f8eac80d337f40468e1717320f2403441039de21a142df85630bca04a400d809123e2))) (q (ReplayFast.packedGroup 6 0x36c2085c6091af501d60fb868f1cea01d4085810d1cf11a3e2de871d0ece1a3c39141018216040449d44778b6a11da34bc57d21a11a3e087913283b31824589405780ae160c0ec4023868a008a344c5b51dd9115e06b845701b51a1e31c8cca8d073d744ac868321f245cc26c90251f491a0e8b984d921f240946c946818b6e1e5233ed0b50ea919ae05d8c088ca70d3c20946518b064682326c19306d5130e1a6901e87b316dc0e98f38871f00ec2e283d907160e3c26783aa87b300ec1ec831f0756130a322c60b172119063048d6a8c7f49c4011463981fe256204dc09b03950fde2bc85751c590c8e020832307ed18de30786171af918ce05b8c268c6302dc610462f816e305a314c0b91819187e22380088c270e5412943798c2209341bc45df869a177a0d1c1ff0345026604c80228c0715c435a449b88fe126c313422f845e2b7c65945fb9c9e2bb22efcec30bbe0cca2fcc0b9195d17de7b29132897f12fc7b945f3994a445c5f045ef8a863a4a2f0d00b1d86177e3ac842b0ed23172189c3130c9a266a111c5b50445146e28d82768b9b254465745af99ae181c66a431988360c622d5ccc10c163292204c5ab081217fa2d1c55d061e3b7c2238ee70cce47c22d0d0db0eea251c7b7435d801a3fac1ae8d53067d0ea61d48f668b3f0c242b28e9a8b3b0e543df459b872a3e62245c4271f96109223bc3931f310d0605c8be4867302e45f74269861e3fc2133c0b917b909860578bec845f18443028cb08447122c5f540ef8672447a03cc0130b0a06841338f6d00f20964077407995a2440c325855d04463e5a02bc58306ba00341a0826108ee3b92017c1b3219a015c3b0802f00f208ba077c0ef04d20a9c2fd91028b330c0474945698b0a0c3c2b685590dd206840d390a920da44f412344cb8ac23b7a24cc5850ad642ac0d0913d04c9110e2c081a10b4e126482543a988ea11c423685690886132c1d483068b2f4474785809c8b2b08f483e441588c6105220ec5730696400220bc393096d105621581a4862b152420b8f8d082a10747c78314882f1d543ac8e530ed20c5420b86bc8b2710848b045918512345a29ac0b9182d14ce05c8a628a632e4c70583c91bed14be0598bbe8a5b146c322452994822a7c1ca8aaa8a4f491409043dd85120f72292ca910172297a290cce501722fea28cc0bd17c50f7630a83dc8a2b02f45ef4513992202dc6044511996602dc617450f994e02dc611450d99d202fc64244b981762f82259c4b3097232a2285ccb5016e30c2284cc0d1cc22ce2283c42d0c3d09de31f82770c8913162c684c48a0b170492b42c5858a1412264cc6d0992109a1e8c40924a90c7e1e8831e87af011426a83d7071112f625e8f68870f10f41548307070e10a227acd8d0cf23612277c407227d13b63018697057e3c9a143c2871a3a462c64a428789da0a1c1468d7e89db32941448cc289cf3d34272c2bb03e5128625083a289c73c9c83f8e48850f0a2c1438d3889c308944c043a79d5e0e9a1ebc3d712f1137662c8c550cf2316a265c569234a13dc88444c59c22382433c8e0c87530d5c3e043a38afe0d6c2af8088873b0e8c1ce439f808a0e7c2e08045098a0e2a1cfc5c107520e7c31b9034897715fc1b143878a2e147c1c34367875e0d9c74c43db87b6049a1d6c76d075912de23a8e57221902a686080a882eb161c2128175085112d62c2910d08ea05d421244a5808a135489442ef8c2e0bba249c193202d11561cd8454891f0e6c8048316891b3c2c83d448b817232b2243c679032d0aa626482a8890b0ea41cf83068907120c14682891945120e7558c9288f302dc664445b9eae0c5a22ace7b0f35113e05c8bfe886b346c5b381f719c5104e0c985750b2110360fb809c87f7066c0ce82a68487066c0ce856b23aa090c15343f780820e943a290f3064e263c932845a87eb0e4c2eb43f18d1218a202ec05d1b55080e2da8b24827704ec8e885b31c3107f60fe8203144e4a0c90143ef95b22b8456e4175802605d2175c751225d039e2de82110f2a1e3412480e70dce18cc7e7834505d50fb6216912c87d7035484043e786f62c4219ecad7016e2b9a110c5511e1901de06d80d7217e115a018c3c5067900b60008031005a01dc1108ea887cb16ec2dc8b0087bf10a4141c57d05050f762dd8e40879b011481943cb888a3f7a1ddc463095a396a1dbc6110aee1e2a1dac04509b204821d8c34d1e2d0eb63a98f7c8733127431b427984f24a0a1c6cb6105122dc21c2cb971bf60f2470a41a78aa6069c2a786510b4e155c83590f10b2e412a1bcc5791ce23d121b9c0371e390db61868ecc86d70d4c83b435980be01840e8924e8657004c2c3833f0b260d02192c68d0bcd0c86876838d07520c1a18fc3d9060d0c4e21c846f08450bd61ac846d06810bc61788d9909723602178c4b5096e3632177c6090c2636ca175d191067d0b5e30586111c010b562dd85bd1b9d0b4e0578c3285a315ac6ec42cf83fe0a9a166cf372139073615281cc858f2e3406e42a9897a0c1a141c64b198e190c172843484d746640c98353245d09a607781b1035a0a9a0bac4f3217e05d2133c1a120210996325855d0afa440c2d5840906dd09861908f5284a70d2c78a8fb920dd08a627b917e844f0bfc8a742198b6e0eda10bc44d243d084630289e68107) (q (ReplayFast.packedGroup 6 0xc401184750ada0de223ac023006202e405783790dd22f2a1bcc0b90af21d5490b8f491c721c4c3c686051b4e0eb46b5425183ba48b2018c25106f211d40188fe706870d0c615403184a230ac1288031096d0d6e2b686e9068702cc5d84031862209441bc8583082e0ddc8e6847500460c2c63e835b0ace3fbc60b81f7017a423c2828bed09421c841a1910d099a1dac00084ad006244ca1bcc25118560de412884b786f602cc5d886e918750de61288023096e38cc1bb91cd04bf159c3ba80bd04be0de44ac8153182d12de7198377239a0d7e3ba878b0f1e394c3b48f7d18e1097e5f88153211e306a128c251017247a423a80af221a1094256842b1796448c6b48e591b4a11d4212842b221a12b44ac84b724860e445d08b1080630d7c0184251804602e48f486b304a215ac0578bcb060a1ba412f8d68860b2f2c9049217020a349a12fd19d1b4a2f2c9208e6e84a302e4011825104be008c05c87ec84bf02bc01180b90fd635a40b8825f060a09442b692271b5e36b46d58da51796367433c90e50c8e13b44fa47eb8fd609443f6c3eb0d6647a43f692171e011fb651981911d951fae1f586b31f0236923f4c16d1fa205ba3f2c23d13911f862de85b91a611f5e2dc8d4e8ef716f42dc8d588a0302e420b44a18aea31a220bc6150c1632021adcc71082e30ea182c35b0a0212841828e848eeb15e463d47719b56181c6d747179b46181c6cf46ed9a52181c69546898c2a182c5ce45a18dda25622cec5b50b7236a2182c3ff060909461288dac8a23010c4ac44b58cf20fd21f5c14d0ef5084661f821118790ea663a821118e50d5e60080b71919039e2b88d14804716843df80e700450cae2888605045e03be05b8c2c81cf039c4ac4091812232b2073c0ef0e2a12d4077929901ce05d66d586051b59039e94c929f0106161c00984b501de36740ba84630656307c5b38d6d1ad6346c2b880e6865712d40778d9d1b5a0c2c0098eb70106161c2b88689065647743f6432b961e0f9c2df8ebc81df12d405c837b017a02cc75e85bf18d22ec437480ef17e22f8c3eb8bea81df161c8e98ebd0b7e483c8ef801306163adc3749299167e30ec57087ea8047008c3df85a101de0d5a17acfc3176d03be077894885c302dc65140ef896a004c8f48fb305ea1dd43b886a10ae218343f68717075246ac0778191068a0b8461680af17990bd625a858706561dec2ce856d05e90cae1f584471e520caa38bc71717851b466b6860d1add16766b491e9096a36b4009857106163adc34d87ea86af008c2d08d9c865709148189296804702cc1bd80b90f7e12d43f787e50b3a25642c3835d096a1fbc0098c890fd20bd45da8b2d14a22b342b880950f1646ac07786d100450bd6009858705ea0d74195844506ae12643f047ef8c221854641459d8b3a25623f6c3950fd71e2c72987ad22ba0c5a2cec0b90fd2167461d47e986ee47322cec30b00263adc05c84b523a6004c2c3854b0b3a2b8a3f2c0b90b4231a23f0d27308491f5e30887d68fbf16f469247db8b6a2e523ecc6110c162e6a3ebc0130b0e474c34447d58b7a16e469547d38b7a2a1a011c19100451dee3bd86070c0a36d23bdcdb10c1a36ca398cda90c0e369a11fc561048a08fc22382171e5516862d08c050b4202e467745a180263e4a2c9c6110c2a3462271c395074500be185800d005e001a221d0ad08850fa62b684e2870f10dc1c3401d87d2007224cc53d0ef50f662ba83d880f301e424c45078c12141a250c541094115fe01b9210844f0bf4113443984fe2bba191c56506450c4e21c83128a0315fc2d044ed8a0213b2190c5c1064114162dd8ff684c30884823410d8c2e0432058c0b104c109a62be826889e713cc2c944c1874a14121f5c30f1d010f4e2df8730874716e48da431d863a0f5a0b9c56102e50af615e83ea84f3087c13c42818ad60a021b0c5bf11810d6e1e9857f227a1684238835b0abe49e47bb43058afe16841d18f61060a19621afc35f06c213023dfcfbd19dd1e1e29a8d268efb02dc602477b825a3eba3bcc0b9180d13fe05c8bf889830c1c260842309fe2eca3bacc2f015e2f3a3b8cc31015e2f423b7c58719dd1d9e0578bca8c7f14ec811441383260d4c7c8809d0c7e104a3b2c03f236d1d866c78755810625623a4c5b51bad1d165868e4f15210c663a683190f191d0e2de8d2e8e8316d455c473f818202cc5ea47338172302a397c0b918650136059804c8e5302bc52c47158e2a2f2a38bc0af183d1c560578c2a8d731ae461146cb8d961c2605c80b317451c1e1ca8b0e84670c2c72f406f80de19ac69040b5816a2f5a0bcc57b0f1a38fc71c823302f113ee27d84588e0b0744507468f8dd21a3a336c0bd1855052e0a58d96847719b411d86728df316d46fc46f78c16386a37ac60b1a911bce05c8c628de302e459e46ef8d0a435a376c0431fd11bae0608c448dcf04ac01b84d71f6a3cc482787b689a30a747f187b706e613448a046cf8af636fa365cbc1015e302235dc0bb184d1ae60578bc68107020c7da46b78c1236aa35ad0eb047645b2359c5791b591ac67a88df08d5f360405d8c228d4702ec62b469f8b063a8a34ec0b9181d1a6e1ca8b10820f118c3b284251ca63de2080c1011222041c4bf4699816e315a347c0b1016e2eaa27bc66f09ee1a62086c60f0c12) (ReplayFast.packedGroup 6 0x11442348439b3216ec69043699b12181c6c642ef85de0da23f5cdaf0b663692307c60f1b251ca64218d2b0b663492313c72914a511562b984548ac70c3c2b187ea87773f9c1dd8ee681fb192c31380fd087d21362dd8aba909702e463c48498172315a423c5c1247d0aa6154928e908b16ec3e848438b7616dc6d44841874a125241fc5b10fa120f6303850a9077153c37446458c2e191241ccab7069a3752408c0b3017a204241bc3c91e0920d622382c684cb11bc13248338722448219dc11b06762eca1d3c4d5226a438c7b483a721bd129e25383748ee71dcc4178d788ee7008c4178d93105e1dca3f5d2610fd520c635a86ea905f0cfc5d4482d872a36f2414c3a522e51bd630b86f4903b160440e482781822c62412c2b701ad205e2148817084d208e40c89589043359c3e88a92903f008c6bc481d861e3d6240dc0b9239917ce2f98ca2868302f41a04815902a36b240cc34d1f6a3dd440bc46308563b122bbc5771bd615c46f145778aee15cc70745f38be632aa40ac5771af104be2638ef3025d1ace3598e168297052c70246f98df2379a3a0c7411559204e05f8ef88e871d0c696480f8b7a385a1f6c34b07d9133e8ee8d86889316fc004868505921122260c5730aee368225ccf891bf9114e2bb8d568433002422684530432133c25c4137898204dc0a1480d8b6e3882405c5731b39201e66885b719351f567ae88068a2b1f5428a8d1e8ef730242dd8c308b331dec1a142b385420acc2cc48099b5e02cc5ed480798c202e46c948059b5e16ec69348038aee15cc71646bd9c621af46a8437986f216a23ebcddb0b7634ba35ece310fad13ce8f18c16850713cc14142d385a62f4a327c00f1f8d0da67148d990c0e3652044c5410c9e0da4044458786960d3455440e99f220e4c3a787690d79004e009858701d208b47ca47ff8086008c3ff44db89f2136a37ec03f0df920061a58fb720dd1ffe2e483e280fb01f450743e389aa057487683e287170d341c547f38afa16a21eac7eb07a91f461a692b48f8f0e548bc46b58b020d8a27ec5bf0852109c35a823b09fa456228fc4d5084e10a424b847f0a3e4ab21b7c36f01111dbe87c91730dc70f141c88fd48d771f448b446af801e3ec2335c5811d3d16860078eb489931b9403944b980820c7c8e24495888a3b421c3c00120650d9e1d2856506ce0e1c19342a9855210ec264435d86960d72129c54b0e3e1d44129435d86ba3d0a22ac34f09290e2e80f854a86bb3ee47f242198b82010418f84850715081e14881c681031b8c039405787360862006c33f001a008c357400d801a15b40118057067e1ffc040860f1b5902063ff800d01020cfc3f985a10ada0d742b784b921fe423c5b9400d81020cfc006830b000e19ac2d08d6908aa3adc01e802f16221aec1ca8575040e1dbc5b9860f072a16f410c8daf1b4a1ff46d6476f8aea16f420c4455867e1fcc657421983ee15d40e984550432163c3604419872a1062335c0231b25020619f80810ada1dbc1ae40818ffe0cfc006830b0b4235a47d18eb70f8e0cfc2c392331fb202042b381f5068a2c4422a8da48b4316843ff833f0cd51ffe011833f1b2502062c380808ffb0c2c2c1924c846f08dc11a8e3a8ff743843b247f98182322a19fc02325510206006833f1fb2067c04041bb83ee06ea3fbc5b51b4901262b3808f02de077c024414b8b6a3882086c10d02951fd68e38e248fe702fc0118f9c88db16e46ed427784ee11b432e412f825e047a3f8c5bd1b951fbe8ed8c0e87cb0f9458147d78b663562246c48d1e1d1a2e1a9866d872a3ae22fcc39b20f5173668885b31a2d039e0738d0e8a2b16f42dd8d8c8a071f5c69d4471817214521ebd00715290f567da84d71eea16fc8ac868b0475008e01180111f6225621d5c39503090e7e3028a968137077404d8e82863b18145ba402380460e7c18e85cd073e00c47e1439f873e256401180470b9213541eb84a5226a0574876909507aa2ecc28183c3060e40dc8a4439f875611c41cf8bec88e30eac336446d85fa1ab21d5c39f016e17e21cfc02321c6008c89a804507ae13542368471073e0eac5d984270fdb0af43f445e58bd217940f691148fd73ed426b86b48def1bdc6c5477581061d52101c20316451d5605e8cc486870d0c70c45798c2215e2359c5711c1515e63028d888a0b339c05c8bfc89db1a7468f44bb8676053a250c4d5008a4a3a23ad135094a24521bccfe10b4d0d7e05e8cd686b702f465d43438b7634fa011c3430046315a1a1c0230172361a182c0bd17e5097e22382808047008c5a3802301722dca018c56d0dd1008e0188023126a2562011c0310046097c3aa91dc84bf02e43aa91de80470c146d68305004600c41a180b904be187c93a425f967e097a182c30518560c1401183430c22097a182c02300620d0c25d83f706b602e4057830486b7008c018834309760fdc2b380b9016e36ac65786050106423c693434380620ddc1a185b50eee369404180bd19a10d0e018834306b649dc61780bd01664a6c5f8435b86860d7c617835b00460d0c1af8475187d0d7e93b83438062008c1a1913d06f230ac30880bd01660d7c5d3929917c50de601880b9015e256494c8bca86870de4250856d0dd20d0a250c3790942008a25bc16d248e05ba250cc2b187611d659f835e86f3))))) (q (q (q (ReplayFast.packedGroup 6 0x217c787409f80464402031c063020215842b387d5004622743b28d5f1ae235d49598d7680c704042b085670faa22742bd87750fbe020c452837b11ae1fdc0ee80390d8a233c1c8839300c6208404f8b7091af15842b388c9119e16d404848cf861e1f443628253152239345b748a58eca1f5446887df8eea15ec08085610ace1f54187889d119e1d943ef87d10d8a234c02588a504a60e4c5b88e4f1041234e2bd88c904a63e046cd48cf8eea15ec08085610ace1f543b287df0f0f0d746c14775913a35a43b2c37b02031f5401181010af635e41ebc023053315ec5d441018faa008c0808d790faa0f5c08080830f0d04063ea83d7004605c43ba88cf11a2040410590a502b60a62173c3951fae3f5454842999b3a435458841018faa0f5c3ba88cf11a212fc041815b238604f40d8876511160a9c14c8023214a08343838caf221e0b9c08048d18106143a467c775119520d60c9867c8eeb1f541eb808302b605c441a8775119e082c59b83c9017a333c86a8aec919f1f54041815b0eca2cdc1e48f41017a334457681df072a1f8c7ea8a70919b111c5fb483587ae1f5404188cc841712fc041815b238604f42e3830f007e39341fb8199106a421c10581d7118205b2466c89d19711dd63ea877507ad10567ba84151f6922963a28b6e8ee70e547bd925c84db064c136840c87af0f5c3b9478780460d02309c0230bf735e40118ba88a4b008c62143d78f0e1f541eb88cf0bf63dd47da842b08c614942de81a51c151496011878d0fa23d0c3ab83370a62401c29245fb8f0e0f5c46787d50bf616f43aa84ce8bf70c3c728878d0a961f443ab87510bf602f46c38a9516e636747278613162117ee1878cc5199e2d4c53886130bf518ae1c9825287af1e1c1eb8621914a133a1ebc7d500462274315878d0eae23343e889591f6a118c19b862107ae4292310c7d509ae1f443c88797061e16fc76f80e31096188411c92050a6518ae3ea862b119e1f4446890070a662a52468c54b0ed61d443ea89571b4a3df46c348cf913a23369508d688c571e1c3ea862b1eea1b9c21588cd1ca22e542ec8aca919b22747288b7c8c571e1c7288fc481c70c3c2238ee71ce648541228ec70c56199c07148cb913a35a2383c7f7214a1eb47a087068333077c765819901c111de3a480b7100d00461858010879f15ec6bc40ab96b611dc692402f805e41a47ed90af035a0f3c05546c182da1b040b743d99a3646145b3918707b23592249c171086a2a242498d648e171c2c7f148c9872a0f9a463d0bb02d5231669d8a7f0c9a2d7a3fdd28d0ff5230621c81b4917f470c91b8595054d22f62e382990d4a13da45dcfdb215e42cc8854749982e16dc63846899ca22cda27bc4f70ce9192e060814a88f71d246e5436f836606c42b08e951d26410c3f44129a42a06b40d98245036215842be81290c9611341f882a70d4a331c23d836e853f02f465b42798362158416d868904f20a7c0b5410b9172042c6b948b98c2e182c6f948a991522daa45bc23d224922c605e8be4915f1ff46f848a58172472a3b2d1c30362222c87082a705321d92322c645114922b66c486091b0122ae30b860b1c4522a63ef88a890f721ec68f48a99ca2347a1aac01506a9229e8b78d8e914b459c5b642f385e62a3a105c23d041605ac7bf81b48417171c0eb820b251a3eb237ac6f5114734843048d289143052c44fc0c10fed227601887d4913702f47288b50912f1e3c3c68e430eae06dc7c68d4308d6303a1d1c3a3017a1dac6bb91991af521a65638b8316a221a45c44883910616d42dc8dfa8ddb1bb430a860b1ab9225629d854124f903761808139027a09ec06e4851817a2142449c37b1ae90da670e83689117075c0d6816a88f311e462f4887802a3b4a0fec1fd039511a661584691af119f604a867d18dd220e6f285b31bd9220605e8da490f739445b548778eaa35c243acc49017235da3f7c0b90fdd02fe06080bf195900460088eb490e300ac916486f82de42a43f484e1023d21b6144917c90d7314405c8d7e90d30e5c0c24233807e08ca408cffd237607740d680d500c9200e0eb8297054d1f9605c8c5a8d8307440c886c0825f0c0409740898afa022225ac5b30969110e2b0844286cf17041b346f78b7e47aa2bcc5790ded0fd62da83f48d1306c482645938b26467a327c689235902c640880b08c7f00f432744b9900612e21fbc30f000d039e1fb80e6836306c43f245378a6e18fa228ce6f1eb638fa1d9c565076611441934081810244ca433c79b1cfa065a432c3c91cd513268b480950991218e9428bb290c310ec09c485f8e261d4a42eccbd08d60d3c7af485b804632fa406c80d1a8d1f4e3e985bb0b6e31da3e9cc1d0b66305228ec51d0b721f4a28ecaaf0b7629fa0a7c51d029d20062dc8de687a3474c63441438b6631f209bc14307a204da2f0c573069617823a9c7530ebe2002197c42b0722419c1e2832e90b30c3c7f946218852109c11d842b0c411fc62dc850a8347161479b800b031a068c0c747438fe21d0a42bc6170c16374a42ac39b1fad20f61cd8e3c8f6b0f243da431d863a2dda35bcb130c0e2c5217ac6b71b2503be2d7883d01dd02c605882f48fbf21542da87de90ab464c6c24853a3d2361a3fbc7f71b0d214664c85b70b76334a19cc0bd0671213e05e8806908f) (q (ReplayFast.packedGroup 6 0x9ac6bd42918086076c1489280861716746c285b31b190bd6438816c85e70a5c021812b044e48e2128c38b152903ce18080f304a206ba140d19705020a8a168d0410573180481c853f0a56422a140c2df20c902a605482ed0242046435484da849714e428b851a846700fc870822f839e200c0e5422582e2076602181d88433036c66c84568417161c1a585b91071076600a80068357054c09d41a59f762a52017c02f00fd05d66d98b75037632c20a0c303060209040f5917a827b042c80684ad1dfd042e095803724321eda084c24103d605ba031c1f70f0101661e49012802301641ff801080af34746ba8b0716d2015c6bb4011802215ac04e806281bf481c749409d86f60bd202cc0110ad6018c02c813d01be027401180830b56008c318409d81be04f402c80110ac215ac2b3854f00c6151c2a4889d090a042c4538109001a08cc179864503260d4c09481d90072077426881cb03ea02743888e390ea20c647c8847882530d4c1b590632119037e06f813d00b2207a06fc129027a016400885610ad6159c03180df1146042c4538109001a3984179864503ee10342cb871108361d447c88d9081bf04a409e8059002215842b580630a92042c453810903b2003446482f320f6064c1a9848d0e9a399c20f86d3004a037c6124129827a016444e81290046357a09ec059002215842b585670aa2153c2a680630a8e05c409e817504160d2c10c803903ba1eec0e581f5044a08d46c381ab045e0694726831d079210740a08e8c835700e40ee9027214e416454a8e4d035e096c83281ab0cd2026c06a8426846b217c04e42258ad60bd20a0c141185108662a482f50106234410c833c841715842b5916f0ec106961cf8a98827b069403180110aa2159c02c813d02ea082c112834b0652151c2a48823152a393c8528e7707263692112c20b009605d409e8059002215842a88063044a32ac37388190e89089602c80110ac218ca105c1a502ea04f402c80630a92082c10c8b10841700442b080591b39069602c8d8682eb0164465413d80b200442b5856700c604a409e817504160d2c6d383930349082e00885610ad6229c03141a591460c546ca4175802215ac0848062827b04f4094805900c600442b38561046a00442b586f500c504f603186091c0904a60088063113a1bbc30482d080b30dec008c063113a05c40088023097e0164094845f079a40ac21d813d044a04f42a3854902ea4174231902b085617141878edf0572069468d413d9ff2008c2a385490c1604f469b8237170d04f67fc813d0c1618442a385491ab608dc3ec413d8c16151c2a482b901723062094c17100c6004402c80230252020c09e820b044b18c42d5420b827a04a4008808302e2018c02c832b027a04a40ad80110106008c18780630a9205c484b820b214a0894468824b0bc22c32125c21911310896465813d80c6182c094801102e201640418338825305c40088059004604a46bc8063002205c402c8129027a05d210cc39506964a447b28e66827b018c008830f02e201640948d270046151c44e8d691b0e04f45888823152a393c8528b7303ee08646d285bf20d23b7c0c8875d1b3908661c9841d1eaa3b246ce413d9b0e008c4118a9512b23dd4803842b214a3952071c7510ed61dca02cc4bf088e4a647399215048a038c466828101b60b0409e805900560fda094c0630c16212a045c24b0201004603192a90c1e022c031801125520bd40a4815b113a19440948d691af236746c98da5162211a4949408b80c64aa4307806300224aa417a8245242a39cc2a385491a4e1b045b982190116085c1c7408b844a1714186855903e6483427083f10c6a19ba03fc8bb06da3f6c03f90ae8023018c0b8808b002239cc90a82250c2e0fd40ad830b0b0635e2185c5c70c320c2c0068e651d4623040da82330e150fd630b80630c1e185c0088245242a39cc03185470a9205c431b800d0ffa0fd46938e610d822dca31bc617011635e230cc6371ae5185e04580630c2e1b0c30c85831be118660318617002239cc1229215011605c431e86190c2e151c2a48df11a8e39843608b8e8c7b018c30b808b115d18661fa800d1be1160e185869e825348242e38e6502510fd611281f3241a0c0486b81b48023022c031810d0216160c1858ea30dea0bd42a385490c2e182c11b80bd0c8a00446664109915a185c3058e068117018c084815b0c8239cc0f783f50116232c6c38d27046b364c6d28d9d07260d2c18a408b87ea19040848e7303de09140ad80630a8e152430b86ef1c0a1bcc360810503ea185c2a385491c42387c5c78393069639dc1e2808b156608d424643f58c82042473981ef0652018c44e81290d86183a084c0630cbe2274061863d0eca4aa43208619241239cc0e88d691b0e3674588834b0a920e5477e8e6708b61d3c20f81090f26364400d83f483b3076458547658c7a018c95487651a4e361c6c98d9d16220d2c1ca83148ecb4aa446546f38c2e351a377c89d1ba118f644e80630652190431e86ef0c1f183c6d646ef913a0ca4320863d00c61b0e30886170de5190603182f51156018a31ec2450dde04a2242c8570c82358a0d2c1a51a45018e3ea806307ff0f344a483cd12ad0ae68d0905d08c6134c2e292850c7a0c1c15c90ef090a0a1476d83c507fe0cdc36185e88203) (ReplayFast.packedGroup 6 0xe14017810500a2008c44e8225148e2d9c5b48f9f0c9e20fc2a590950ea22b14635908d16e205245b5422582e200443ea8385005e04140288023113a0e3c13484b7045a08946af8a891ade35ac6b08d650792181c22a422582e200443ea8385005e041401182250b5e1c5c3988369083a0e4c1d18d7e844b22743ea81050046429411286c51af109a61c7817100221f541c2802f020a008c44e82691abe35bc6b58d6119460f243038f0684d304141c280110faa01440b8802f11160a648e18023113a0eec13483eb214a361c34d87ac8777008c21f83bd06b616bc39883690d6e0e4c10690a5141a02dc72a861b18590d6e1a08877194a35fc8d98d768683152c3a8834107922a346c28c6b16110d0611287ad0d763d04294429fa14a1c1c112cd611ae21aec5464105844a0e14082889d169d08b62e1822c844b00441c2838f020a2274112846d1b95089644e87d50046089414f429983ba00e44088065084e109427c919a844b1f540088171005e22740088ddd0faa1b1494e402f805e097a082c051044a01441c28105045741e418a4105870a05c43ea810504be01440118011096e08ac2d89095071e08b405e835b0532220a116d09503be3b2c820822d118108ae1c287d500460d040828171070a1f5412f802300220e3c1af878d0eae02f4536822a871f05c43ea8051071b008c443438582e21f54031805086ab17f4106840e820b0144082822583b22cda082c05100221f5408281ab044a1f54011801106aa20046ff43558faa008c008814922c60e12112c0110faa06ac2d89095044a0d5405e835b998a16e45394355802202f414cccc515d60f241aa42258faa008c92541ab8b62008c02183e30355041602880110faa08fc08283eb044a0764195422583b21e342a5876b0eae0044112829914e22ab441b8aba85330d3405e822b98de3312112c5c9008e130c7dd41d98faa008c1878224820b1f540288011047e008c2be891502e2018c1a0835f0fa21b14556406380460c3c0ec40518faa008c44e80510d9e0144008889d02e2018c68d8d6f16ce10d42dd8105078e35aa031c051002222743eb80510582227400887d500a2018c0b8825f071a34ba031c0510faa004444e817100c60a6416a85bb04560d6a1c6cddd1ca109361268a331e663afa14cc05105320b0644e86f08533227402880110faa08fc6ee8e5100c7014444e873280a31f540118299079e0a6402887d500460044160838d071e0a1c5458d7f16d235d40c985bb00c50e3e1c681710faa0b0412f829900220e3c5238b790c9e21121c7c1710faa097c00881f7046a201472842358e2e08d41cf438d8532349a160c299071a2dca017c4471ce648547738fe7119a3b1c160851721ee13e4851802f09bd0e3614c8011100a0e340fb8299002204143b88e50871b0a64028801114f620145ad87d500463474008838d088e39cc90a8ee7119a0eec76382c121ee347c01790a2871b1f540118d1d00221bb43e8429980a20a6419cc57b065702f442d87d4853301443ea8023002205c419c825f05320d7c195838d11350cae14c833900a2004419580110faa05c412f835f017a39443e88a4286731f5411f805100220a641af8338871b16ec1c2c0bd19850d7e05e85ae86730044344832b8b760d7a173c83f09850a66028847084db0c3c265415f80460c3c1fa409f8c16185470140598022042c2568e6f0b7a1f54008810b09aa12b40118e51027a1e5473581d103de1b1c1c2838d0371014602887d5061e3adc0b887d500460052028c1710faa0a6412f80ff00460044061822b013e016428a835100a2057c1ee420b9af6181c6bf415f82e21f5412f801102be193c5b787c71589057e0b887d504be00441e48e5105ce1ada02cc17100221f54115829901fe008c44e80c304da01642de815f0672193c5c08a4b0d162b1a0afc5bd00220ce432787950f1a152c36b87130f121d44526908d1592104c51a4059804601448f7815f0a3a082c1f288350a050146376802300a20cac02c426d8faa008c00880c31c3a0e3c1fb80b907fe057c28e85bb04da38421ffc587256a1f521fbcb01118a34ec36b875285331f54011830f02e20a641fac0151d6d0fc6008836911510f861f08d1f0dda34744328a451e7e2d821eecd7b1afe2da41e3c6071ca10e7e54b860715350d46008851506d221ea157c0230c51014651586ed16ba2bfc5148d3914fa0e5404a8e6d0f5a1e542a584af09620f1c37087511dea014484682af06a2049a1c7cd331bda0f745bf4355872a3c6a19cc2371ca101663768a4500b228ea195c34d0bbe152c1e48751211a2b0a14cc1710faa08ac0118299079e1f5401190a506710a663ea823f00460a6419543399a4e35e454a8b73162207dc264432b80221f5419c832a867b182c30a8abc8673008c19c8dff1a6a0f745c243398b320ce41a685df0792193c3368aca829b132c0a643399506293c55d81f7051208dc71f432b802234fc70c83dd17150a9612287e9119908ae011835480fb077401c90a70ec605040e582a500fa08aa18ecd6f0b66359a18cc3c91b7d0786817802703c107f62a78165047a07f2115c03903ba4034507857f045613bc0b5854f0395087e0eb816b043e071a06fc0df24590c5611e843902d902860ee812b0142470c83c914c84d72a2c6ba8d771afe))) (q (ReplayFast.packedGroup 6 0x5401a802f007e00443b8830f000e06642a581051b4a361c79f8a94820b17241739087212a2a5c54d8a9303a220f451e4041913a00bc6b481710faa00d4011802f0022227402085670ac204146bd8a8b1afe30846bb90710c0e2d5c05b8d71226a3292082c77101171f443c6854b15221d5c17540418faa008c0178d7902e21f5401a802f00221dc40b887d5006a00bc008808b0212408434a804103de152c3a88a95069a20fc8f3831680831f540458109008205c401a802f00221e3c3c98105152e2a6c5498a8d096a0e4c0e88185027a29a2045c02f008204140458a8c820b1f443ea404182e21f5401a802f002a00440828109021e03bc020854b05ce2a52087c4d5021504163ea8171006a00bc008877100221f540178171006a005402081050b820942082c54b0f1e1e4c1738a7b152e2a6c54984871479022e54a854b0ea20d348468b10805f0054008802f011600fc0cc80e9817202860a18c70813f1f8416a8d2c813331042dd8c0a809702e43e991db00fe012a045c02f00c70044028c0b909e5012e8e78c0e805f05c43ea803506f600ba01ac23f04bd00be3ea8011113a012c017808b1bb900be44e80b918761e5438980b9009600bc8e18015007e00440b880351ffa41e48dd9095014206440da855302ee087c1408c7a806b152c3a880b9009600bc00a803f03321f54011803510ea311c52d85f915b500d63ea80b90a961d4401f8199006a08f418a816d04fe036c215847506363f94570858680970044280889d017230ec0178015009602844ac404b817200bc44581b12386005401f81990faa008c008803510d631346248adb073638f40e8914d116100d605c854b0ea200fc0cc8035009621cc1a6831715c21d52025c5c9098621ca01ac0b923861f54119883f14c500be1bd889d254205c43ea802f04be00540088051009600d404587950f1a152c05c81050dae1c4c3c487510656018c05e80e917d2295426184131989018e0b887d5005e097c008808b020a0cac05c854b002a014401a809914ae018c261408b8046182c30a808b013d04163ea801102e200bc02881410216135404c804b00461e543c6854b01721b5c38987890ea204146218c470826296a082c7d50fa214ca04cc7d5002a01440258171005e097c033802300221bb427687950f1a152c05c86d70f121d446098c0d14ae194c1a981931f220262028c1710faa00bc12f801100a20cac1af87d5004602f453692b480a31f54017801500462ea40b887d504be0044028860b0c2a022e20b8e2f01162af2028c7d50a9602e402887d5007a0b9c531402f805e02e444e8c3a805f1f54187823f002200bc195810f04da05343e88104821f0cac008835f01d31f5405c883f10e5018e3ea80110dda02e441f8a5680af39cc77388cd054a07b487b402f80221f54187823f002a00bc084810b099a06c40958e9300ae053413680670046041405c87d110d6313c074850880af04ac24c803d0aa60b1c21d83070146283c0308161080610142d4402f8faa0c3c00a8499047e06c40118011005e09b40a6878d01721d5c02b810500c6303443580e9189d041605c801114ce295c53280e985120932031c89d00221f5405c87950d8e152c3a880630f1a1d5c1a686bb1f7e3f9418b83c508c610ac1c884230bca08a42ee85ed03a242f40a2808d03ea05e444b839515a9018e0318317069a28dc5308a6710da295a031cae107de303c62d886d18a901462a5876b0ea21f440284057804613540ae83c5063e10ec2118463066e312a017c7d5002a126411f8011113a00bc28087d50046152c05c87510ed6014441f8525181a1dcc56d405194ba28dc3b98a56805f00f40d880230b82135428f92850852109c237831f060e0e2420284030fe606b41b7824101aa0a9c0a2811a802b1f54011802f0ac200542ba857b11250056017856b0faa004444e817100a2015c00a81d880af159c011822b0e510056028810506020bf43ea8023113a00bc2b083710ace15ac2a7830f002205c402b807d044a018c15180151da60ef41ad85af0e2e1cc435b836903e23ea4733810f13ed015e028802f0ac215ac3ea80230022227402b80e8820b00bc2b3856b0faa004444e8171020a014411681d902e2227400887d5005e153c2b585670ac20414028822d061e01f40118129044908b6011822b910e0c2a112d183151235bc6b58d67230e07c40c9809524a64662094c12900a205c4008802f0a9e15843ea830f020a01f42b3856b004622741128d751af62a2c6bf8d77160e466436a864c844b0c3c03e8023071a0d6c38b8731083a0da2094c05102e20044017854f0ac21f54187810500fa159c2b5889d00860a4489a822f061607d409481d9844a2d9a094cd690616008c14f81d90e2e1adc1b48a8b032604a2082c02f0ac2159c2b587d50046004444e80510e5203a4112805780ae041468e8d75050e2d0c5454105820a1e543e886c714f629a40dd8a9a844b008c5238b690c9e1f42074cd6f1ad6181c2494057805e1f5489a80110ace1ca42b0856b004622740b880570282042c25683e103ee07646ba8a8b1aee03a46b841d9846a1b143e88a8c80af1ca401180570682041637681f7046901461bd802f8faa00bc2bd881f00a200bc0ec8338805f01441c2822b020a0044017838f10a500be0b880110faa) (q (ReplayFast.packedGroup 6 0xbc0088059061601d42a586c50ea22c246c2875b1b05016600a87d5003a00d42b3856b0a9e00bc0088171008e44d4015808b03ae058c0b280f30285007601a85610ace15ac01780150faa0c3c00887290f2a1b1c02c8e4f003a01d436280691a3e36340dd8cc480eb2dac5b8862b16dd01a63628d1f1b063ce44198252803b0c3c72787290f1e1f243ca86c70a9e44d40488069169a2d6c5bc8a2314422dc45b78b3b051a1dfc7a182530cca119400e406980761e343ab87950d8e1c4c011889d1a4e3ce40e88069055201d40dd8db51e9630c203ac5f3196501a601d83a122a1016601a802f0022159c394878f0f261e542b080150faa234c0348a3100b101a658481011a3d016636385670ad61f5400891350122144c0898b15158a06ec5734035805e00543ea8023061e004444e80351c9e0414072810901d20164327836904161bb40fb83c900d201d42d74069821612b4040806901261c1202cc02f002222743ea8015006a03940748515061e393c01180f5005e004444e87d5002a00d407280e90a2a0c3c727878d0eae016483481b310f62dcc84791fd18dd01660178011113a1f5400a803501ca03a428a854b0ed60164082830f1c9e0fc40558e51169a2de48d98b7080b31f5401a8015061e3adc02c906903de00a45074059805e004444e87d5002a00d407280e90a2a152c3b58109020a0c3c72783f100b202aa074c7d5005e00d400881050ee200bc008889d0faa005401a80e5004601fc394830f1c9e2dcc7288d26812305d46944035802a00bc3ea8023061e004444e80351c9a470c02080911afe2c1c6bd8607027a329409981490b923b4c0948d76812300bc01a80110faa01040bb80ef02ee00bc0a680e9012105de00887d5006a01048e18015061e3934017889d0ee204f2074c0110fe2143a048c011005e22743ea8015006a0c3c72691c3008204f40a680e90a961dac0488b15158a2c2441b8ae68123152c3a880110faa010400a9237005e142c0bb809103be170c3f182d102dd05de3ad839b1c7a07443f18898829b1f5400a889d002200bc2ca8035061e39348e18041027a022c91b81490b92011c769908705ea05840a1c7eb0a96050c01787d5203e0d141a5889904da16b20a1cf611ec6419a09ec02302a61ffc1de843f214a1c1c1068d89161213d46c2839b141904ce1d58d70806b00d44ac41138a16121c04841018a961dac3a887730f0d03a66d98d8916260eac65840358faa015c01a802f00221dc201ac02f002200d428a80150faa401c01180e901eb2da47288d1c81d300543ea9007006a00bc02b8351002214542a587510ed603a45ad8773158903a62a5876b211e2bf47cc40358faa211c00887d5002a401c01a82ff05f622740f9816f008a1354011851f084e03544314035808a135425d8526805f00543ea830f002222740b8802f1c9a00d40ee80390ec603942a7809b03c2073204dc0390256026a015c54f061e393489a802b039903960ee81af061e1d8c0f188bf23863ff48dd908900520bcc7419015026603541dc913b084d00d6417837b006900ae76980470482076c0b392810056209201ac0150faa00bc00880410a0200443ea830f1c9a00d40d580e50172004405e8bf30b723312072c011029203a2045c0f501f500d600887d5006a01068e19209087e022a01ac035246e1f541878e4d002201040ef81990b86054c02490410fc60ae2020c78f0f26152c3b58751017200d445f87d5061e3934008804103a205ac3f181910e1e07d402580bd17d62b4c3ad8be88097010c8d7404180822b847cc8ac116922d2c9348b4480832b7462a84dd237900d63ea91c31da60c3c72687ff0b92421c0e88011029210fc04580b90f1e1e4c0a48011060a02f45f58ad322362fba017c37b005e1f540118011009600443ea802f020a00541878e4f01ca00d40178109002a1f541878e4f01ca010405c86891ca201645a0402f81ca0104008802f0b7616f43f2402f8faa004402b85010faa00540728041005e401c3ea80bd0a9602e466280e315a500be01780e481f714f443040e581f60dec07280410faa004408285990201041608482451dce022c04790a28203004437680150faa0c3c0728e4f008202e427686c51671039607280fb855e1f52072c37b008200543ea801101ca401c3f780110faa015c37680410a9613b405c876b183a2b542718bde81cb00443ea805700821fbc0724057861e111c12292151dce233410b805701b603ec08940e580820044376854b09da02e43b58b390b362b52020c37b002a1f54518802300220104084807f021e10fc045806310a21404344408b888e0914316406380221f54084810f08e100d62a480348083022c020402f80c600ba045c7d50b8201f6250895680830054518853500221f5415286bd005e00d611b864e805f02e47288b46802b00542bd87d5004635e400a802587ae1f5200ac015002200bc0128035007e06643f54035804a00bc0088804804b00bc44e8d6902e21f541878015008200d4017803f0332008c00881050a9e15840fe807d04d6022c1cf87310e2e1adc1a681010ea6064c94986d7004a0394615410582e21f541878015008200d4017803f0332008c0038011020a35ec6bf8d7723321d443b581290b923df46b84129a10e42540e8883d160d041602081710faa) (ReplayFast.packedGroup 6 0x1ae0398067041a1be4008808b214200fc09d8033002e16c444f814b1d4217f40d581a506e215340ad8203014e0ef404a888510fe21f42e7806a835700fc09d8083198a15b434741a582761fdc060837b241e052a0bbc0730df204ec019834d08f615b490788a0817f331405e87f680e7008c450403f8b6a05dc85081a50002426c01f803900861f6c0398023017e052a039c0330b6a2cac04a8e2b0bfa151437c834f035601cc33e85851db906ae019834f002e151403383c9012a19f410680a7111a21fc0c8858d06e2223c854827d2125069609d85b503561eec0d241ab82ee16d401985b103ba2cac0d58e47213e073c3ed81f5012a36940d786f900e638ac05c80b303622eba0d7c0230c9501ce019854507920d3c03986e518dd06ae09d85b5053a0696440822282ef004404540519642008c59340338c7205dc019805112a202e423a92aa82ef00cc0288caf185602ec23a8d9280a301444298051103504060808cd080a31a0c02840f788be058a028c03300a2144407b40f5826e427a028c5b1006603d40288177033a3b2c3a04177806616c407a8051214204dc0bb910f0e8105de01990a103fe0a9c81d8740826f0a4c6294051a14204dc002803900860f047fd80510a9a3f640ff81bf038a0a9c79782bf04823f4c3394051826e00e41e0819f1d96002c8508ff520e606fc0e082a7030e0b9427b921500a104de110826102b60f0207ac0330b6200fc09b90a120aa0804723815b0396077c07a874120be0fcc83e4137806600fc07bc01100660664045409f81823402045c7031a2100ce008803280eb0c3c76f403382ee00cc03a830d0116002c003916b008a213a045ca830b6e2ae2019c17700ea00cc0d58567152a030455991a1094a0692019c07f0ace002c0cf90ad20e63fd40b6803306ce0e941918137064e432c3129112806700cc0cf92151e52159c7fa807f001628c4028c0f72196027c7754033a15a067c2b3816d030a161483981ad00fe014404586b1006606bc05c80bb1b2506be02e8c6918760fb4630408b835a0f34269808b09f9014602888048117002c045837f22261094898842683572134541407582ee06ac03a85bd0e12477203ac777035e06d40d481ad001616f42b38185033e41cc2ca8585242a061c03a8d351aae47746a58d55040a2d8c1e4824f23bd06d62de8a8283670fec85e8f1e835f1ddc2de8a83035a09242de85b10ace06140cf90ad02da05ac2c292151a9608e40f385991a6a355c6aa83f31f0a477c33b846b1e5a1ee478841ad80461f520d5c6210d3a133a0c9d0491a6506162b390aa82f30f344148cf682ef33843d285bd1a0e16ec68b83cd11a905d64598d0082c7143405e87f882bb111c2ae85a301f905568c691711a0505369358d0a8293151480286e302b9050e071854a827b0f6c2194133807604ac26a833a82532c4c58583b11479045e13283de814701ec0518fed0235044e40680bb0e91043e8b682df21d504162d98bda820316cc66b40f987921d7c3b685f70f3d03d60ed87fa802b172484a856103ba400c07a830122ae005207ac5c906da429c0ee9157056e059c0148e8281e712842d740e99f6600a43c240e58b7e439a061c397105901fe0aa807e81571a94832409f8a8203e203fc07f215e41a47ed8e6123c9026e2b683a5026e0c9c16180d881270c348484087828a021a03ac56700e9024612592848103181c33c85b30f0501d615390bd246901a619a83370a620d2c79a8a4906322a72031c4bd008a135443784e724620fa408f401180c6004438a4063817202cc0088bb080b319d408b811c80af17041d28faa80830bdc27d4035902e1354058402585ce152a00ec74b18d5005618182b522f50046008857b0faa008c6bc8025002300443ea802b113a00740178014805715ac015402f9bba35bc3038d6a805704140208056802b00743ea8023113a00546af889d0faa008c3974015803a00543ea830f002222740158567005e0c7401a8e4f00b100d644e802b003a00bc0088567063a15846b780150faa0c3c01a8e4d00b32d9c60f86c51ac244d41704035960a461468d83d9255e401c241402f86f600ae44e801d1ad2007400a802b006a227400887d501ca0c3c72780b9005e2cf201ac02b0212227400887d5002a03941878e4f003a018c08787d70d1100ae00a801d005600d402c80110faa0c3c726889d035632e202cc7d5061e393444e854b01721dac59e8011113a30d456c8c410f6a20dc61c815317c500d644e801d005600543ea80b9005e0b048038518805f2274008809f1ca2302a015c015003a1f5444e8a3100561ffc65c402b803a00ac44e80110fad00ae00a8a31003a227405c802b1ca22cf2015c01d113a302a00ec011005e00d42b58771006a15842b3854f005e00543ea8023061e00440b8801d1afe35dc6ba85b32032390c02c8e4f16d201a40ee80390056026c6b891b3194901a60118d7f0b6634740fb8723050e44d42288d7080b300d4008802f0faa008c00e8d7f0ace35dc2d987910f2e15ac6bd85611aea40643e4879323321d4433c8a2f145a030c58385d907360c5c2158e3d0ba2109c0ea858b0b1e12b430e8665046228ca00ec0350a9e00543ea830f002205c400e8e4d00b207743b190a7204e026c0f082a280b300543ea830f003a393401a85610ace)))) (q (q (ReplayFast.packedGroup 6 0x3a5c779403d807a0814043407b8aca0c2493085bf0b3e3cec75e856f00f60a6c050810d0b423d3c040808585221ac2040c829003d01ee03980b480df17b42f3840520ad018684c85a680bf42dc1f54029835e3c32013c7d5025600dc7d98027079a135409987b70236401c16e82b3010a1d1a013cfb3004604ac01b802708561114220843b088e00a4007805f0f0a01840e8839100f6051403787b7050a020400890bb1a2606c40aa8cfd0636087c3a7860b1c8606dc66d408182563ecc0138441087600a402f81dd0f0901be01b812b1f66009c220843b0052017c030807b028a0e443c2800f200e111c25684d70842050c0088d07217606c411e904300de258c2a6864307d6039c101407b806e04ac7d98027088210ec014805f00c21e1480383731e62046c092808d037a0b6c159405f806e028a014c07b004e11040958029201a042c0748e9c8053017c0088d07006e01ec37380270876110409581dd005212b42668307014a042203dc15f00bf0c3c01b8f0d00be01cc0f782ff0afd017e18780371e1a1b9c013844708761104222842b004604ac29b869117660c1c256810b03ba07940f5807b00be0bf48c785fd1d26197411c8161044e06242b7858507d602040898141041604645548de322ca371a0a0c0230a62046404c8281063204145bd40998046026418c8a488133008c1c98099154904660118dcb05020264550411383261d440f08769041a04640898a0d1416075450484c5135102060f087690722020408cc1d7155902060c9875103c21da404081138a6241ec0eb8dca8103075418d8dc91b9e02046e6410b941e101c806405fa0d63a840ee85ca804f009c3cc812b03ba3a0c739824103c6403408992a322a5009e3cc8f2504f63ecc0958037004e283c806805f080e046c1cc8424804f009c09582c6804f3dd43cc82bb021612b47928fb3025600dc91d80270022341c084cce106b21644677407b8542046202fc12b006e283c02f807b00ca3a3c17f9188805300dc084810b0ac200a40a0405f806e283c013814e805304c418082fb217609040b3805f00522bea0a1c12b006e463c12d827504e2410a00bc01702850a6600b8864803b005c00e4025802e0092149c0170bbd0a4600b87bc851b005c1c54289802e3c0a143c0170d890a0600b8b6484a7005c129427f802e4ad213ec017083109ae00b8e668423005c1084269802e0ea2133c0170bb1099600b850684bf005c3014251802e123a127c0171f31093600b83b68497005c1e540cf802e033a121c017243908fe00b901a846f005c3e24235802e2e7a119c0170e1908c600b8ebe845b005c931422b802e4652114c0171cb5089600b91788447005c7e6421f802e3c22105c0171cd5080e00b8e6c8403005c3d641fd802e174a0fbc0170f2907ce00b878a83c3005c3c741d9802e17520ebc0170701075600b837c8383005c1c141bb802e17420dcc0170bad06de00b81b8836b005c0db41b3802e1f4204bc01703a6465418d874f0db6390c0298ef5036e45f404b90c705961f720a7c1af000d046608f814f023106be18787d48357150432c904a834b005c2b9885c8327005c2a541778ace077c2e191c8822b06742df856707f642f419240738ace3a5c85e807302d5044617d8111022a0bb20adc0171d71052e00b878c829347dc335413fa1ca111424c92a48253005c758411d8342077c0b5406389aa011489e92b121e60e9c03141098212042a089c56d20f246ec3748246820b2df45278f3f172904062b98099802e0d7201fc19f02d9005e00b8099017200fc8ee4099802e477c01fc01706ee00fc8e680b9013100fe01f81df0f762562070d0a1026e056a04cd1e9002f005c0118af9067e005a045c56702da05bc0f683fa802f005c4ac403382522c1200bc0e101320d0c04c801f007e005c04c810101c200cc18786b51f6a3dd48dc8e0b08c6064c3a1808b08560d3c76040178132040401f8033002e16c41848565020a044c35a8fb524c2135c7ba85631ed64a7c24b823b08fe1a3429d852301da04fc1ba811d223e178c1f4411381c21662082c09915ca1a8c04cc03f0b6202641d290050fa9026607080991ea2044c6b983cd0209044e05c86eb079a47b204cc0330b62151408980b9018202640a4876f182216ec632409981320f3461b4113808a0c3408980bb0296346c6b180070b760e1c6b7414b806616c42a281490ede210a089c0330a8a307c3b7877a820303840a580110202008c3d24101802214840088113020205dc5fa80110b761de20bbc01104ce004401f80330a8a20a41e6876f1e7904060088101017e3212089c0110ef903860708113029700442824113807e077c2b380e10296010c83f8cc50226056e850910f20760b3a089d0a101c204dc089414b833200fa070c047061a038401f413ba142040c09b81ff221d044e05e8852820b349c2dd8d7e8203336c2dd8cf2817f0f343ea40a186c20ebc224408b901e355a039c567036501be13d827f02d900fe01f868301160044037803f0b9a04043f5837b01662eb4039408b816e0282039c10517b101be037803f1c62044c1e6847680df1af4037803f079a18bc403403f807e1dda035c56b1e52090c463403f807e004409d808b00d645541008fe3017d01ae03986f90022022c01f803300d60d3c0bb85811c15) (q (ReplayFast.packedGroup 6 0xb3202ece91093a3ffa02cc161031a060c0c54041a142171c07a403783b6081a00fd1f922b500660b081c6802715bc2ac40098ada00640238009044215ac2b0801308be007c01b837b10162a4438b81b2806f172402080f3017a03ba00fc013004632fc1bd86308027004c2b088130ac2098a009c0470ad61724009809d025100561bd8d728027004c1bd8d788027011c8a180098022005402c817500ba016400f8037002215ac68985670ae60d2c0c98751201e10b40a6801300121d6c57b405d80b200442b087af1a110166008856106ae005400f803700223414020c5730696064c129871f065e403a01bc0110ad6344c30380a108be345a00fc0110ad6344c2b6801f0c0e028422f8cfe803f15842b68015002233d467c856719f6321c2b58d13008e172406787cb003e117c67f8ce3051602cc3328bbd095a002488890ed1ee60f0a00fc56d00223cf200ac0110046058a009c01101ed002602385c9002a07740e640038026030400185bf1d420022009d1fb0022000c2ad807b0b7e004c00f8363079a09b403a86b5006e15bc2828cf11a26338c66d8af10c0a005a00fc0130022007c6744013803e004a01ed06d0215007e0a480028027004407283cd089d00260088cee80070024011832900060044073926c8013000c03d8009079a004400980e519c610546754009800600240088013813e3392004c011000633bc0608003002203948b9839121f20f140bc8fd71a11000e05f856700f6023c001856301d201040f380810011000e0d68003011e05c403d85bf014a01bc0f68073002600fc855800b033e43fc86581190472091c068856f22b60164256801f01ce35cc0468d7b085a357a00fc10d0532007a009c00300de04340398069002607b408a82a7007a003c02e403d815a017431f8401007902b608a808f015a00f402ec0030972017438f819280e704540394119a15643fc1e040a58232045403780a48233023c03d856301d101be001811500dd029600980739de601a674b80b480bb000c25c8171011e01cc03d806908c63ed408681f31ca600ce08692a900660172039c07b01ce044a037c0731f69004e001808f0b7e01bc95480030b7e023c037810d002636aa037c0a502dd004e0018013098207cc729807b1fea023c019c03300de13040f98e5302961d5c08c8d6504fa360a08cc32903e23c642338d6c80df358c6c08d8f072a0892009cff50006023c0b8807b0b7e039c03785e90026044e6ba8d7b160e35f46af8d7103e218142b8812480df05c4073807b072206b46ba8d7b1afa357c0f886050ae2056a001c115011e01ec2df926100060c340f6868d052a01ba039c5bf08fa135c0898f751d2e01cc21d8ef308fe1a9c33a411583ce04260cd816a814b3dd426b8132811f159c01381ef20d2023c052906b20fe066c084824705f640e408a4109a0d2066c0f7906b0211039607280270a5d03967b881191a0e030403d84ff072a34347ba80e5253210ac2b78d130c16087a08ccd0701ce01ec32f80ff15e6030457b8fb501ca118c2b780b3159e182c14481b316b2401c51c407580f616fc30f807507a9039e0d6809f01ce0462087c17311c2169a073c02701ce16fc2b3807305f60bfc14d8009021e05bc8358003025604bc7ba8133857a0162097c0730536002483585671d2e0bfc17d80030cae05bc11c807b1fea0dc40978045076a047c0a3847d01a203542558320825f36dc6f48de31bd615dc6f0864704c9043e03980e7021e04ae26b812a821f0a6c2df810f0ce504ae26c926e821f178c8b98de68013159c74b80730b7e00243428245089a3a8408740e78b7e0ddc073837b025600243428ea1008201cc74b8245089a0a6c087cecf0cde1a9432d40418b7e3a8434280090ac6079c0f7807b00821bdc79490bd1de6043c33784c70d4a22d42a084588257039c0f381ed1062000c08c8073053616fc9548f7509ae3ed421d92230ce904961ca815a8217003c0b6820905fa091a055c1a124a2083c0b64003a372161479b8003031a067405583fa81cf159c08c8e73023201cc74b906b01560b5c085837701ce0e54835816b03223fd409285550ade16840c9820122b61b54298836b154d049607286ea8157161412c80aa8233159c089873e80df01bc339411380f60c3c93083d4821701ec0608db900f6158c6e086b51b763dd4215830f0ace46e46e1816f0472097a074c0091d4e39cc02040e780f6039c58b802705a5039e074839101ce0304085906b004e01ec2b380371fea2f546f988b908ba37bc5518371086208b441592611be9042e2b187d4821340e41e940e7904e158c073860b163d03a675380a5163e182c41380e787ce0c3c7ba86b524c210ac58d84b91fea0a0451f40a5804e3a9c2df8567011e17b483f868d048d027e04f807b19ea0f3404184d71f6a03946838cdd0ade00dc57a80e7014a344a073c60b002d00de7ba8fb5092e135c2b3807b004e00dc0f7808f01ce41fc7a68461025e091a073c5bf10b202968758f8722d901ee052807b1eea10dc7da84d7006244f401181530aca0c242df92610d6a1abc076823b0d1a3bec02c83e90536079c2f1808b054e0fec104911f04e20f040c38375000214ec5d940a580f6028e01880111ee10286304917480f7004403d87a4811b35ec6be825f1ae9021e26082908103) (ReplayFast.packedGroup 6 0x8c03b40218d66008202fc0130f7e0034914800900020164019802902b2076c35981670322153c0218039000a331400c90a1031e07242a180d701d6008202cc0430032003401480de8067010c00c800d005200ca002c0050ad639cc0e185588073010c014800d00321534019d1c301bd00862bc81930daa02f45848b6b00422a3200cc7bf005200340ac8261007e1534052400d80261efc8508009047a091412082a702b200e402c801904c200340d180430aee15e46628193017a1c7c6118d8b1ae242947894019847a1efc8508241054e00e402c82450066161400c40598f7e160402c906a8067004c3df815900724284120823d054e017c020803280bf091400987bf02b2012401c90a1048208f4153800100ea00ca024c199206e0122019c0090f7e07fc02f816115a200cc84f804300963312019c7bf00120a5c019405f8f7e07fc0048073039200ce0198cc480b31efc0ff816100b2062400082d9213d00e63df90a1048208f415381ff02b2091400980090aa6171c2e18fd900be006401c81c32286212401b40398012004c3df90a1048208f415380730d323312019d14b009500a600987bf2142002401c802903ba009c8df914320d633140ac8065026200cc11e8041039a154c00c804b817a00de6b890a51b1a2a346c182351b15004e3df90a10012004c01c802903ba009c8df914320d605640328131006608f406a8041039a154c00c848b0d0d00ce0ee87bf2376059c2a7902707f5004e3df81590f7e012c9148013001201a40218153228600cc2b58e731e524854081804103fe0a5c04e85530aae446410b80070cb605fc05440338f7e428403480430052029c8a181530096004c0048083006e3d3c91484b9021a02140194089877e112c3e14033897208340868032806f004c025806901061efc021914302a600a4914915b0ada04343df90a1014e002401b820d0067064c3a88089006602b2044d2a92149020e044856d010502263df85850086450c0a990a10012470c0818f3703fe0a5c04480a881071efc2c28043228648a4850854f0106076c79b91370431020e3df8167033a07ea034c0130d0d016e07886ad1c6d012e3df815901060914009823d0f7e010417790a104820a9c0ff914300b6002495490a500d2082c14b804b013a12b40b08553024206240a38ef68107004c021868680d3429410584b300d101d63df81ff214204dc7d681c905ca05840c3406985e232d202dc23d0482091400987bf21420a9c0ff805b00ea017e835925104b2027a02dc56f003200de1e880bb0fe900663df90a1054e07fc034825920ca00040c482df0031004e3df90a1002622dc06087bf0026040c2a6856d0ad6002c0418561206e0c3c37e90a1001200dc0118371016a014425c40378f7e030400580130206020c2b0856d0a9e153481b8001061e1bf401190a10012017c01b80410602067406e81e9245a059c21d8275031206f405a805a806f1efc060800b0026040c04185610ad615b481b830f0dfa42840048036810711047b984f9058d017e3df8013020615842b5856d018240dc005830f0dfa42840048083093200de01183710a9a02d4045805106f6044a009c0c100021efc18786fd2142002c81b802300120bec17e81ff008200ac0618013245205b40b780df1d2606040e8813f0932048c1b880b500a212e4045803680a30244183843b094611bc79084aa806f008c01b887500460e4c1d686e100aa2c7201bcb171b7a37149348dc08027030400087bf05fa010401581ff206e002c18786fd004642840048013006e04fc14b8161220e09241718259231e048404f84b907d60af4256808b03261094105820302261d442318531013202e41348f910421004e06080010f7e002c17d82fd03fe030c020802b206e0c3c37e80230026072c835816b038e154c41d817f05be41940284013818200043df82fd008200ac0ff903700160c3c37e802302c2004c2a9883b0312096404f805189720fac0284013818200043df800b05f60bf40ff80c3008200ac81b830f0dfa073c02f82d90312004c2c2803100a3028402840c38a9e02740e5816501bd03061878511000d02fe2f781c8814b1efc85083c1033e3f640ff81bf054e09040b3408b8142193c01780a50115028614381048093010c3df8f93214200240ef856724120124050907f01c20ae205ac3bd014e0dc41aa4051804600ac1f5805110d20c6458e8cbf075637fa056c3bd163a2a9c0618095111101460f087690046104410080c315d23c1402840a18f7e077c2b3920902ee41fc050409f80c215840d0858106f245140d58fa6811f150432c40618ac2018484c9145209501ce0ff804a806f00dc02582a6808f093c0838480803b2bc46768ce5003a29da004cf5d00121efa00ac53d084e10a421d91588013002402380150b92023c7e240478b92019c0478958801300244ac8bad0169005618686fc8013011c8a185c900e615ac00480ff013e44d402382210ada158400a91771ba204a41468ab080c306742c08060814b0f241494013861e004a031d13500c502862b3813a813f03cc177409d806e08ba047c0232271017602e8e8e811b377c368408b867a0e7a044c2fb117902062af8088806f010c01b407b8b8a3a8203ac567023901ce35f800880df09dc32a401f803e022a034d0a10b0a))) (q (q (ReplayFast.packedGroup 6 0x3f43338ee0802f109c002801680730d2c00d801f000a00e43d087930ed6010c21384ad048600848f88017802e114c0f040438f421dac020c01f000a32742138005095a13541218d40802f001400b8c9f198a18342698ca0802f00147ba84d5002d00e600d80051aaa0d2c0028d4b084e0d1421285170736008c2ae8237093500de00284d7008500860028d3b09aa325a00dc39b0822074c010801b08b601541a68349068e0d2c36c86dd0db61b7c73a87210f421e6c8be819703b207f415682cb09d208542fa87a70f621ecc3d487ab0bd61c9439686cd0e321f3c36484330cfe21b4330823f0022078432481f9065a033405780c7032a095413782f902a2055c038401b80420e6c00f84110036065c3d087a30ea21b1c18b917d06920aac01c401b806e032c00d40378562074c1cd804b00a600dc020825080970ac41cd86db0e9e012a01bc2b1073600dc025c31700830d2401cc0cb09d604f201bc2b109d60e6c3a78e4322fa198411290c70f621c0406581268043074c1cd801f063608ac3a6874f0ea2394c3ab86db1c861e4c029804f00aa1e6c8be819704360fe415884f10596008401b886d0cc2004411290c7012e3a1c3d387b10f661eac72e872d0e021c64364806d024e02bc06480c504aa065439a86490912124419840378562434c3e680298e6e00241474021856208fc126873d21a5007e0048fc0802f35143068d42800f00143654003804617ec004801119de000c003877100561c52003c00703de41ac405830f0066456c0f7906b00fe007c00580170041001e005801f002e001c0018023152a2c441a681b30ade205440580930342361c08b80e304d61c84256803f007210a200bc567000606140cf8ff50ade41a40e881f71b5e2c443638ed9002e32bc2528d86803f001c6b4400b800a349a003c565227a000c051800b000e16142b48a25012210dc21e8307075e03640f381ed1e6e00a4033800f23ea433c00f40298146184c2b2800b000e289421e8437227a16142b48091060e0ebc88f83450dd20024405800301b207b40f38f370082118c19a87591c860c3c2ac85db03a20ff420580ed006e0014011915b214a202431386cb0d421ae40db80950452198c448400b8016028a003c009000644f41f580a30c261594014809b000e012c007808722b5012e00180a30c26002489e83eb0052130404d800700961594043915b1f6202c2025c0ed0aca11141d98e9704961f04748804d22b500a602580a301da159489e80051f2606842c0906b24a200040b681e7007a015c11e80290929012e05180ed0aca44f400290c91f92012c0d0858120d602ac1bc884111861252025c009000644f41f580a30c2603b42b2802301361304003804b088a12541d9824b0f820ebc8ad84a7009b003c7d88138809744f400180a30c26026c003800907d60c3c05884c10aca1684148915a801703b400540078046002400340498022011e0048cee808b00246b4400380062562021c4d51a8901060378642807f494483581f503a206d201cc63b0885002e2b6913d061e389c2c2803100162892016d13d0ad2027c835400b833e002c786803f1e9a083c0699181005a1f9a01bc585012500ce0078e4a801302e40118009189500a64618378801302e40198c57006e255c05c830f009a009c01c85a10062456c004860b082e30f40018ae1008d002601b8957061e16848ad800912ae02e401b804d061e16848ad8c690062009c1e490ad14c62b8c0148c3a80734a64015403780223ef2019c04d12ae0f34002806309aa01141bd8023061e009c03e85c10a3e109c91587ed023e2ecc08d90fd028a0aca014c34d04650086143858704fd00660d0856b00f203f424f8696802b0a0c07e400580220012009d04b228a169a006d28508e614b2004c573050d001600480b9016600145d840098e2a00163df800d000a067474b81670a9a002400081bf04e500263df80051d2e00340ce90a9005205640249229002600248a1837b161236146c18d71214a21546b0400798462a346c18d8b1b1206946b840058f7e008408181ff001a05bc0b691c3000a01048a18019005205640249229002642840048e9301be0a5c04e812d0aae001c0bf8033007200dc02185410a721aac0448111002a4aa2021d2a9006202d418384cd028e048201cc2170cb64462019c7bf001a00840b68005020607fc8e180290032037c04e8557000e05fc2a982970082450c0ac8009006600ac0544033800a1efc010810303fe470c0148019001a037c04e8557000e154c749812d2286056402492292142002404180310d2602d40284021800a006400680290f7e42842a7909f1d260adc15381ff0185001600c87bf001a000401c8005006615b402c802100be010c02e8064808700340ed81670f7e05ec17d856d0a9e00a40028159009248a4850800906e2010c816804b016a016c25f805080bf01640ed80330a9e00e40008019001a1efc85080bf031d012e00680050f7e48a42a7856d0086076c0b3817b226d010e3df800d24520dc40ed81670052056402490a10012035c06d82b7026a07240bd80b519b201448224021801a01640ed8167032200cc2b6854f00121efc01481590092004c91480430072001466280010032428402f81c5004203ac06b82c5026a019405a868701f60c1c164804a80cb) (ReplayFast.packedGroup 5 0x23200ac613002e00240118311069a205c00a81a10ee2045c8ce40158022005c0018d170b26181c689855d02ba0052009c011008e005c0018013003e15a412b81a10ac2096446380068027005c001881d002601e418980188027005c009906b002e06842b08003000a018412e816d05fe1392009d13d002e06842b085810006008c03582ff20d605b400980210bfe00a2003c6130012000c6d28d69000e2c42015d13d0c26002438e86c70eae03e41998d61069a2a32014c1a1215a15842c0810e8043008c3118894803f06842b08581013e04240b4827106f2007c04785fe803f10241bc40178c26005c00dc045001230ac0188766802f002400b801b184e02bc5e4802710f1005e00d80171651006e00d801700122c4200dc01b003e39141a5802b006a040200dc049061e00cc8ad834b0ae6006c80080091b0d007e00d801f069615cc010900122b500860048d871c8a1dc4080401f80220c3c01980468037000c0048da4802f002400380031b49001e0058007003e005c2b98021085e10c4014879b003645f2014c1d307361c8438d86df0f3a014c02a819703b2431c33d86fe8037005c2b9800b03a6001c1cd801f059600a436d86df0e9e1e8418b819703b20d1c33c867b042a006c2fa4029859607d40038017004210c4217857b0ade002c0e9839b003e014c02a82130556049c37d872503f23e2c0048a951fb233ba010c5730016074c003839b003e0c6c115874f0db6390c3c9805300aa1e6c8be8197218e0ac41658679003700a43d340178016074c003839b003e38f40248171002e182c00d831b04561d3c36d8e430f26014c02a879b22fa065c10982b105960a3c39c87270bd607e41fc806d1fae1caa00dc60b03a60e6c30d842f0862219c0cb87a10f461b7c363805522fa0aac165873b024d005e00581d30736001c71e801f0d0208c413382230dc21b1c21784310cf601543cd8127059600a437d400b8012002a003c0050036355400b801b088e001a00bc01b0736007c00b8427084a12b4231826b006e4a4401040378736005c18b801b0ea21d3c3b48041084e12b4135801f0b12001490980370012324201bc427000600147ba803709aa03f411f8d42802f006c1cd8005069a0d2c01c8677002e353454280431d9206e200bc0390cee0d2c1a6834500360e6c0028427002e06e40e8921300960ddc0268a8100223fd466f404d8006001402686670b950136002804c80970e6c33b8017037617c40dc81d1084a109c00f8005004208dc025804d903a00443f18a748097007c01085170046154c25485a4802f109c256801f00060c3c3d087930ed6090c010855d002e)) (q (ReplayFast.packedGroup 3 0x41ac01f817d034e08744cf803d0e42231c0b684bf04f21dac1748f830ce212b40e08d86800300440098017001200040d48cee800300440048003000a001c00085cb19de005c001881d20d609b404f40078022004c00b80090006001453b9251216241ac007899f14b202dc313802714d100060088013002e002400180050046000440a8cef005a30ac2b081a124a242c48358019000e087401e80b7004e32ba000c00d0022184c00480030046006c000801d00760092000c6130026005c85880010049003600980170006005400f802f07d612f42be800d01020e741838365223d007e00880170012000c89e8ce30032) (ReplayFast.packedGroup 2 0x3ea80010016004c00b80090006008c0028815000e456c02481a900f641ac01f90a50056027a003c0110026005c0048006800b005c008801300120014003ccef001e42c2002c017000a1584000830f1dbe15f48d0800b002600240018023214a01240d092512162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23169 : (runProg 6 (evenMask 217) (s23169,get4 s23169 0) p23169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h55 h66 h75 h82 h89 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s23169 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,Z5770,Z1186,Z1186⟩,⟨(R u112 Z2065 112),(R Z7326 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2891 u119 119),Z7794,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z336,Z4861,Z336,Z336⟩,⟨(R u96 Z1457 96),Z6823,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2241 u75 75),(R Z7396 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3182⟩,⟨⟨(R u9 Z619 9),Z5045,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1648 96),Z6974,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),Z7598,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3456⟩,⟨⟨Z972,Z5269,Z972,Z972⟩,⟨(R (R Z1896 u5 5) u33 33),Z7139,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2605 113),(R Z7705 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4516,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),(R Z6125 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,(R (R Z7344 u75 75) u89 89),Z2110,Z2110⟩,⟨(R Z2971 u50 50),(R (R Z7823 u55 55) u119 119),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z382,Z4907,Z382,Z382⟩,⟨(R Z1514 u89 89),Z6848,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2280 112),Z7433,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z670 u73 73),Z5081,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R Z1760 u66 66),Z7008,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2433 112),(R Z7636 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3524⟩,⟨⟨(R u82 Z1019 82),Z5374,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1954,(R Z7175 u75 75),Z1954,Z1954⟩,⟨Z2672,(R Z7721 u89 89),Z2672,Z2672⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1350 82),Z6726,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2169,(R Z7361 u75 75),Z2169,Z2169⟩,(R Z3047 u121 121)⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4936,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1559 96),(R Z6885 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2328,Z7458,Z2328,Z2328⟩,Z3320⟩,⟨⟨Z735,Z5151,Z735,Z735⟩,⟨Z1815,(R Z7060 u75 75),Z1815,Z1815⟩,⟨(R u112 Z2481 112),Z7664,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3614⟩,⟨⟨Z1076,Z5407,Z1076,Z1076⟩,⟨Z1975,(R Z7227 u89 89),Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z7738,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3860⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4766,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1411 u75 75),(R Z6774 u75 75),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2188,(R (R (R Z7379 u55 55) u75 75) u119 119),Z2188,Z2188⟩,Z3112⟩,⟨⟨Z518,Z5001,Z518,Z518⟩,⟨(R u96 Z1603 96),(R Z6927 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R (R Z7574 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3380⟩,⟨⟨(R u82 Z920 82),Z5192,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1852,Z7113,Z1852,Z1852⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z7689 u89 89),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3658⟩,⟨⟨Z1129,Z5582,Z1129,Z1129⟩,⟨(R Z2026 u119 119),(R (R Z7296 u75 75) u89 89),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2778,Z7769,Z2778,Z2778⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4184,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1198 u119 119),Z5792,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u112 Z2073 112),(R (R Z7332 u75 75) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u49 Z2901 49),Z7803,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z348,Z4868,Z348,Z348⟩,⟨Z1484,(R Z6829 u89 89),Z1484,Z1484⟩,⟨(R u48 Z2248 48),Z7414,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3191⟩,⟨⟨(R u9 Z625 9),Z5053,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6984 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),Z7612,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3465⟩,⟨⟨(R Z984 u81 81),Z5285,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1919,Z7144,Z1919,Z1919⟩,⟨Z2628,(R Z7709 u89 89),Z2628,Z2628⟩,Z3764⟩⟩,⟨⟨⟨Z173,Z4548,Z173,Z173⟩,⟨(R u96 Z1242 96),Z6459,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z7348 u75 75) u89 89),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2994 u121 121),Z7831,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z403,Z4915,Z403,Z403⟩,⟨(R u32 Z1520 32),Z6857,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R Z7437 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3256⟩,⟨⟨Z695,Z5107,Z695,Z695⟩,⟨Z1765,(R (R Z7023 u55 55) u119 119),Z1765,Z1765⟩,⟨(R u48 Z2456 48),(R Z7640 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3543⟩,⟨⟨Z1025,Z5382,Z1025,Z1025⟩,⟨Z1958,(R Z7179 u75 75),Z1958,Z1958⟩,⟨Z2677,(R Z7726 u89 89),Z2677,Z2677⟩,Z3827⟩⟩,⟨⟨⟨Z244,Z4743,Z244,Z244⟩,⟨Z1360,Z6738,Z1360,Z1360⟩,⟨Z2176,(R Z7365 u75 75),Z2176,Z2176⟩,Z3073⟩,⟨⟨(R u9 Z465 9),Z4951,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1573 32),Z6895,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2332,Z7469,Z2332,Z2332⟩,Z3333⟩,⟨⟨Z770,Z5163,Z770,Z770⟩,⟨Z1820,(R Z7065 u75 75),Z1820,Z1820⟩,⟨(R u49 Z2499 49),Z7670,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3620⟩,⟨⟨(R Z1090 u81 81),Z5543,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1990,(R Z7242 u89 89),Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z7743,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3869⟩⟩,⟨⟨⟨Z308,Z4789,Z308,Z308⟩,⟨(R u32 Z1419 32),(R Z6782 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2204,(R (R (R Z7384 u55 55) u75 75) u119 119),Z2204,Z2204⟩,Z3147⟩,⟨⟨Z531,Z5017,Z531,Z531⟩,⟨(R u96 Z1607 96),Z6937,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R Z7581 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3394⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5202,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1858,(R Z7119 u89 89),Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R (R (R Z7693 u55 55) u89 89) u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3665⟩,⟨⟨Z1137,Z5685,Z1137,Z1137⟩,⟨(R u48 Z2032 48),(R Z7301 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2783,Z7773,Z2783,Z2783⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4260,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1206 32),Z5817,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2083,(R Z7336 u75 75),Z2083,Z2083⟩,⟨(R u49 Z2908 49),Z7807,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z352,Z4881,Z352,Z352⟩,⟨Z1500,(R Z6833 u89 89),Z1500,Z1500⟩,⟨(R u48 Z2259 48),(R Z7423 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3205⟩,⟨⟨Z648,Z5065,Z648,Z648⟩,⟨Z1712,(R (R (R Z6988 u55 55) u89 89) u119 119),Z1712,Z1712⟩,⟨(R u48 Z2409 48),(R (R Z7623 u55 55) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3505⟩,⟨⟨Z989,Z5333,Z989,Z989⟩,⟨Z1924,Z7155,Z1924,Z1924⟩,⟨(R Z2651 u50 50),(R Z7713 u89 89),(R Z2651 u50 50),(R Z2651 u50 50)⟩,Z3771⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4600,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1255,(R (R (R Z6518 u55 55) u89 89) u119 119),Z1255,Z1255⟩,⟨Z2156,(R (R Z7352 u75 75) u89 89),Z2156,Z2156⟩,⟨Z3018,(R (R Z7845 u55 55) u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4921,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1535 32),Z6863,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2309,(R Z7441 u89 89),Z2309,Z2309⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z714,Z5114,Z714,Z714⟩,⟨(R (R Z1787 u3 3) u33 33),Z7043,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2468 48),Z7651,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3579⟩,⟨⟨(R u82 Z1030 82),Z5395,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1966,(R (R (R Z7184 u55 55) u75 75) u119 119),Z1966,Z1966⟩,⟨Z2681,(R Z7730 u89 89),Z2681,Z2681⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4749,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1380,(R Z6748 u75 75),Z1380,Z1380⟩,⟨Z2180,(R Z7369 u75 75),Z2180,Z2180⟩,Z3087⟩,⟨⟨Z497,Z4975,Z497,Z497⟩,⟨(R u32 Z1579 32),(R Z6906 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2337,(R (R Z7479 u55 55) u119 119),Z2337,Z2337⟩,Z3351⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5172,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1833,Z7073,Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R (R Z7678 u55 55) u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩,⟨⟨Z1095,Z5559,Z1095,Z1095⟩,⟨Z2007,(R Z7247 u89 89),Z2007,Z2007⟩,⟨(R Z2755 u50 50),(R (R Z7750 u55 55) u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4816,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),(R (R Z6789 u55 55) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,(R (R (R Z7388 u55 55) u75 75) u119 119),Z2226,Z2226⟩,(R Z3154 u121 121)⟩,⟨⟨Z591,Z5032,Z591,Z591⟩,⟨(R u32 Z1636 32),(R Z6960 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R Z7586 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3432⟩,⟨⟨Z936,Z5233,Z936,Z936⟩,⟨Z1867,(R Z7123 u89 89),Z1867,Z1867⟩,⟨(R u49 Z2577 49),(R Z7697 u89 89),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3684⟩,⟨⟨Z1141,Z5691,Z1141,Z1141⟩,⟨(R u48 Z2041 48),(R Z7305 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2840,(R (R Z7778 u55 55) u119 119),Z2840,Z2840⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨Z158,Z4416,Z158,Z158⟩,⟨(R u32 Z1219 32),Z5839,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u9 Z2090 9),(R Z7340 u75 75),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2946,(R (R Z7814 u55 55) u119 119),Z2946,Z2946⟩⟩,⟨⟨Z377,Z4888,Z377,Z377⟩,⟨Z1507,(R Z6837 u89 89),Z1507,Z1507⟩,⟨(R u112 Z2273 112),Z7429,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3210⟩,⟨⟨(R Z665 u73 73),Z5071,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7002,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z7632,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3515⟩,⟨⟨(R Z1015 u18 18),Z5356,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1941,(R (R Z7168 u55 55) u119 119),Z1941,Z1941⟩,⟨Z2662,(R Z7717 u89 89),Z2662,Z2662⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4668,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,Z6718,Z1307,Z1307⟩,⟨Z2165,(R Z7357 u75 75),Z2165,Z2165⟩,Z3033⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4930,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u96 Z1549 96),(R (R Z6874 u55 55) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,(R (R Z7449 u55 55) u119 119),Z2315,Z2315⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z719,Z5136,Z719,Z719⟩,⟨Z1796,(R Z7056 u75 75),Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z7659,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3594⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5401,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1971,Z7192,Z1971,Z1971⟩,⟨(R u49 Z2698 49),Z7734,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3850⟩⟩,⟨⟨⟨Z281,Z4758,Z281,Z281⟩,⟨Z1404,(R (R Z6768 u75 75) u89 89),Z1404,Z1404⟩,⟨Z2184,(R Z7374 u75 75),Z2184,Z2184⟩,Z3101⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4995,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1599 96),(R Z6922 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2341,Z7486,Z2341,Z2341⟩,Z3373⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5177,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1846,(R (R Z7103 u55 55) u119 119),Z1846,Z1846⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z7684 u55 55) u119 119),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3645⟩,⟨⟨Z1125,Z5568,Z1125,Z1125⟩,⟨Z2018,(R (R Z7283 u55 55) u119 119),Z2018,Z2018⟩,⟨Z2764,(R (R Z7763 u55 55) u119 119),Z2764,Z2764⟩,Z3879⟩⟩,⟨⟨⟨Z330,Z4842,Z330,Z330⟩,⟨(R u96 Z1450 96),(R (R Z6814 u55 55) u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,(R (R (R Z7392 u55 55) u75 75) u119 119),Z2236,Z2236⟩,Z3163⟩,⟨⟨(R Z614 u75 75),Z5038,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1642 32),Z6968,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),Z7591,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3439⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z5251,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1873,(R Z7127 u89 89),Z1873,Z1873⟩,⟨(R u49 Z2590 49),(R (R (R Z7701 u55 55) u89 89) u119 119),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3738⟩,⟨⟨(R Z1173 u55 55),Z5761,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2050 48),(R Z7322 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2878,(R (R Z7787 u55 55) u119 119),Z2878,Z2878⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1188,Z5772,Z1188,Z1188⟩,⟨(R u112 Z2067 112),(R Z7327 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2892,Z7795,Z2892,Z2892⟩⟩,⟨⟨Z343,Z4862,Z343,Z343⟩,⟨(R u96 Z1458 96),(R (R Z6825 u55 55) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,(R Z7397 u75 75),Z2242,Z2242⟩,Z3184⟩,⟨⟨Z621,Z5046,Z621,Z621⟩,⟨(R u96 Z1649 96),Z6981,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z7599,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3458⟩,⟨⟨Z979,Z5270,Z979,Z979⟩,⟨(R (R Z1897 u5 5) u33 33),Z7140,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2615 113),(R Z7706 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4520,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),(R Z6127 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2130 u121 121),(R (R Z7345 u75 75) u89 89),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2988,(R (R Z7827 u55 55) u119 119),Z2988,Z2988⟩⟩,⟨⟨Z383,Z4909,Z383,Z383⟩,⟨(R Z1515 u89 89),Z6849,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2281 112),(R Z7434 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3249⟩,⟨⟨Z671,Z5082,Z671,Z671⟩,⟨(R Z1761 u66 66),Z7011,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2434 112),(R Z7637 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3525⟩,⟨⟨Z1021,Z5376,Z1021,Z1021⟩,⟨Z1955,(R Z7176 u75 75),Z1955,Z1955⟩,⟨Z2673,(R Z7722 u89 89),Z2673,Z2673⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4734,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1351 82),Z6733,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2170,(R Z7362 u75 75),Z2170,Z2170⟩,(R Z3049 u121 121)⟩,⟨⟨Z459,Z4940,Z459,Z459⟩,⟨(R u96 Z1560 96),Z6889,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2329,Z7460,Z2329,Z2329⟩,Z3322⟩,⟨⟨Z749,Z5153,Z749,Z749⟩,⟨Z1817,(R Z7062 u75 75),Z1817,Z1817⟩,⟨(R u112 Z2487 112),Z7665,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3615⟩,⟨⟨Z1078,Z5413,Z1078,Z1078⟩,⟨Z1976,(R Z7238 u89 89),Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z7739,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4768,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1412 u75 75) u89 89),(R (R (R Z6775 u55 55) u75 75) u119 119),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2189,(R Z7381 u75 75),Z2189,Z2189⟩,Z3115⟩,⟨⟨Z519,Z5013,Z519,Z519⟩,⟨(R u96 Z1604 96),(R (R (R Z6928 u55 55) u75 75) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),(R Z7578 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3384⟩,⟨⟨(R u82 Z922 82),Z5196,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1854,(R (R Z7114 u55 55) u119 119),Z1854,Z1854⟩,⟨(R u113 Z2553 113),(R Z7690 u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3660⟩,⟨⟨Z1131,Z5583,Z1131,Z1131⟩,⟨(R Z2028 u119 119),(R Z7297 u75 75),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2780,Z7770,Z2780,Z2780⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4192,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u119 119),Z5793,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2074 112),(R Z7333 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u49 Z2902 49),(R (R Z7804 u55 55) u119 119),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z349,Z4876,Z349,Z349⟩,⟨Z1485,(R Z6830 u89 89),Z1485,Z1485⟩,⟨(R u48 Z2249 48),Z7416,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3192⟩,⟨⟨(R u9 Z630 9),Z5056,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6985 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2406 48),Z7613,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3467⟩,⟨⟨(R Z985 u81 81),Z5292,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1920,(R (R Z7148 u55 55) u119 119),Z1920,Z1920⟩,⟨Z2645,(R Z7710 u89 89),Z2645,Z2645⟩,Z3765⟩⟩,⟨⟨⟨Z175,Z4564,Z175,Z175⟩,⟨(R u96 Z1244 96),(R (R Z6477 u55 55) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),Z2136,Z2136⟩,⟨(R Z2996 u121 121),(R (R Z7833 u55 55) u119 119),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z404,Z4917,Z404,Z404⟩,⟨(R u32 Z1522 32),Z6858,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,(R Z7438 u89 89),Z2292,Z2292⟩,(R Z3258 u119 119)⟩,⟨⟨Z702,Z5108,Z702,Z702⟩,⟨Z1770,(R (R Z7027 u55 55) u119 119),Z1770,Z1770⟩,⟨(R u48 Z2460 48),(R Z7642 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3564⟩,⟨⟨(R u82 Z1027 82),Z5390,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1959,(R Z7180 u75 75),Z1959,Z1959⟩,⟨Z2678,(R (R (R Z7727 u55 55) u89 89) u119 119),Z2678,Z2678⟩,Z3828⟩⟩,⟨⟨⟨Z247,Z4744,Z247,Z247⟩,⟨Z1374,Z6739,Z1374,Z1374⟩,⟨Z2177,(R (R (R Z7366 u55 55) u75 75) u119 119),Z2177,Z2177⟩,Z3080⟩,⟨⟨(R u9 Z466 9),Z4971,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1574 32),(R (R Z6897 u55 55) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,(R (R Z7470 u55 55) u119 119),Z2333,Z2333⟩,Z3335⟩,⟨⟨(R Z773 u75 75),Z5165,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1821,(R Z7067 u75 75),Z1821,Z1821⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R Z7674 u55 55) u119 119),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,Z3632⟩,⟨⟨(R Z1091 u81 81),Z5544,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z2001 u55 55),(R (R (R Z7244 u55 55) u89 89) u119 119),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2731 u119 119),(R (R Z7744 u55 55) u119 119),(R Z2731 u119 119),(R Z2731 u119 119)⟩,Z3870⟩⟩,⟨⟨⟨Z309,Z4791,Z309,Z309⟩,⟨(R u32 Z1430 32),Z6783,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2209,(R Z7385 u75 75),Z2209,Z2209⟩,Z3151⟩,⟨⟨Z565,Z5019,Z565,Z565⟩,⟨(R u96 Z1608 96),Z6938,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),(R Z7582 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3395⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5206,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1860,(R Z7120 u89 89),Z1860,Z1860⟩,⟨(R u113 (R u82 Z2557 82) 113),(R Z7694 u89 89),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3668⟩,⟨⟨(R u82 Z1138 82),Z5686,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2035 48),(R Z7302 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2784,Z7774,Z2784,Z2784⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4276,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1209 32),Z5819,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,(R Z7337 u75 75),Z2084,Z2084⟩,⟨(R u49 Z2910 49),(R (R Z7808 u55 55) u119 119),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z353,Z4883,Z353,Z353⟩,⟨Z1501,(R Z6834 u89 89),Z1501,Z1501⟩,⟨(R u48 Z2260 48),Z7424,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3206⟩,⟨⟨Z653,Z5066,Z653,Z653⟩,⟨Z1723,(R Z6989 u89 89),Z1723,Z1723⟩,⟨(R u48 Z2410 48),(R (R Z7627 u55 55) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3506⟩,⟨⟨Z999,Z5338,Z999,Z999⟩,⟨Z1930,(R (R Z7159 u55 55) u119 119),Z1930,Z1930⟩,⟨(R Z2652 u50 50),(R (R (R Z7714 u55 55) u89 89) u119 119),(R Z2652 u50 50),(R Z2652 u50 50)⟩,Z3773⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4616,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u9 Z1266 9),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2159,(R Z7353 u75 75),Z2159,Z2159⟩,⟨Z3023,(R (R Z7851 u55 55) u119 119),Z3023,Z3023⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4923,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1546 96),(R (R Z6865 u55 55) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,(R Z7442 u89 89),Z2312,Z2312⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z715,Z5131,Z715,Z715⟩,⟨(R (R Z1788 u3 3) u33 33),Z7045,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u48 Z2469 48),Z7652,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3585⟩,⟨⟨(R u82 Z1031 82),Z5396,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1967,(R Z7185 u75 75),Z1967,Z1967⟩,⟨(R u49 Z2686 49),(R Z7731 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4751,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1385,(R Z6753 u89 89),Z1385,Z1385⟩,⟨Z2181,(R Z7370 u75 75),Z2181,Z2181⟩,Z3092⟩,⟨⟨Z501,Z4977,Z501,Z501⟩,⟨(R u32 Z1580 32),(R Z6917 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2338,Z7482,Z2338,Z2338⟩,Z3352⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5173,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,(R (R Z7078 u55 55) u119 119),Z1834,Z1834⟩,⟨(R u113 Z2511 113),Z7681,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3641⟩,⟨⟨Z1105,Z5564,Z1105,Z1105⟩,⟨Z2010,Z7248,Z2010,Z2010⟩,⟨(R Z2756 u50 50),Z7751,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4819,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),Z6792,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R Z7389 u75 75),Z2227,Z2227⟩,(R Z3156 u121 121)⟩,⟨⟨Z605,Z5034,Z605,Z605⟩,⟨(R u32 Z1638 32),Z6961,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),(R Z7587 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3433⟩,⟨⟨Z941,Z5234,Z941,Z941⟩,⟨Z1868,(R (R (R Z7124 u55 55) u89 89) u119 119),Z1868,Z1868⟩,⟨(R u49 Z2578 49),(R Z7698 u89 89),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3708⟩,⟨⟨Z1145,Z5703,Z1145,Z1145⟩,⟨(R u48 Z2045 48),(R Z7306 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2864 u55 55),Z7779,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨Z159,Z4476,Z159,Z159⟩,⟨(R u32 Z1221 32),Z5848,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u9 Z2093 9),(R Z7341 u75 75),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2952,Z7815,Z2952,Z2952⟩⟩,⟨⟨Z378,Z4892,Z378,Z378⟩,⟨Z1508,(R Z6838 u89 89),Z1508,Z1508⟩,⟨(R u112 Z2274 112),(R (R Z7430 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3233 u55 55)⟩,⟨⟨(R Z666 u73 73),Z5076,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7003,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R Z7633 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3517⟩,⟨⟨(R u82 Z1016 82),Z5357,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1943,Z7170,Z1943,Z1943⟩,⟨Z2663,(R Z7718 u89 89),Z2663,Z2663⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1328 u18 18),Z6719,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2166,(R (R (R Z7358 u55 55) u75 75) u119 119),Z2166,Z2166⟩,Z3035⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4931,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1556 96),(R (R Z6880 u55 55) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2318,Z7452,Z2318,Z2318⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z720,Z5140,Z720,Z720⟩,⟨Z1800,(R (R Z7057 u75 75) u89 89),Z1800,Z1800⟩,⟨(R u112 Z2474 112),Z7661,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3595⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5402,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1972,(R (R Z7198 u55 55) u119 119),Z1972,Z1972⟩,⟨(R u49 Z2699 49),Z7735,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3852⟩⟩,⟨⟨⟨Z289,Z4760,Z289,Z289⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z6770 u75 75),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2185,(R Z7376 u75 75),Z2185,Z2185⟩,Z3103⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4996,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1600 96),(R Z6923 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2342,(R Z7567 u89 89),Z2342,Z2342⟩,Z3375⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5179,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1847,(R Z7107 u89 89),Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z7685,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3647⟩,⟨⟨(R u82 Z1126 82),Z5570,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z2021,(R (R Z7289 u55 55) u119 119),Z2021,Z2021⟩,⟨Z2769,(R (R Z7765 u55 55) u119 119),Z2769,Z2769⟩,Z3880⟩⟩,⟨⟨⟨Z331,Z4847,Z331,Z331⟩,⟨(R u96 Z1451 96),(R Z6818 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2237 u75 75),(R (R (R Z7393 u55 55) u75 75) u119 119),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3176⟩,⟨⟨(R Z616 u75 75),Z5040,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1643 96),Z6970,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),Z7592,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3451⟩,⟨⟨Z967,Z5256,Z967,Z967⟩,⟨Z1874,Z7128,Z1874,Z1874⟩,⟨(R u49 Z2591 49),(R Z7702 u89 89),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3756⟩,⟨⟨Z1175,Z5764,Z1175,Z1175⟩,⟨(R u112 Z2058 112),(R Z7323 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2879,Z7790,Z2879,Z2879⟩,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4152,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1191,Z5775,Z1191,Z1191⟩,⟨(R u112 Z2070 112),(R (R (R Z7328 u55 55) u75 75) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u49 Z2895 49),(R (R Z7799 u55 55) u119 119),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z344,Z4864,Z344,Z344⟩,⟨Z1466,Z6826,Z1466,Z1466⟩,⟨(R u48 Z2243 48),(R Z7412 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3189⟩,⟨⟨Z622,Z5049,Z622,Z622⟩,⟨(R u96 Z1652 96),(R Z6982 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),(R (R Z7601 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3460⟩,⟨⟨Z980,Z5271,Z980,Z980⟩,⟨Z1899,(R (R Z7141 u55 55) u119 119),Z1899,Z1899⟩,⟨(R u113 Z2616 113),(R Z7707 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4524,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),(R (R (R Z6278 u55 55) u75 75) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z7346 u75 75) u89 89),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2991,(R (R Z7828 u55 55) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z392,Z4913,Z392,Z392⟩,⟨(R Z1517 u89 89),Z6851,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2285 112),(R Z7435 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3250⟩,⟨⟨Z676,Z5086,Z676,Z676⟩,⟨(R Z1762 u66 66),(R (R Z7012 u55 55) u119 119),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2435 112),(R Z7638 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3536⟩,⟨⟨Z1023,Z5378,Z1023,Z1023⟩,⟨Z1956,(R (R Z7177 u75 75) u89 89),Z1956,Z1956⟩,⟨Z2675,(R (R (R Z7723 u55 55) u89 89) u119 119),Z2675,Z2675⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4737,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1353 82),Z6736,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2171,(R Z7363 u75 75),Z2171,Z2171⟩,(R Z3051 u121 121)⟩,⟨⟨(R u9 Z460 9),Z4946,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1561 96),(R Z6890 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2330,(R (R Z7464 u55 55) u119 119),Z2330,Z2330⟩,Z3326⟩,⟨⟨Z764,Z5155,Z764,Z764⟩,⟨Z1818,(R Z7063 u75 75),Z1818,Z1818⟩,⟨(R u49 Z2495 49),Z7666,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3617⟩,⟨⟨Z1082,Z5414,Z1082,Z1082⟩,⟨Z1977,(R Z7239 u89 89),Z1977,Z1977⟩,⟨(R u113 Z2724 113),Z7740,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3866⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4774,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1414 32),(R Z6777 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2198,(R Z7382 u75 75),Z2198,Z2198⟩,Z3130⟩,⟨⟨Z522,Z5014,Z522,Z522⟩,⟨(R u96 Z1605 96),Z6933,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),(R Z7579 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3385⟩,⟨⟨(R u82 Z927 82),Z5200,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1856,Z7117,Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R Z7691 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3661⟩,⟨⟨(R u82 Z1133 82),Z5586,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z2029 u119 119),(R Z7298 u75 75),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2781,Z7771,Z2781,Z2781⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4224,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1200 u119 119),Z5794,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u112 Z2076 112),(R Z7334 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u49 Z2904 49),Z7805,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z350,Z4879,Z350,Z350⟩,⟨Z1486,(R Z6831 u89 89),Z1486,Z1486⟩,⟨(R u48 Z2253 48),Z7417,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3193⟩,⟨⟨(R u9 Z631 9),Z5059,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6986 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2407 48),(R (R Z7614 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3498⟩,⟨⟨(R Z986 u81 81),Z5308,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1922,Z7151,Z1922,Z1922⟩,⟨Z2646,(R Z7711 u89 89),Z2646,Z2646⟩,Z3767⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4568,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u96 Z1245 96),(R Z6497 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,(R (R Z7350 u75 75) u89 89),Z2144,Z2144⟩,⟨(R Z2997 u121 121),(R (R Z7838 u55 55) u119 119),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z405,Z4919,Z405,Z405⟩,⟨(R u32 Z1523 32),(R (R Z6859 u55 55) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z7439 u89 89),Z2295,Z2295⟩,(R Z3261 u119 119)⟩,⟨⟨Z704,Z5111,Z704,Z704⟩,⟨Z1771,(R Z7037 u75 75),Z1771,Z1771⟩,⟨(R u48 Z2465 48),Z7644,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3572⟩,⟨⟨(R u82 Z1028 82),Z5391,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1960,(R Z7182 u75 75),Z1960,Z1960⟩,⟨Z2679,(R (R (R Z7728 u55 55) u89 89) u119 119),Z2679,Z2679⟩,Z3829⟩⟩,⟨⟨⟨Z262,Z4745,Z262,Z262⟩,⟨Z1375,Z6742,Z1375,Z1375⟩,⟨Z2178,(R Z7367 u75 75),Z2178,Z2178⟩,Z3081⟩,⟨⟨(R u9 Z469 9),Z4972,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1577 32),(R Z6901 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2334,Z7471,Z2334,Z2334⟩,Z3337⟩,⟨⟨Z774,Z5168,Z774,Z774⟩,⟨Z1822,(R Z7071 u89 89),Z1822,Z1822⟩,⟨(R u113 Z2506 113),Z7675,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩,⟨⟨(R Z1093 u81 81),Z5547,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z2002 u55 55),(R Z7245 u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2734,Z7745,Z2734,Z2734⟩,Z3873⟩⟩,⟨⟨⟨Z310,Z4793,Z310,Z310⟩,⟨(R u32 Z1432 32),Z6784,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,(R Z7386 u75 75),Z2217,Z2217⟩,(R Z3152 u121 121)⟩,⟨⟨Z588,Z5029,Z588,Z588⟩,⟨Z1624,(R (R Z6942 u55 55) u119 119),Z1624,Z1624⟩,⟨(R u48 Z2362 48),(R Z7583 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3397⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5225,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1865,(R Z7121 u89 89),Z1865,Z1865⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z7695 u89 89),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3670⟩,⟨⟨(R u82 Z1139 82),Z5687,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u48 Z2038 48),(R (R (R Z7303 u55 55) u75 75) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2785,Z7775,Z2785,Z2785⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z4308,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u32 Z1210 32),Z5827,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2086,(R Z7338 u75 75),Z2086,Z2086⟩,⟨(R u49 Z2911 49),Z7811,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z354,Z4885,Z354,Z354⟩,⟨Z1502,(R (R (R Z6835 u55 55) u89 89) u119 119),Z1502,Z1502⟩,⟨(R u48 Z2261 48),Z7425,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3207⟩,⟨⟨Z654,Z5067,Z654,Z654⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6991 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R (R Z7628 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3510⟩,⟨⟨(R Z1012 u18 18),Z5339,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1931,(R (R Z7163 u55 55) u119 119),Z1931,Z1931⟩,⟨Z2659,(R Z7715 u89 89),Z2659,Z2659⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4628,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u9 Z1270 9),Z6713,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2162,(R Z7354 u75 75),Z2162,Z2162⟩,⟨Z3030,Z7852,Z3030,Z3030⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4927,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1547 96),(R (R Z6870 u55 55) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,(R Z7443 u89 89),Z2313,Z2313⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z716,Z5132,Z716,Z716⟩,⟨(R (R Z1789 u3 3) u33 33),(R (R Z7049 u55 55) u119 119),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u48 Z2471 48),(R (R Z7656 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3586⟩,⟨⟨Z1040,Z5397,Z1040,Z1040⟩,⟨Z1969,(R Z7186 u75 75),Z1969,Z1969⟩,⟨(R u49 Z2687 49),(R Z7732 u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4752,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1386,(R Z6764 u75 75),Z1386,Z1386⟩,⟨Z2182,(R Z7372 u75 75),Z2182,Z2182⟩,Z3099⟩,⟨⟨Z504,Z4992,Z504,Z504⟩,⟨(R u32 Z1581 32),(R Z6920 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2339,(R (R Z7483 u55 55) u119 119),Z2339,Z2339⟩,Z3357⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5174,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1843,(R Z7096 u89 89),Z1843,Z1843⟩,⟨(R u113 Z2513 113),(R (R Z7682 u55 55) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩,⟨⟨Z1111,Z5565,Z1111,Z1111⟩,⟨Z2014,Z7258,Z2014,Z2014⟩,⟨(R Z2757 u50 50),Z7758,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4822,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),Z6806,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,(R Z7390 u75 75),Z2229,Z2229⟩,(R Z3157 u121 121)⟩,⟨⟨Z606,Z5035,Z606,Z606⟩,⟨(R u32 Z1639 32),Z6962,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2376 112),Z7588,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3434⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z5248,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1869,(R Z7125 u89 89),Z1869,Z1869⟩,⟨(R u49 Z2579 49),(R Z7699 u89 89),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3713⟩,⟨⟨Z1148,Z5705,Z1148,Z1148⟩,⟨(R u48 Z2047 48),(R Z7320 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2865 u55 55),Z7780,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨Z160,Z4492,Z160,Z160⟩,⟨(R u96 Z1229 96),Z5858,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2095,(R Z7342 u75 75),Z2095,Z2095⟩,⟨(R Z2968 u50 50),Z7816,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z379,Z4899,Z379,Z379⟩,⟨Z1512,Z6840,Z1512,Z1512⟩,⟨(R u112 Z2275 112),Z7431,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3234⟩,⟨⟨(R Z667 u73 73),Z5078,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1749,(R (R Z7005 u55 55) u119 119),Z1749,Z1749⟩,⟨(R u112 Z2431 112),(R Z7634 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3519⟩,⟨⟨(R u82 Z1017 82),Z5361,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1951,Z7171,Z1951,Z1951⟩,⟨Z2666,(R (R (R Z7719 u55 55) u89 89) u119 119),Z2666,Z2666⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4692,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u82 Z1347 82),(R Z6720 u89 89),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2167,(R Z7359 u75 75),Z2167,Z2167⟩,Z3042⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4933,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1557 96),Z6882,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,Z7455,Z2326,Z2326⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z721,Z5149,Z721,Z721⟩,⟨Z1812,(R Z7058 u75 75),Z1812,Z1812⟩,⟨(R u112 Z2477 112),Z7662,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3596⟩,⟨⟨Z1070,Z5404,Z1070,Z1070⟩,⟨Z1973,Z7217,Z1973,Z1973⟩,⟨(R u49 Z2700 49),Z7736,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3854⟩⟩,⟨⟨⟨Z293,Z4761,Z293,Z293⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6771 u75 75),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2186,(R Z7377 u75 75),Z2186,Z2186⟩,Z3104⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4998,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1601 96),(R Z6924 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2343,Z7569,Z2343,Z2343⟩,Z3376⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5188,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1848,Z7109,Z1848,Z1848⟩,⟨(R u113 Z2550 113),Z7686,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3649⟩,⟨⟨(R u82 Z1127 82),Z5571,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R Z2024 u119 119),(R Z7294 u75 75),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2773,Z7767,Z2773,Z2773⟩,Z3881⟩⟩,⟨⟨⟨Z332,Z4859,Z332,Z332⟩,⟨(R u96 Z1452 96),Z6820,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2239 u75 75),(R (R (R Z7394 u55 55) u75 75) u119 119),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3179⟩,⟨⟨Z617,Z5041,Z617,Z617⟩,⟨(R u96 Z1644 96),(R Z6971 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),(R (R Z7593 u55 55) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3452⟩,⟨⟨Z968,Z5257,Z968,Z968⟩,⟨(R Z1892 u33 33),(R (R Z7133 u55 55) u119 119),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2603 113),(R Z7703 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3758⟩,⟨⟨Z1177,Z5766,Z1177,Z1177⟩,⟨(R u112 Z2061 112),(R Z7324 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2888 u119 119),(R (R Z7792 u55 55) u119 119),(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z4168,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R Z1197 u119 119),Z5784,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u112 Z2071 112),(R Z7331 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u49 Z2898 49),Z7800,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z347,Z4866,Z347,Z347⟩,⟨Z1483,Z6828,Z1483,Z1483⟩,⟨(R u48 Z2247 48),Z7413,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3190⟩,⟨⟨(R u9 Z624 9),Z5052,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1658 96),(R Z6983 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,(R (R Z7608 u55 55) u119 119),Z2401,Z2401⟩,Z3463⟩,⟨⟨(R Z983 u81 81),Z5273,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1918,Z7142,Z1918,Z1918⟩,⟨(R u113 Z2617 113),(R (R (R Z7708 u55 55) u89 89) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩⟩,⟨⟨⟨Z172,Z4532,Z172,Z172⟩,⟨(R u96 Z1241 96),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z7347 u75 75) u89 89),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2993 u121 121),Z7830,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z400,Z4914,Z400,Z400⟩,⟨(R Z1518 u89 89),(R (R Z6852 u55 55) u119 119),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2286 112),(R Z7436 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3253⟩,⟨⟨Z694,Z5087,Z694,Z694⟩,⟨(R Z1763 u66 66),Z7021,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2437 112),(R (R (R Z7639 u55 55) u89 89) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3540⟩,⟨⟨Z1024,Z5380,Z1024,Z1024⟩,⟨Z1957,(R Z7178 u75 75),Z1957,Z1957⟩,⟨Z2676,(R Z7724 u89 89),Z2676,Z2676⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1356 u89 89),(R Z6737 u89 89),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2172,(R Z7364 u75 75),Z2172,Z2172⟩,Z3054⟩,⟨⟨(R u9 Z463 9),Z4950,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1572,Z6892,Z1572,Z1572⟩,⟨Z2331,Z7468,Z2331,Z2331⟩,Z3328⟩,⟨⟨Z766,Z5158,Z766,Z766⟩,⟨Z1819,(R (R (R Z7064 u55 55) u75 75) u119 119),Z1819,Z1819⟩,⟨(R u49 Z2496 49),(R (R Z7669 u55 55) u119 119),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3619⟩,⟨⟨(R Z1089 u81 81),Z5417,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1981,(R Z7240 u89 89),Z1981,Z1981⟩,⟨(R u113 Z2725 113),Z7742,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3868⟩⟩,⟨⟨⟨Z300,Z4777,Z300,Z300⟩,⟨(R u32 Z1418 32),(R Z6778 u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2203,(R Z7383 u75 75),Z2203,Z2203⟩,Z3139⟩,⟨⟨(R u9 Z524 9),Z5015,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1606 96),(R Z6935 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R Z7580 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3390⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5201,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1857,(R Z7118 u89 89),Z1857,Z1857⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z7692 u89 89),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3663⟩,⟨⟨(R u82 Z1134 82),Z5666,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2030,(R Z7300 u75 75),Z2030,Z2030⟩,⟨Z2782,(R (R Z7772 u55 55) u119 119),Z2782,Z2782⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4232,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z5800,Z1201,Z1201⟩,⟨Z2079,(R Z7335 u75 75),Z2079,Z2079⟩,⟨(R u49 Z2907 49),Z7806,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z351,Z4880,Z351,Z351⟩,⟨Z1489,(R Z6832 u89 89),Z1489,Z1489⟩,⟨(R u48 Z2255 48),(R (R Z7419 u55 55) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3202⟩,⟨⟨(R u9 Z637 9),Z5061,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6987 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2408 48),(R (R Z7619 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3500⟩,⟨⟨(R Z988 u81 81),Z5328,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1923,(R (R Z7154 u55 55) u119 119),Z1923,Z1923⟩,⟨Z2647,(R Z7712 u89 89),Z2647,Z2647⟩,Z3769⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4584,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u96 Z1247 96),(R Z6499 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2153,(R (R Z7351 u75 75) u89 89),Z2153,Z2153⟩,⟨Z2999,Z7841,Z2999,Z2999⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4920,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1533 32),Z6862,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2303,(R (R (R Z7440 u55 55) u89 89) u119 119),Z2303,Z2303⟩,(R Z3262 u119 119)⟩,⟨⟨Z707,Z5113,Z707,Z707⟩,⟨(R Z1786 u33 33),Z7041,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u48 Z2466 48),(R (R Z7648 u55 55) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3575⟩,⟨⟨(R u82 Z1029 82),Z5393,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1962,(R Z7183 u75 75),Z1962,Z1962⟩,⟨Z2680,(R (R (R Z7729 u55 55) u89 89) u119 119),Z2680,Z2680⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4747,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1376,(R (R Z6744 u55 55) u119 119),Z1376,Z1376⟩,⟨Z2179,(R Z7368 u75 75),Z2179,Z2179⟩,Z3086⟩,⟨⟨Z472,Z4973,Z472,Z472⟩,⟨(R u32 Z1578 32),Z6904,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2335,(R (R Z7475 u55 55) u119 119),Z2335,Z2335⟩,Z3339⟩,⟨⟨(R Z775 u75 75),Z5170,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1828,Z7072,Z1828,Z1828⟩,⟨(R u113 Z2507 113),Z7677,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635⟩,⟨⟨(R Z1094 u81 81),Z5549,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2004,(R Z7246 u89 89),Z2004,Z2004⟩,⟨Z2737,Z7747,Z2737,Z2737⟩,Z3874⟩⟩,⟨⟨⟨Z320,Z4797,Z320,Z320⟩,⟨Z1437,Z6787,Z1437,Z1437⟩,⟨Z2218,(R Z7387 u75 75),Z2218,Z2218⟩,(R Z3153 u121 121)⟩,⟨⟨Z590,Z5030,Z590,Z590⟩,⟨(R u32 Z1630 32),Z6945,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z7584 u55 55) u89 89) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3399⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5228,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1866,(R Z7122 u89 89),Z1866,Z1866⟩,⟨Z2575,(R Z7696 u89 89),Z2575,Z2575⟩,Z3680⟩,⟨⟨(R u82 Z1140 82),Z5689,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u48 Z2039 48),(R Z7304 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2786,Z7776,Z2786,Z2786⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨Z141,Z4400,Z141,Z141⟩,⟨(R u32 Z1218 32),Z5833,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2089,(R (R (R Z7339 u55 55) u75 75) u119 119),Z2089,Z2089⟩,⟨(R u49 Z2913 49),(R (R Z7813 u55 55) u119 119),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z365,Z4887,Z365,Z365⟩,⟨Z1506,(R Z6836 u89 89),Z1506,Z1506⟩,⟨(R u112 Z2269 112),Z7428,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3208⟩,⟨⟨Z660,Z5069,Z660,Z660⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6992,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R (R Z7629 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3512⟩,⟨⟨Z1014,Z5353,Z1014,Z1014⟩,⟨Z1934,Z7166,Z1934,Z1934⟩,⟨Z2660,(R Z7716 u89 89),Z2660,Z2660⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4652,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u9 Z1273 9),(R Z6715 u75 75),(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2164,(R Z7355 u75 75),Z2164,Z2164⟩,Z3031⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4929,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1548 96),Z6873,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,Z7444,Z2314,Z2314⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z718,Z5134,Z718,Z718⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z7053 u75 75),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2472 112),Z7657,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3589⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5399,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1970,(R Z7191 u89 89),Z1970,Z1970⟩,⟨(R u49 Z2688 49),Z7733,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3847⟩⟩,⟨⟨⟨Z276,Z4754,Z276,Z276⟩,⟨Z1395,(R Z6767 u75 75),Z1395,Z1395⟩,⟨Z2183,(R (R (R Z7373 u55 55) u75 75) u119 119),Z2183,Z2183⟩,Z3100⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4994,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1582 32),(R (R Z6921 u75 75) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2340,(R (R Z7485 u55 55) u119 119),Z2340,Z2340⟩,Z3359⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5176,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1845,Z7100,Z1845,Z1845⟩,⟨(R u113 Z2516 113),(R (R Z7683 u55 55) u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3644⟩,⟨⟨(R u82 Z1122 82),Z5566,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z2016,(R (R Z7274 u55 55) u119 119),Z2016,Z2016⟩,⟨(R Z2759 u50 50),(R (R Z7759 u55 55) u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3878⟩⟩,⟨⟨⟨Z329,Z4824,Z329,Z329⟩,⟨(R u96 Z1446 96),(R Z6807 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,(R Z7391 u75 75),Z2232,Z2232⟩,Z3158⟩,⟨⟨(R Z612 u75 75),Z5036,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1640 32),Z6964,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2377 112),Z7590,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3436⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z5250,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1871,(R Z7126 u89 89),Z1871,Z1871⟩,⟨(R u49 Z2589 49),(R Z7700 u89 89),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3715⟩,⟨⟨Z1160,Z5708,Z1160,Z1160⟩,⟨(R u48 Z2048 48),(R (R Z7321 u75 75) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2866,(R (R Z7783 u55 55) u119 119),Z2866,Z2866⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨Z161,Z4508,Z161,Z161⟩,⟨(R u96 Z1232 96),Z5871,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u9 Z2102 9),(R (R Z7343 u75 75) u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z2970 u50 50),(R (R Z7819 u55 55) u119 119),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z380,Z4904,Z380,Z380⟩,⟨(R Z1513 u89 89),Z6843,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2279 112),Z7432,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z669 u73 73),Z5080,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1759,Z7006,Z1759,Z1759⟩,⟨(R u112 Z2432 112),(R Z7635 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3521⟩,⟨⟨(R u82 Z1018 82),Z5362,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1953,(R Z7173 u75 75),Z1953,Z1953⟩,⟨Z2671,(R Z7720 u89 89),Z2671,Z2671⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4732,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1348 82),Z6722,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2168,(R Z7360 u75 75),Z2168,Z2168⟩,(R Z3046 u121 121)⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4935,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1558 96),Z6884,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2327,(R (R Z7457 u55 55) u119 119),Z2327,Z2327⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z723,Z5150,Z723,Z723⟩,⟨Z1814,(R Z7059 u75 75),Z1814,Z1814⟩,⟨(R u112 Z2478 112),(R (R Z7663 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3613⟩,⟨⟨Z1071,Z5406,Z1071,Z1071⟩,⟨Z1974,(R (R Z7223 u55 55) u119 119),Z1974,Z1974⟩,⟨(R u113 Z2712 113),(R (R Z7737 u55 55) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3855⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4764,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1410 u75 75) u89 89),(R Z6773 u75 75),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2187,(R Z7378 u75 75),Z2187,Z2187⟩,Z3105⟩,⟨⟨(R u9 Z515 9),Z5000,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1602 96),(R Z6926 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2345,Z7572,Z2345,Z2345⟩,Z3378⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5189,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1850,Z7110,Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R Z7688 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3651⟩,⟨⟨(R u82 Z1128 82),Z5575,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2025,(R Z7295 u75 75),Z2025,Z2025⟩,⟨Z2776,Z7768,Z2776,Z2776⟩,Z3882⟩⟩,⟨⟨⟨Z333,Z4860,Z333,Z333⟩,⟨(R u96 Z1456 96),Z6821,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2240 u75 75),(R Z7395 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3181⟩,⟨⟨Z618,Z5043,Z618,Z618⟩,⟨(R u96 Z1645 96),Z6973,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),Z7596,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3455⟩,⟨⟨Z970,Z5260,Z970,Z970⟩,⟨(R (R Z1894 u5 5) u33 33),Z7137,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2604 113),(R Z7704 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3759⟩,⟨⟨Z1185,Z5768,Z1185,Z1185⟩,⟨(R u112 Z2064 112),(R Z7325 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2890 u119 119),(R (R Z7793 u55 55) u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z4100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23169 ok23169)
