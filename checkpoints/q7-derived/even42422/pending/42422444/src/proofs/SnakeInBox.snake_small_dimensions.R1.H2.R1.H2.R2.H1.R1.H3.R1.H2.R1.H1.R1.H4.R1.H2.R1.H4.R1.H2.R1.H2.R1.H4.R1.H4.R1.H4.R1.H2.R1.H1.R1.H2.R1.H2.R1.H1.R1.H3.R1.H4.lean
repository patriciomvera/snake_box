import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457325) (lf 90119) (lf 90119)) (node (lf 86441664369572614550798350) (lf 8043564129339985739806) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499769) (lf 945853789087875122) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 909835986312708116) (lf 6376087583) (lf 6376087583))) (node (node (lf 24740957921293) (lf 3539297) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 9371864819434403758126) (lf 26941055082509) (lf 26941055082509)) (node (lf 1486237360290627659) (lf 882796795557085192) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1639371844329504812) (lf 801730896981164058) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 79724190736521) (lf 7600761199080276983824) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602945179827) (lf 801729253485199368) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448521) (lf 135251071434764) (lf 14027448521) (lf 14027448521)) (node (lf 140204310192311) (lf 9224317882944665042980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782210711) (lf 6420178592157042720796) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639513) (lf 1125988427461771284) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 7453286324582622838798) (lf 8120901719) (lf 8120901719)) (node (lf 3260675) (lf 135254024699986) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 11074183301) (lf 11074183301)) (node (lf 1319057) (lf 7896044219945569435678) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 16510402721) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 909809593067192342) (lf 778333) (lf 778333))) (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218125) (lf 9150566947541339553850) (lf 15906218125) (lf 15906218125)) (node (lf 42336231399437) (lf 1107993269600026632) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114734799) (lf 909824986230177818) (lf 17114734799) (lf 17114734799))) (node (node (lf 46731190542357) (lf 7379535378184181071888) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363464596172608782372) (lf 1157515273583230988) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 118211795902611) (lf 8707773006888699510796) (lf 118211795902611) (lf 118211795902611)) (node (lf 1702429936633724986) (lf 115462009831506) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 101715094446217) (lf 6862963500321660567580) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 90170758299674) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564270233) (lf 8707773007988211138574) (lf 14564270233) (lf 14564270233)) (lf 3178765))) (node (node (node (lf 40134926016521) (lf 3342661) (lf 40134926016521) (lf 40134926016521)) (node (lf 100067236446375) (lf 9298113863140357341214) (lf 100067236446375) (lf 100067236446375)) (node (lf 125907840344261) (lf 6051162634893771505672) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810593) (lf 909818394260881430) (lf 1810593) (lf 1810593))) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745419407) (lf 9298140910026889052236) (lf 11745419407) (lf 11745419407)) (node (lf 130306960629901) (lf 747678911399362572) (lf 130306960629901) (lf 130306960629901)) (node (lf 1990835) (lf 1062960569982205978) (lf 1990835) (lf 1990835))) (node (node (lf 117110136348821) (lf 7895909108658213191704) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148056213) (lf 725162012908371982) (lf 12148056213) (lf 12148056213)) (node (lf 14832804051) (lf 6567716508253387145230) (lf 14832804051) (lf 14832804051)) (node (lf 14020102025499227553852) (lf 7748515314347014651954) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 50031738740763) (lf 7600896313666168111132) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107765) (lf 141304022384666) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066955) (lf 1107967981637517332) (lf 122610245066955) (lf 122610245066955)) (lf 3211543))) (node (node (node (lf 900812294652502148) (lf 3342675) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 101716168319113) (lf 9371783751342576058408) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899512329) (lf 8707529810309797806088) (lf 4899512329) (lf 4899512329)) (node (lf 15369543845) (lf 909835986446925846) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837190414786698) (lf 981891933633462330) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11879702673) (lf 9372081032898448162936) (lf 11879702673) (lf 11879702673)) (node (lf 13893198023) (lf 882782497342177292) (lf 13893198023) (lf 13893198023)) (node (lf 16980418773) (lf 9224173767756588924964) (lf 16980418773) (lf 16980418773))) (node (node (lf 47830836371463) (lf 7379508360984463310872) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968418983) (lf 1125988427059118094) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 7231862345302922264590) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114816735) (lf 945864786552963140) (lf 17114816735) (lf 17114816735))) (node (node (lf 121506572181645) (lf 8855419025868775440412) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341879) (lf 13288915073) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1107975678219026452) (lf 8389369933) (lf 8389369933)) (lf 3440925)))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1597573) (lf 1597573)) (node (lf 999887088878010510) (lf 7527082316872943042590) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1056817) (lf 141300533329988) (lf 1056817) (lf 1056817)) (node (lf 6375989279) (lf 1126008768426885140) (lf 6375989279) (lf 6375989279))) (node (node (lf 9887652997286160605194) (lf 3342701) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 8043618184630142189620) (lf 59927477723149) (lf 59927477723149)) (node (lf 1486237360290619402) (lf 1062940780652232712) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 132507057823917) (lf 1062939679260966938) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7674638256168252850316) (lf 6862900443329807499280) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 133602945163411) (lf 909815644542287880) (lf 133602945163411) (lf 133602945163411)) (node (lf 16174948557) (lf 7748434228663000907788) (lf 16174948557) (lf 16174948557)) (node (lf 1144050661371592886) (lf 909824992404389938) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 963870386419859607) (lf 7526983236581629083676) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622839) (lf 141298385469462) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 9224173755661961019406) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 8707809069770579001418) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 160532187643941) (lf 9297996769550045495326) (lf 160532187643941) (lf 160532187643941)) (node (lf 9445588753034933305504) (lf 1062960573539254346) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729169) (lf 1125982378402201622) (lf 729169) (lf 729169))) (node (node (lf 7526974222789667537028) (lf 3277179) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 9372026955618059157562) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1126008767621578760) (lf 59928551661581) (lf 59928551661581)) (node (lf 17047617742) (lf 1125997771565187098) (lf 17047617742) (lf 17047617742))) (node (node (lf 1243039680132481045) (lf 7896107262643771342864) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416622771) (lf 1157522970164740108) (lf 12416622771) (lf 12416622771)) (node (lf 8929188018558074372242) (lf 9224317869750525509644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204578857179) (lf 945866983562952778) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 7969714099905612644488) (lf 6862972507520915324956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16845873339) (lf 97867339808794) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978075) (lf 1108000966584188942) (lf 67626206978075) (lf 67626206978075)) (lf 3326221))) (node (node (node (lf 9740205152083657170950) (lf 3260747) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1384489) (lf 9298140884738121613342) (lf 1384489) (lf 1384489)) (node (lf 125907840311429) (lf 7453115184498247565320) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105553) (lf 1125991176375058454) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 981891930814890000) (lf 43433863667727) (lf 43433863667727)) (node (lf 1433743) (lf 9372062994310682837068) (lf 1433743) (lf 1433743)) (node (lf 8707854109071898132620) (lf 8707529812508821061644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846315731) (lf 135255768793114) (lf 16846315731) (lf 16846315731))) (node (node (lf 7822230220957885309074) (lf 6862900447727854010392) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638307680279) (lf 91270270795790) (lf 34638307680279) (lf 34638307680279)) (node (lf 14295916693) (lf 738668406630465550) (lf 14295916693) (lf 14295916693)) (node (lf 16980599021) (lf 1062958375656849458) (lf 16980599021) (lf 16980599021))) (node (node (lf 10404369013426501148682) (lf 8855274910680699322396) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685107381) (lf 882795697723179044) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 108861583474708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424537))) (node (node (node (lf 1812045835) (lf 3539285) (lf 1812045835) (lf 1812045835)) (node (lf 828755251310133384) (lf 9371927866530652176424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455614601) (lf 891795198718427144) (lf 114912455614601) (lf 114912455614601)) (node (lf 991273) (lf 1126008768561102870) (lf 991273) (lf 991273))) (node (node (lf 9346855575561) (lf 981901280086278228) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686381) (lf 10805583898) (lf 16174686381) (lf 16174686381)) (node (lf 13893197967) (lf 1062926485121351692) (lf 13893197967) (lf 13893197967)) (node (lf 1135043461781422260) (lf 1107993271479074852) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 10256777031044749778950) (lf 7822320290746845429784) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 135801968320663) (lf 738678859507204116) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 8707601871202370748430) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105473) (lf 8707773037675025088580) (lf 2105473) (lf 2105473))) (node (node (lf 990895282853224596) (lf 9372026939125384740892) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12819325103) (lf 111061815533642) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 909818394126663700) (lf 14832853197) (lf 14832853197)) (lf 3359007)))) (node (node (node (node (lf 106662426919044) (lf 3227955) (lf 106662426919044) (lf 106662426919044)) (node (lf 1318945) (lf 6863008537417445982238) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 1157554859760517188) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 9224281845351552991252) (lf 17114587355) (lf 17114587355))) (node (node (lf 86321394720907) (lf 3506545) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879686309) (lf 9372026953419035902006) (lf 11879686309) (lf 11879686309)) (node (lf 120410416439435) (lf 891810591881445384) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127590605) (lf 107763280150554) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 9297870661063897497616) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177462849682) (lf 725157614727577612) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16174948497) (lf 7453367388276404027404) (lf 16174948497) (lf 16174948497)) (node (lf 136905775325369) (lf 1125997774518566962) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 31337759301641) (lf 8043492070646436053020) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416524441) (lf 909815645481811990) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 1107993270002679822) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 1126035160329830474) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 8043681222930297585694) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 1062964971585765458) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 7453223278585886048278) (lf 1827037) (lf 1827037))) (node (node (lf 7527046286980976582788) (lf 3441021) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 166030416937007) (lf 9371864833728054919240) (lf 166030416937007) (lf 166030416937007)) (node (lf 114912724082829) (lf 747675612864430092) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 135253084110874) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 9298077826646756917264) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170917) (lf 945844441829752844) (lf 12148170917) (lf 12148170917)) (node (lf 48933972369477) (lf 747678911533580302) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144052860663513306) (lf 1062964971921309778) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 17044376608779) (lf 7379508363183486566428) (lf 17044376608779) (lf 17044376608779)) (node (lf 16845856947) (lf 111061479538714) (lf 16845856947) (lf 16845856947)) (node (lf 67626072694859) (lf 675621309711040532) (lf 67626072694859) (lf 67626072694859)) (lf 3408145))) (node (node (node (lf 110512261111941) (lf 3457357) (lf 110512261111941) (lf 110512261111941)) (node (lf 2751766537) (lf 9298275992726942973982) (lf 2751766537) (lf 2751766537)) (node (lf 8412634141899923931268) (lf 6567680476157833232392) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 7748434234160559046678) (lf 1876163) (lf 1876163))) (node (node (lf 81605370723245044522893318) (lf 918841536836894748) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288719405) (lf 9372081013107238862932) (lf 3288719405) (lf 3288719405)) (node (lf 52232104534031) (lf 891795198986862604) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980533429) (lf 909818395200405540) (lf 16980533429) (lf 16980533429))) (node (node (lf 1237015) (lf 8855148807692109463576) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1157532865903755278) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803989) (lf 108861180821518) (lf 14832803989) (lf 14832803989)) (node (lf 16980484285) (lf 8707773027779420438578) (lf 16980484285) (lf 16980484285))) (node (node (lf 51129237069845) (lf 8043681221830785957916) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685058221) (lf 1062939682818326564) (lf 12685058221) (lf 12685058221)) (node (lf 1126020867820241098) (lf 135249862541332) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3162395))) (node (node (node (lf 5033385995) (lf 3359067) (lf 5033385995) (lf 5033385995)) (node (lf 11745468555) (lf 8043699245025388494892) (lf 11745468555) (lf 11745468555)) (node (lf 7969930299079227113608) (lf 135249057234952) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7583899689) (lf 9224281846451064619030) (lf 7583899689) (lf 7583899689))) (node (node (lf 44531361898505) (lf 5756068777307456864272) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 1157502079175065608) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 891802895568371724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043460841767092) (lf 135253219115044) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 100615582834835) (lf 9298059816646293913624) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 141298385453076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 108862792384526) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056881) (lf 9224317900536851087428) (lf 1056881) (lf 1056881))) (node (node (lf 17044242358287) (lf 7895963155152276619294) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292319) (lf 141303083221100) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 1125991176240840724) (lf 16980353237) (lf 16980353237)) (lf 3178789)))) (node (node (node (node (lf 13221568645) (lf 3391797) (lf 13221568645) (lf 13221568645)) (node (lf 270353) (lf 7379535385880762466334) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 111063963279434) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 91269531648022) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 3408249) (lf 112710479093899) (lf 112710479093899)) (node (lf 11611185293) (lf 8043708259921224646714) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 9224173752363426136072) (lf 1679437) (lf 1679437)) (node (lf 1135039063399366860) (lf 129753513033754) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14161436819) (lf 7379481334988652527632) (lf 14161436819) (lf 14161436819)) (node (lf 31339638579237) (lf 1157507577001721868) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823237144659) (lf 945864782794866700) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827377979451) (lf 1062957275339915332) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84122774184073) (lf 9371657643955939688476) (lf 84122774184073) (lf 84122774184073)) (node (lf 67624059232283) (lf 135250735972374) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368585) (lf 1062958373240930318) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 1126035162611531884) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541666164743) (lf 3195205) (lf 22541666164743) (lf 22541666164743)) (node (lf 1026915284316102788) (lf 8043699237328807100446) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 178125984563269) (lf 1126015366369067090) (lf 178125984563269) (lf 178125984563269)) (node (lf 1826977) (lf 9224110709665224228886) (lf 1826977) (lf 1826977))) (node (node (lf 17043571204103) (lf 3359103) (lf 17043571204103) (lf 17043571204103)) (node (lf 1450159) (lf 8855392030659290234956) (lf 1450159) (lf 1450159)) (node (lf 121509793849485) (lf 7453124193896525578252) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011597390000) (lf 129755660517402) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117108525703317) (lf 5829873772398985314328) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622741) (lf 135250735890444) (lf 12416622741) (lf 12416622741)) (node (lf 12544200349672429731860) (lf 8707529813608332689422) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144052310303523002) (lf 1126029660355772524) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 50029725442059) (lf 7379517370382741323804) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094124061) (lf 129753177489434) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 891795199523733524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522833))) (node (node (node (lf 110512261243017) (lf 3162451) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 7896026211044618059816) (lf 92919941079177) (lf 92919941079177)) (node (lf 113263121064130) (lf 6051198663690790535176) (lf 113263121064130) (lf 113263121064130)) (node (lf 15906676933) (lf 7453367393773962166294) (lf 15906676933) (lf 15906676933))) (node (node (lf 113811198697611) (lf 1080971123556745246) (lf 113811198697611) (lf 113811198697611)) (node (lf 3288670225) (lf 9298276025712291807322) (lf 3288670225) (lf 3288670225)) (node (lf 14027448523) (lf 1107967981100646412) (lf 14027448523) (lf 14027448523)) (node (lf 16980582581) (lf 1125991177314582564) (lf 16980582581) (lf 16980582581))) (node (node (lf 30238247673863) (lf 7895963151853741735960) (lf 30238247673863) (lf 30238247673863)) (node (lf 135802102669463) (lf 1062938032275816462) (lf 135802102669463) (lf 135802102669463)) (node (lf 12617996333166656897046) (lf 135249459888142) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 14093889002893577273406) (lf 1108000969000108082) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 85837127663781805736280084) (lf 9371864809538799108124) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341807) (lf 97867676262450) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 891802896105242644) (lf 8389369947) (lf 8389369947)) (lf 3293467))) (node (node (node (lf 1171595) (lf 3440993) (lf 1171595) (lf 1171595)) (node (lf 11678351498) (lf 9372062976718496792620) (lf 11678351498) (lf 11678351498)) (node (lf 972891882211803272) (lf 7453223270889304653832) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 68727060930605) (lf 1108015260772433942) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82208726765350394861289480) (lf 5829873768000938803216) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 168229171789875) (lf 725162012505718792) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436448785) (lf 108862792368140) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672183) (lf 1107996570014007332) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118209782161559) (lf 9371864807339775852568) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 909815645347594260) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 135251071451150) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105585) (lf 1062960576022282314) (lf 2105585) (lf 2105585))) (node (node (lf 52228882915343) (lf 8043555122140730982430) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 141304022745210) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 8707664924895688933396) (lf 16980353181) (lf 16980353181)) (lf 3309861))))) (node (node (node (node (node (lf 17314168838) (lf 3506477) (lf 17314168838) (lf 17314168838)) (node (lf 86441664369572614550765582) (lf 9297942726354516951070) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499761) (lf 1062947379399721010) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 945864783331737620) (lf 6376054863) (lf 6376054863))) (node (node (lf 42333143965709) (lf 3178861) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 8043708253324154880046) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175256455500821782538) (lf 108862792335368) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1639378441399271468) (lf 108862657298458) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 97316510998665) (lf 8043483056850111528976) (lf 97316510998665) (lf 97316510998665)) (node (lf 133603213615283) (lf 882794046778015752) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948559) (lf 1125991175703969804) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371822294) (lf 1126035157779693604) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 819742003801809042) (lf 6641539521041959993372) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12416639157) (lf 88520752578582) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 7748434229762512535566) (lf 5973401625) (lf 5973401625)) (node (lf 3293443) (lf 135255769530476) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 8043618172535514284062) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 17248993478) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 945838390623027222) (lf 778329) (lf 778329))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 9298140900131284402234) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710733) (lf 909835985507401736) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114734767) (lf 945853783786012698) (lf 17114734767) (lf 17114734767))) (node (node (lf 46732801155093) (lf 7527109330774125920272) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363464596172608782356) (lf 91270270779404) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 133605361377491) (lf 9224281840953506480140) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204713140467) (lf 129755660992620) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 119307280490633) (lf 7527046286976412385308) (lf 119307280490633) (lf 119307280490633)) (node (lf 11585104751533025091610) (lf 141298250317850) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711884953) (lf 1107996568537612302) (lf 16711884953) (lf 16711884953)) (lf 3244301))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 40134926082057) (lf 40134926082057)) (node (lf 11678318759) (lf 8043744273325080887326) (lf 11678318759) (lf 11678318759)) (node (lf 112713432342661) (lf 747674513084350472) (lf 112713432342661) (lf 112713432342661)) (node (lf 1777873) (lf 945847191279910934) (lf 1777873) (lf 1777873))) (node (node (lf 43433863553039) (lf 3539327) (lf 43433863553039) (lf 43433863553039)) (node (lf 1433767) (lf 9298239989218691383372) (lf 1433767) (lf 1433767)) (node (lf 8707854109071898132676) (lf 891794099475218444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846348531) (lf 135253486813210) (lf 16846348531) (lf 16846348531))) (node (node (lf 117110136283269) (lf 8043483061248158040088) (lf 117110136283269) (lf 117110136283269)) (node (lf 6936804533563976614036) (lf 88520215707662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330785941) (lf 891795199121080334) (lf 121510330785941) (lf 121510330785941)) (node (lf 14020102025499227422780) (lf 1107993272418598962) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10404224882845128286218) (lf 7822257242551085383708) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094009373) (lf 91270472278052) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356819) (lf 738671705165348884) (lf 138003676356819) (lf 138003676356819)) (lf 3277079))) (node (node (node (lf 900812294652559497) (lf 3391829) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 6789194545579406164104) (lf 9371846801737359360040) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614661) (lf 1107966881320566792) (lf 114912455614661) (lf 114912455614661)) (node (lf 991345) (lf 945864783465955350) (lf 991345) (lf 991345))) (node (node (lf 927837191354318991) (lf 981894683016511560) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16174686383) (lf 88520082333708) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 108861046603788) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980418741) (lf 891820489365291044) (lf 16980418741) (lf 16980418741))) (node (node (lf 47832447049751) (lf 7379517368183718068248) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 725162013311025172) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 891802895702589454) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114816703) (lf 1062958376864809028) (lf 17114816703) (lf 17114816703))) (node (node (lf 121508719730837) (lf 9150566931048665137180) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228243487) (lf 17248600230) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 801732003069575188) (lf 6241755165) (lf 6241755165)) (lf 3473693)))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 1204363) (lf 1204363)) (node (lf 999903581619609750) (lf 8043591150937750011934) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 96718788214909369626001440) (lf 909834887673495620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 7748542319452104507412) (lf 8523603999) (lf 8523603999))) (node (node (lf 9887797112474236461066) (lf 3285391) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11068316686594672459788) (lf 9371864822732938641460) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120410416455883) (lf 135251071401992) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091597) (lf 135250936365082) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7674638256168252850312) (lf 7379409277394614468624) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133603213598867) (lf 945844441561317384) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027432081) (lf 8707664920497642422284) (lf 14027432081) (lf 14027432081)) (node (lf 1144050111280234678) (lf 945853789423419442) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 963870386419851410) (lf 7600770212876601507868) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416622761) (lf 801729254424723478) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 891820487888896014) (lf 8120901705) (lf 8120901705)) (node (lf 3416479) (lf 1108000970610720842) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1543577607) (lf 1543577607)) (node (lf 160532187676709) (lf 9371783745845017919518) (lf 160532187676709) (lf 160532187676709)) (node (lf 1614019) (lf 135253487525962) (lf 1614019) (lf 1614019)) (node (lf 1056857) (lf 747687708163604502) (lf 1056857) (lf 1056857))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 9298276008120105762874) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 8707809033486695284744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17047617710) (lf 108864805044250) (lf 17047617710) (lf 17047617710))) (node (node (lf 1243039680132513813) (lf 8043681215233716191248) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 103915996995749) (lf 882794047046451212) (lf 103915996995749) (lf 103915996995749)) (node (lf 8929206032956583854226) (lf 1108015260101345292) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204578857147) (lf 1062960573874798666) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 7969822190145161576596) (lf 7379481341585722294300) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325107) (lf 141299189956634) (lf 12819325107) (lf 12819325107)) (node (lf 52232909905947) (lf 9224317870850037137422) (lf 52232909905947) (lf 52232909905947)) (lf 3211535))) (node (node (node (lf 92918464454789) (lf 3293515) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786647049) (lf 9371927861033094037534) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377182341) (lf 7748263089678137262088) (lf 125908377182341) (lf 125908377182341)) (node (lf 1712289) (lf 7231925400095752077334) (lf 1712289) (lf 1712289))) (node (node (lf 81604190059559036492267526) (lf 981891931351760920) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 9372081008709192351820) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 6051207673089068548108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846315699) (lf 801732004143317028) (lf 16846315699) (lf 16846315699))) (node (node (lf 7822230218758660702340) (lf 7379409281792660979736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437260579666835947542) (lf 141298385403918) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14564368581) (lf 91268994777102) (lf 14564368581) (lf 14564368581)) (node (lf 16980599005) (lf 135253219229746) (lf 16980599005) (lf 16980599005))) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 108862658322468) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 909808493555564564) (lf 999920078253867210) (lf 999920078253867210)) (lf 3473689))) (node (node (node (lf 5033271307) (lf 3359063) (lf 5033271307) (lf 5033271307)) (node (lf 828759099802173576) (lf 9372026945722454507560) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 119310502125705) (lf 7453160220494521352200) (lf 119310502125705) (lf 119310502125705)) (node (lf 598057) (lf 7748542320551616135190) (lf 598057) (lf 598057))) (node (node (lf 26939175854093) (lf 1135026965952036954) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879653521) (lf 111061479989322) (lf 11879653521) (lf 11879653521)) (node (lf 14966972615) (lf 135249325670412) (lf 14966972615) (lf 14966972615)) (node (lf 1135043461781291188) (lf 909835987386449956) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 10256777044238889312262) (lf 7896107267041817853976) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 7010591510958326464662) (lf 1157515274120101908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 1107975677816373262) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056895) (lf 1107996572161491012) (lf 1056895) (lf 1056895))) (node (node (lf 990895282853224588) (lf 9372080982320913285148) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325087) (lf 141300801519690) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 945847191145693204) (lf 16980353243) (lf 16980353243)) (lf 3408159)))) (node (node (node (node (lf 9463472261) (lf 3277107) (lf 9463472261) (lf 9463472261)) (node (lf 270367) (lf 7379517371482252951582) (lf 270367) (lf 270367)) (node (lf 2105535) (lf 135253084872772) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 8707809040083765051412) (lf 14967070879) (lf 14967070879))) (node (node (lf 95117487743115) (lf 3539313) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686285) (lf 9372062982216054931510) (lf 11879686285) (lf 11879686285)) (node (lf 927853687049044106) (lf 7453286321284087955464) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 139104127590573) (lf 13288914970) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 6715371526736136437776) (lf 14161191059) (lf 14161191059)) (node (lf 1089973376486105234) (lf 725160913262510092) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1728595) (lf 8707745985290935238668) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 108864805847108) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84628054252200188107210772) (lf 8855148809891132719132) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622825) (lf 945844442500841494) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 9224254820455253835790) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 1108015264798965842) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271623) (lf 3522881) (lf 13745036271623) (lf 13745036271623)) (node (lf 99517145063557) (lf 9298059819944828796958) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 1062964969438281810) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 7748371183765775745046) (lf 1827033) (lf 1827033))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 1360121175547961358) (lf 9372026963314640552008) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 121509793849541) (lf 6567680478356856487948) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132188794928) (lf 1126007667169984538) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 117108525670547) (lf 9371864802941729341456) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170901) (lf 1157540562351046668) (lf 12148170901) (lf 12148170901)) (node (lf 51132995625029) (lf 891794099609436174) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144052860663513274) (lf 135254024437842) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 32437673631771) (lf 7527082315773431414812) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 141300800765978) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 50033349713947) (lf 6051207677487115059220) (lf 50033349713947) (lf 50033349713947)) (lf 3440913))) (node (node (node (lf 92919001391241) (lf 3490125) (lf 92919001391241) (lf 92919001391241)) (node (lf 10920724719606218129416) (lf 9372080983420424912926) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8412670170696942895236) (lf 891790800671850504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 8707664925995200561174) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387275) (lf 981891931620196380) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719377) (lf 9372026971011221946454) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423588720623630) (lf 7453160222693544607756) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16309199029) (lf 945847192219435044) (lf 16309199029) (lf 16309199029))) (node (node (lf 17044108140551) (lf 9297870665461944008728) (lf 17044108140551) (lf 17044108140551)) (node (lf 135802102669491) (lf 108862456840206) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295802005) (lf 909805195020681230) (lf 14295802005) (lf 14295802005)) (node (lf 9445872513899808129212) (lf 1107996570953531442) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537051025421) (lf 7600977378459460927516) (lf 33537051025421) (lf 33537051025421)) (node (lf 12684992669) (lf 135250937389092) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331868874) (lf 747687708029386772) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195163))) (node (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 12550774923) (lf 9298077842039919706156) (lf 12550774923) (lf 12550774923)) (node (lf 936859236700815496) (lf 747687707224080392) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8120770601) (lf 8707809041183276679190) (lf 8120770601) (lf 8120770601))) (node (node (lf 26939175837705) (lf 5829855753602429288464) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439284441139) (lf 725157614459142152) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 7748371178268217606156) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672243) (lf 1126008769500626980) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118207768879251) (lf 9371846792941266337816) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 801729254290505748) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 909818393724010510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105599) (lf 1108015263859441732) (lf 2105599) (lf 2105599))) (node (node (lf 34636696870935) (lf 8043537107742221467678) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325175) (lf 16510140577) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 891810592686751764) (lf 14832803997) (lf 14832803997)) (lf 3195173)))) (node (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (node (lf 1319071) (lf 7527109338470707314718) (lf 1319071) (lf 1319071)) (node (lf 2105533) (lf 115462009790546) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 801723200399687702) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552835723) (lf 3424633) (lf 112711552835723) (lf 112711552835723)) (node (lf 15906218149) (lf 8043735281518988918842) (lf 15906218149) (lf 15906218149)) (node (lf 44535388921925) (lf 891820487486242824) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135039063399366828) (lf 16510140442) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 945853788350218387) (lf 8043564121643404345360) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 33538661834789) (lf 88520081489932) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823505580115) (lf 1062958373106712588) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727731871803) (lf 135253084913732) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 101715094462613) (lf 6862945485923151052828) (lf 101715094462613) (lf 101715094462613)) (node (lf 67624193450035) (lf 135249997602838) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711885013) (lf 135253218934798) (lf 16711885013) (lf 16711885013)) (lf 3211529))) (node (node (node (lf 40134925950983) (lf 3227973) (lf 40134925950983) (lf 40134925950983)) (node (lf 1026919682362613892) (lf 9371864810638310735902) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 178126521434181) (lf 141303754883180) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810649) (lf 801732003203792918) (lf 1810649) (lf 1810649))) (node (node (lf 25839664226311) (lf 3383707) (lf 25839664226311) (lf 25839664226311)) (node (lf 11879702695) (lf 9150539935839179931724) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871693) (lf 7748272099076415275020) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023667) (lf 16510402586) (lf 2023667) (lf 2023667))) (node (node (lf 99516071190661) (lf 6641530511643681980440) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 1125988426924900364) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200349672429617172) (lf 675618011176157198) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2072701) (lf 137455463612538) (lf 2072701) (lf 2072701))) (node (node (lf 50031738724379) (lf 8043600157037493141532) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107771) (lf 141303082745882) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 7453160227091591118868) (lf 121510733439179) (lf 121510733439179)) (lf 3277077))) (node (node (node (lf 756688309946753156) (lf 3227987) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 97318121824393) (lf 7379535391378320605224) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661167575234) (lf 747678911130927112) (lf 117661167575234) (lf 117661167575234)) (node (lf 15906676901) (lf 7748515298953851863062) (lf 15906676901) (lf 15906676901))) (node (node (lf 113811198828687) (lf 981891932425502760) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703057) (lf 9372063002007264231514) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 9224047653772882788364) (lf 114912858300559) (lf 114912858300559)) (node (lf 16711983317) (lf 891810593760493604) (lf 16711983317) (lf 16711983317))) (node (node (lf 47830433718279) (lf 7379472332187444281368) (lf 47830433718279) (lf 47830433718279)) (node (lf 105015642841255) (lf 1157554856136638478) (lf 105015642841255) (lf 105015642841255)) (node (lf 1540282755513507862) (lf 1125977980355690510) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 14093889002893577273406) (lf 9224317890641246437426) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 85837127663781805736280076) (lf 8043708243428550230044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341791) (lf 107763280912452) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 7453223277486374420500) (lf 6241869853) (lf 6241869853)) (lf 3326235))) (node (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (node (lf 12483657866) (lf 9372080991117006307372) (lf 12483657866) (lf 12483657866)) (node (lf 1663051) (lf 7748371176069194350600) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 9224434968838395494422) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072140) (lf 6862891436130552741904) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 168229171806259) (lf 88519813054472) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436416017) (lf 909818393589792780) (lf 5436416017) (lf 5436416017)) (node (lf 136905775308983) (lf 9224281854147646013476) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100615985488019) (lf 9372026936926361485336) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639541) (lf 945844442366623764) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061472918) (lf 1125991175838187534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 135253487829066) (lf 3162371) (lf 3162371))) (node (node (lf 52231030431771) (lf 6862972508620426952734) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 882803394304573490) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 1107983374800535572) (lf 6376087639) (lf 6376087639)) (lf 3326245))))) (node (node (node (node (node (lf 1138821) (lf 3522861) (lf 1138821) (lf 1138821)) (node (lf 122606218043535) (lf 6862999530218191224862) (lf 122606218043535) (lf 122606218043535)) (node (lf 466993) (lf 1157554858552557618) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 1062958373643583508) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217707533) (lf 3244397) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477723173) (lf 9372026949020989390894) (lf 59927477723173) (lf 59927477723173)) (node (lf 1486230763086635018) (lf 909818393321357320) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 139104396091621) (lf 909817289648668698) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 6493974569610265067656) (lf 6346391609265000529936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 102816619585683) (lf 108862456791048) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027448465) (lf 891810592149880844) (lf 14027448465) (lf 14027448465)) (node (lf 1144050661371822262) (lf 882803394640117810) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 963857191877664914) (lf 6862900449926877265948) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416639145) (lf 738678859641421846) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 8707664921597154050062) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 1126029662503256172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 29140078370853) (lf 8855274911780210950174) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105521) (lf 945866983227408458) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 1062931982679490582) (lf 778321) (lf 778321))) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 9371927876426256826426) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 945864782526431240) (lf 59928820162629) (lf 59928820162629)) (node (lf 16174932143) (lf 1062947375842476058) (lf 16174932143) (lf 16174932143))) (node (node (lf 46732801187861) (lf 8043618164838932889616) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363464596172608667668) (lf 141298385387532) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 133605092909203) (lf 8707809035685718540300) (lf 133605092909203) (lf 133605092909203)) (node (lf 139105067229371) (lf 16510402726) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 119309428007061) (lf 8043555121041219354652) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685107379) (lf 11141390362) (lf 12685107379) (lf 12685107379)) (node (lf 1794139) (lf 9224281842053018107918) (lf 1794139) (lf 1794139)) (lf 3260685))) (node (node (node (lf 9740061028098951421958) (lf 3195211) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12215189671) (lf 8855419026968287068190) (lf 12215189671) (lf 12215189671)) (node (lf 125908377215173) (lf 6567671468958578475016) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105561) (lf 1062940781591756822) (lf 2105561) (lf 2105561))) (node (node (lf 25840603750411) (lf 878288798419763216) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819226767) (lf 9372026965513663807564) (lf 12819226767) (lf 12819226767)) (node (lf 8117504253868195217548) (lf 7453151215494289850380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880275) (lf 1062964968028782618) (lf 16577880275) (lf 16577880275))) (node (node (lf 6641530511650192507012) (lf 6198817661073102192664) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 141296773840910) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 7748308128972945932302) (lf 14295916741) (lf 14295916741)) (node (lf 114852675792889672121417788) (lf 909835988325974066) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10404368998033204142090) (lf 7896044218846057807900) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8389107757) (lf 141298385584164) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 91269397430292) (lf 138003676356811) (lf 138003676356811)) (lf 3375385))) (node (node (node (lf 1138699) (lf 3424597) (lf 1138699) (lf 1138699)) (node (lf 828759099802173604) (lf 9371864816135868874792) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 119310502125765) (lf 747680010642571272) (lf 119310502125765) (lf 119310502125765)) (node (lf 925769) (lf 1062958373777801238) (lf 925769) (lf 925769))) (node (node (lf 927837191354310794) (lf 981896882039767116) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11879686313) (lf 88520216551438) (lf 11879686313) (lf 11879686313)) (node (lf 14966972619) (lf 909804095509053452) (lf 14966972619) (lf 14966972619)) (node (lf 16980287669) (lf 7453367401470543560740) (lf 16980287669) (lf 16980287669))) (node (node (lf 47832446984199) (lf 7379535382582227583000) (lf 47832446984199) (lf 47832446984199)) (node (lf 105015642742935) (lf 88520618360852) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 7453223274187839537166) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783967) (lf 135253219377220) (lf 17114783967) (lf 17114783967))) (node (node (lf 846764701413179532) (lf 9298140883638609985564) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8523341855) (lf 111061815083041) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 882796796362391572) (lf 8389369885) (lf 8389369885)) (lf 3490077)))) (node (node (node (node (lf 1597579) (lf 3162419) (lf 1597579) (lf 1597579)) (node (lf 999903581619609742) (lf 8855247890182446678046) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564857) (lf 945863684692525124) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 8707773011286746021908) (lf 14967070935) (lf 14967070935))) (node (node (lf 9887797121270329483274) (lf 3457393) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11068532865974057410572) (lf 9372026952319524274228) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 113813212455051) (lf 1125991175435534344) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091565) (lf 1125990074983677978) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674638256168252833928) (lf 7526983229984559317008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 837769598330101906) (lf 1062938031873163272) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16174948553) (lf 1107983374263664652) (lf 16174948553) (lf 16174948553)) (node (lf 1693423836756377656) (lf 1062947379735265330) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 1253401) (lf 7822131141761518780444) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 882794047717539862) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 7453367389375915655182) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 1108015264262094922) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 1543626759) (lf 1543626759)) (node (lf 99517413531813) (lf 7822320294045380313118) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 141303754604618) (lf 1630403) (lf 1630403)) (node (lf 1056849) (lf 6567779563046216957974) (lf 1056849) (lf 1056849))) (node (node (lf 7527046286980976582794) (lf 3391869) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 9372062984415078187066) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 639588114645499916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16107815086) (lf 909834881834975258) (lf 16107815086) (lf 16107815086))) (node (node (lf 99516071190675) (lf 9371846788543219826704) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685058227) (lf 108862456823820) (lf 12685058227) (lf 12685058227)) (node (lf 8929206034056095482002) (lf 1126035156169080844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204578660539) (lf 135253487566922) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7969822190145161576584) (lf 8043564128240474112028) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001528610995) (lf 107762944606234) (lf 138001528610995) (lf 138001528610995)) (node (lf 52232909840411) (lf 9224434964440348983310) (lf 52232909840411) (lf 52232909840411)) (lf 3244303))) (node (node (node (lf 110510650499205) (lf 3342667) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288670245) (lf 9298239963929923944478) (lf 3288670245) (lf 3288670245)) (node (lf 8412670172896167502018) (lf 8707493781512778776584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445732885817342951584) (lf 891810592820969494) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81605370651179753903570950) (lf 878288799225069596) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12819226791) (lf 9372026966613175435342) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898083468) (lf 747680010911006732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16309182643) (lf 882796797436133412) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230220957683957892) (lf 7526983234382605828120) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1396149973103861782) (lf 801729253887852558) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 14564368533) (lf 801718802353176590) (lf 14564368533) (lf 14564368533)) (node (lf 16980598973) (lf 1126008770440151090) (lf 16980598973) (lf 16980598973))) (node (node (lf 15944730714125) (lf 9297996768450533867548) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 909817295487451172) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967399051474) (lf 945837291111399444) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3490073))) (node (node (node (lf 1812062219) (lf 3424599) (lf 1812062219) (lf 1812062219)) (node (lf 828759099802157192) (lf 7527109346167288709164) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 119310502109321) (lf 91268592123912) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121098313) (lf 8707773012386257649686) (lf 8121098313) (lf 8121098313))) (node (node (lf 44531361898509) (lf 1144046259834699888) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686377) (lf 137449759055994) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 1125976880844062732) (lf 122609439662223) (lf 122609439662223)) (node (lf 1117025763797401780) (lf 945864784405479460) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 10256777044239291965446) (lf 8043681219631762702360) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 91270270844948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 801732002666921998) (lf 135804653068487) (lf 135804653068487)) (node (lf 1056893) (lf 9224281871739832057924) (lf 1056893) (lf 1056893))) (node (node (lf 8117414157133615890572) (lf 6715371534432717832222) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325179) (lf 115459862306898) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 1062940781457539092) (lf 14832853149) (lf 14832853149)) (lf 3440927)))) (node (node (node (node (lf 10000343173) (lf 3309875) (lf 10000343173) (lf 10000343173)) (node (lf 270365) (lf 8043600158137004769310) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 141303754555460) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 1108000966986842132) (lf 14967038159) (lf 14967038159))) (node (node (lf 112709673787531) (lf 3252619) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906250925) (lf 8043699252721969889338) (lf 15906250925) (lf 15906250925)) (node (lf 981896882577490058) (lf 7748434226463977652232) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 130307497500845) (lf 111061815083034) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 7379454313390888255504) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620322962) (lf 1157506477490077708) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 50033618231379) (lf 1107993269868462092) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 909834888009039940) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210760) (lf 9150296715071022415900) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 1157540563022135318) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 909835985910054926) (lf 16711885015) (lf 16711885015)) (node (lf 3358983) (lf 9224435001823744327762) (lf 3358983) (lf 3358983)))) (node (node (node (lf 22541129293831) (lf 3547567) (lf 22541129293831) (lf 22541129293831)) (node (lf 99517413499013) (lf 7600977379558972555294) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459212463857270853) (lf 1157554860700041298) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827025) (lf 8707601875600417259542) (lf 1827025) (lf 1827025))) (node (node (lf 17043571204107) (lf 3506557) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879702695) (lf 9372062992111659581512) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871749) (lf 7231763265011608305676) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177937) (lf 111063962566682) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136283283) (lf 8043708236831480463376) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 1062938032141598732) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 7453151216593801478158) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144052860663316666) (lf 1126015366704611410) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 50029859676187) (lf 8043591149838238384156) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124085) (lf 115459526115354) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 747680011447877652) (lf 67626072694811) (lf 67626072694811)) (lf 3457297))) (node (node (node (lf 110511187435657) (lf 3359055) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121824421) (lf 7379508369780556333096) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 7453124191697502322696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16242213058) (lf 1107983374934753302) (lf 16242213058) (lf 16242213058))) (node (node (lf 113811198713999) (lf 878304192522305566) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703087) (lf 9298239996915272777818) (lf 7583703087) (lf 7583703087)) (node (lf 1504253957957607438) (lf 7748308127873434304524) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 16980582629) (lf 1062940782531280932) (lf 16980582629) (lf 16980582629))) (node (node (lf 30238650343447) (lf 6715371531134182948888) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 909815644944941070) (lf 101717107859607) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 945833992576516110) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089087) (lf 9224281861844227407922) (lf 2089087) (lf 2089087))) (node (node (lf 51129237069837) (lf 8043699236229295472668) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091037) (lf 1125990077601628196) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 6567779561946705330196) (lf 6241869909) (lf 6241869909)) (lf 3244315))) (node (node (node (lf 1155211) (lf 3375457) (lf 1155211) (lf 1155211)) (node (lf 102266259734666) (lf 9371864818334892130348) (lf 102266259734666) (lf 102266259734666)) (node (lf 972888033719779464) (lf 6567779555349635563528) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 1108000967121059862) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 6641512492847125954576) (lf 44531361882121) (lf 44531361882121)) (node (lf 1378133375436881971) (lf 725160912994074632) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465225) (lf 8707601870102859120652) (lf 5436465225) (lf 5436465225)) (node (lf 136905775538359) (lf 7748542328248197529636) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100615985504407) (lf 7822338305145354944536) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 882794047583322132) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 945847190743040014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105597) (lf 1126035159927177284) (lf 2105597) (lf 2105597))) (node (node (lf 52228882915351) (lf 6862963501421172195358) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 17248993446) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 7453286327881157722132) (lf 16980353229) (lf 16980353229)) (lf 3227941)))) (node (node (node (node (lf 11074117765) (lf 3359031) (lf 11074117765) (lf 11074117765)) (node (lf 1319069) (lf 7600896314765679738910) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 129755660951660) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 882787994900316182) (lf 14966972575) (lf 14966972575))) (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684992653) (lf 8043744288718243676218) (lf 12684992653) (lf 12684992653)) (node (lf 51132458688581) (lf 7453367386077380771848) (lf 51132458688581) (lf 51132458688581)) (node (lf 1080994217999302828) (lf 137450094542874) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1220629) (lf 7379508356586416799760) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 141296639623180) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505596499) (lf 135253218918412) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827243499579) (lf 1126007670123216964) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 119307280507029) (lf 7379454319987958022172) (lf 119307280507029) (lf 119307280507029)) (node (lf 67624193450011) (lf 141303754178582) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 1126008768024231950) (lf 14564368537) (lf 14564368537)) (lf 3293449))) (node (node (node (lf 22541666230281) (lf 3260741) (lf 22541666230281) (lf 22541666230281)) (node (lf 1026919682631049348) (lf 8043708244528061857822) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 178126521466949) (lf 1126029660020228204) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810641) (lf 882796796496609302) (lf 1810641) (lf 1810641))) (node (node (lf 43431850270727) (lf 3408255) (lf 43431850270727) (lf 43431850270727)) (node (lf 11879702671) (lf 8855419052257054507084) (lf 11879702671) (lf 11879702671)) (node (lf 130306960629957) (lf 8707502790911056789516) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056435) (lf 137452242026522) (lf 2056435) (lf 2056435))) (node (node (lf 117108257235077) (lf 6862891440528599253016) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685058213) (lf 1157562552583929868) (lf 12685058213) (lf 12685058213)) (node (lf 119311307530437) (lf 6051207674188580175886) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727732019261) (lf 891820490304815154) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 32437673615371) (lf 7379535384781250838556) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094074925) (lf 16510099482) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 7748308132271480815636) (lf 138003542139091) (lf 138003542139091)) (lf 3293461))) (node (node (node (lf 900803498022609028) (lf 3277139) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 101716168335497) (lf 8043618178033072422952) (lf 101716168335497) (lf 101716168335497)) (node (lf 117661570228418) (lf 891794099206782984) (lf 117661570228418) (lf 117661570228418)) (node (lf 1876165) (lf 1107993270539550742) (lf 1876165) (lf 1876165))) (node (node (lf 783713206245908618) (lf 981891932693938220) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11879702701) (lf 9372063014101892137072) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 738667307118837772) (lf 14027448519) (lf 14027448519)) (node (lf 16711983285) (lf 7453286336677250744356) (lf 16711983285) (lf 16711983285))) (node (node (lf 47832447000599) (lf 7527046284777389129752) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 135250735906830) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748167) (lf 747687707626733582) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720445434923302974) (lf 1108015262651482162) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 85837127663781805736230924) (lf 8043735265026314502172) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341883) (lf 13288914977) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 7748371182666264117268) (lf 8389369941) (lf 8389369941)) (lf 3375389))) (node (node (node (lf 1663115) (lf 3490145) (lf 1663115) (lf 1663115)) (node (lf 12483674250) (lf 7379508373079091216430) (lf 12483674250) (lf 12483674250)) (node (lf 50033081294923) (lf 1107975677413720072) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792233005) (lf 1126035156840169494) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072136) (lf 7379400270195359711248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 102816619602099) (lf 738678858701897736) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 945847190608822284) (lf 7583965201) (lf 7583965201)) (node (lf 140204310421687) (lf 8707809048879858073636) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532435) (lf 9372080980121890029592) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825541145) (lf 1062938032678469652) (lf 3825541145) (lf 3825541145)) (node (lf 9076798001593970114710) (lf 7231925395697705566222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 1126010970805583946) (lf 3195139) (lf 3195139))) (node (node (lf 34636696838159) (lf 7379481342685233922078) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 108863597846578) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 891820488291549204) (lf 6376087631) (lf 6376087631)) (lf 3457321))))) (node (node (node (node (node (lf 1204357) (lf 3359023) (lf 1204357) (lf 1204357)) (node (lf 855771900802154638) (lf 7379508364282998194206) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1056825) (lf 108864805806148) (lf 1056825) (lf 1056825)) (node (lf 6376054815) (lf 135253218983956) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217805837) (lf 3309933) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 9372080992216517935150) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486237360156401674) (lf 945847190340386824) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 132507057823949) (lf 945846087204503578) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7674566190327676371080) (lf 6641539514444890226704) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133603213631667) (lf 141300532838408) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027432137) (lf 7453286323483111211020) (lf 14027432137) (lf 14027432137)) (node (lf 1117028513516011702) (lf 108863597887538) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 963870386017198226) (lf 7379409283991684235292) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416639129) (lf 91270270861334) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 1107983374397882382) (lf 8120901717) (lf 8120901717)) (node (lf 3326211) (lf 137455463874682) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 160531650773029) (lf 9150422816960100646942) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105505) (lf 1157540566511796298) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 135249996759062) (lf 761937) (lf 761937))) (node (node (lf 6346382602072256233604) (lf 3244411) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 9298239979323086733370) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1062958372838277128) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114456239) (lf 135251876003866) (lf 17114456239) (lf 17114456239))) (node (node (lf 1243022086335823893) (lf 7822320286348798918672) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 101716973740181) (lf 801729253753634828) (lf 101716973740181) (lf 101716973740181)) (node (lf 8929206034056162730178) (lf 1108000966449971212) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139105067032763) (lf 137452242387066) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 6789122479188201341064) (lf 9297933718055750565916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001394393267) (lf 17248337946) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398212635) (lf 8707809036785230168078) (lf 51133398212635) (lf 51133398212635)) (lf 3293453))) (node (node (node (lf 9740205152083120300038) (lf 3244363) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12215238823) (lf 9150566932148176764958) (lf 12215238823) (lf 12215238823)) (node (lf 125908377247941) (lf 891789701160206344) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777825) (lf 135251071516694) (lf 1777825) (lf 1777825))) (node (node (lf 43432789794823) (lf 918841536031588368) (lf 43432789794823) (lf 43432789794823)) (node (lf 1564847) (lf 9298276018015710412876) (lf 1564847) (lf 1564847)) (node (lf 8707800064226900869260) (lf 7748299120674179547148) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880243) (lf 135254023749658) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822122132367603810436) (lf 6641539518842936737816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772796951) (lf 738678859104550926) (lf 31339772796951) (lf 31339772796951)) (node (lf 117112149942421) (lf 8707538820807587446798) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020102025498287898684) (lf 945864785345003570) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10404369013426366930954) (lf 8043618171436002656284) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107741) (lf 801730904430362660) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 801722100888059924) (lf 138003407855819) (lf 138003407855819)) (lf 3408153))) (node (node (node (lf 1006739467) (lf 3490133) (lf 1006739467) (lf 1006739467)) (node (lf 792726454291169416) (lf 9298140890235679752232) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 110514274869385) (lf 6567716504954852261896) (lf 110514274869385) (lf 110514274869385)) (node (lf 925737) (lf 135253219000342) (lf 925737) (lf 925737))) (node (node (lf 1187857) (lf 981897981551394894) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 88520619204628) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 945832893064888332) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135043461781422292) (lf 7748515306650433257508) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 10256632915856673923078) (lf 8043618169236979400728) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505322663) (lf 141297176494100) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 7748371179367729233934) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099733975230) (lf 7748542345840383574084) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990879889489035404) (lf 9371927859933582409756) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325111) (lf 111061815795786) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 108862792433684) (lf 14832853205) (lf 14832853205)) (lf 3522845)))) (node (node (node (node (lf 1597587) (lf 3195187) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843072142) (lf 9297969747952281223198) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564849) (lf 1062957275004371012) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 1107996568940265492) (lf 14967070927) (lf 14967070927))) (node (node (lf 9887797121271134789642) (lf 3482023) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 90673421238059478307602444) (lf 8043618185729653817398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410282221707) (lf 7231925392399170682888) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057627309) (lf 97867675353114) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 8043492064049366286352) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376620331187) (lf 1157554855733985288) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027399313) (lf 891820487754678284) (lf 14027399313) (lf 14027399313)) (node (lf 16712130745) (lf 135251876954162) (lf 16712130745) (lf 16712130745))) (node (node (lf 13745439023113) (lf 7895918118056491204636) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 108862456905750) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 7748515294555805351950) (lf 8120901657) (lf 8120901657)) (node (lf 3482023) (lf 9224434997425697816650) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1179955197938565127) (lf 3473729) (lf 1179955197938565127) (lf 1179955197938565127)) (node (lf 95119098552453) (lf 7896107270340352737310) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 1126010968322555978) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 891802896239460374) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 9372080998813587701818) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 6051171644292049518604) (lf 114912724082885) (lf 114912724082885)) (node (lf 17047339182) (lf 945863679390810138) (lf 17047339182) (lf 17047339182))) (node (node (lf 117108257235091) (lf 8043699229632225706000) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 909815644810723340) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 666610811921399822) (lf 1744981) (lf 1744981)) (node (lf 138005018534075) (lf 1126010968658100298) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 7969822190145161560200) (lf 6862999529118679597084) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16845889723) (lf 13288874010) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195803) (lf 1126035156303298574) (lf 67626341195803) (lf 67626341195803)) (lf 3375377))) (node (node (node (lf 92919001325701) (lf 3391821) (lf 92919001325701) (lf 92919001325701)) (node (lf 3825541157) (lf 9372026940224896368670) (lf 3825541157) (lf 3825541157)) (node (lf 7822338331541218279556) (lf 747675612595994632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 7453286328980669349910) (lf 1990885) (lf 1990885))) (node (node (lf 81605370723237347941498886) (lf 878304192388087836) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11745419407) (lf 9372026969911710318676) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 7231799293808627335180) (lf 1695823) (lf 1695823)) (node (lf 16980533461) (lf 108862792564772) (lf 16980533461) (lf 16980533461))) (node (node (lf 7822230220957885309060) (lf 8043492068447412797464) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957927) (lf 882794047180668942) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804037) (lf 882783596853805070) (lf 14832804037) (lf 14832804037)) (node (lf 16980484317) (lf 7748542335944778924082) (lf 16980484317) (lf 16980484317))) (node (node (lf 33537051025429) (lf 9371783744745506291740) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091067) (lf 945846092506480676) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967399051466) (lf 1062930883167862804) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3522841))) (node (node (node (lf 5033287691) (lf 3539287) (lf 5033287691) (lf 5033287691)) (node (lf 12550791341) (lf 8043618180232095678508) (lf 12550791341) (lf 12550791341)) (node (lf 972891882211819716) (lf 108860778168328) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121098281) (lf 1107996569074483222) (lf 8121098281) (lf 8121098281))) (node (node (lf 26939175854089) (lf 1144052856904466556) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686353) (lf 725156514947497992) (lf 16174686353) (lf 16174686353)) (node (lf 13893165199) (lf 747687707492515852) (lf 13893165199) (lf 13893165199)) (node (lf 1135040162306883764) (lf 1062958374717325348) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 87421443301523) (lf 8855337958876459368472) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 91269398274068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 882796795959738382) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056889) (lf 1108000970208067652) (lf 1056889) (lf 1056889))) (node (node (lf 1302559) (lf 7379454321087469649950) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 129753513468012) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 135251071500308) (lf 14832804045) (lf 14832804045)) (lf 3490079)))) (node (node (node (node (lf 11074084997) (lf 3326259) (lf 11074084997) (lf 11074084997)) (node (lf 270361) (lf 9297978755151535980574) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 1126007669787672644) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 738672804676976662) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049483) (lf 3375481) (lf 95118293049483) (lf 95118293049483)) (node (lf 12684992677) (lf 9298077849736501100602) (lf 12684992677) (lf 12684992677)) (node (lf 981897982089117834) (lf 1107983373995229192) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104127393965) (lf 115459861659674) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161207443) (lf 7379472327789397770256) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 725162012774154252) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 909835985775837196) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827377979483) (lf 945863685028069444) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107194376) (lf 9297870667660967264284) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 1062938032812687382) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 945864782929084430) (lf 14564384921) (lf 14564384921)) (node (lf 3383707) (lf 1126035160866701394) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133315338247) (lf 3178821) (lf 40133315338247) (lf 40133315338247)) (node (lf 810742502202318980) (lf 7822338308443889827870) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1459212463857270853) (lf 135254024396882) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105567) (lf 1107975678353244182) (lf 2105567) (lf 2105567))) (node (node (lf 25839664226315) (lf 3539325) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879702671) (lf 9372081006510169096264) (lf 11879702671) (lf 11879702671)) (node (lf 112713566560397) (lf 891790800940285964) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177905) (lf 115462009143322) (lf 16175177905) (lf 16175177905))) (node (node (lf 99516339658901) (lf 9372026932528314974224) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622757) (lf 1157554856002420748) (lf 12416622757) (lf 12416622757)) (node (lf 51132995510293) (lf 7748299121773691174926) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135045111048782010) (lf 135255769268332) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 32437539397643) (lf 6863008536317934354460) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094124077) (lf 141301337702426) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 6567716511551922028564) (lf 67626072629275) (lf 67626072629275)) (lf 3490065))) (node (node (node (lf 110512261177481) (lf 3457359) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335525) (lf 7379517376979811090472) (lf 101716168335525) (lf 101716168335525)) (node (lf 118211393167559) (lf 7748272096877392019464) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941733) (lf 891820488425766934) (lf 1941733) (lf 1941733))) (node (node (lf 113810124955787) (lf 981891931754414110) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288702993) (lf 9372026973210245202010) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 8707538819708075819020) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980582613) (lf 135251071631396) (lf 16980582613) (lf 16980582613))) (node (node (lf 47830836387863) (lf 7379454317788934766616) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 945844441963970574) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1062927584632979470) (lf 1761367) (lf 1761367)) (node (lf 1720445434923532350) (lf 8707809056576439468082) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 85837127537679366701088780) (lf 9298077833243826683932) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228341815) (lf 1157562554194542628) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 7231862348601457147924) (lf 6241869901) (lf 6241869901)) (lf 3277083))) (node (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 12483674284) (lf 9372026947921477763116) (lf 12483674284) (lf 12483674284)) (node (lf 972891882211819656) (lf 891802895299936264) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68727060930637) (lf 9224317875248083648534) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44533509398537) (lf 7379382255796850196496) (lf 44533509398537) (lf 44533509398537)) (node (lf 168228903354419) (lf 1157506477221642248) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465169) (lf 882796795825520652) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672215) (lf 8707773020082839044132) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118208171548823) (lf 8043699234030272217112) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639543) (lf 108862456889364) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 1062940781054885902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105593) (lf 945866985710436426) (lf 2105593) (lf 2105593))) (node (node (lf 34636696870927) (lf 7527046288075924013086) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 137450094862458) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 7748434233061047418900) (lf 14832738461) (lf 14832738461)) (lf 3260709)))) (node (node (node (node (lf 13221601413) (lf 3506487) (lf 13221601413) (lf 13221601413)) (node (lf 1319065) (lf 7822257243650597011486) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 141303083483244) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 108861717692438) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293082253) (lf 3506553) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906349229) (lf 8855419042361449857082) (lf 15906349229) (lf 15906349229)) (node (lf 59928551710789) (lf 7748515291257270468616) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413527748780) (lf 108863596937242) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 29139004497941) (lf 7379517363785671557136) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 738678858970333196) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410953392339) (lf 7748542315054057996300) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702428837122097210) (lf 111063963320394) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 101715094462601) (lf 8043537106642709839900) (lf 101715094462601) (lf 101715094462601)) (node (lf 67623924949019) (lf 1125988427595989014) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885001) (lf 7748542316153569624078) (lf 16711885001) (lf 16711885001)) (lf 3326217))) (node (node (node (lf 40133852274697) (lf 3293509) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617059377319) (lf 8043735266125826129950) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 1157562559026380908) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105565) (lf 108862792450070) (lf 2105565) (lf 2105565))) (node (node (lf 25840603766799) (lf 3473791) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226791) (lf 9150566957436944203852) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 1107963583054069772) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990867) (lf 945866977925742618) (lf 1990867) (lf 1990867))) (node (node (lf 117110136316053) (lf 7379400274593406222360) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058197) (lf 725160913396727822) (lf 12685058197) (lf 12685058197)) (node (lf 14564368595) (lf 747680011045224462) (lf 14564368595) (lf 14564368595)) (node (lf 14020102025499227553884) (lf 7453367409167124955186) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 50029859659787) (lf 7527109337371195686940) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094074909) (lf 137449758998554) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 8707538824106122330132) (lf 138003542139083) (lf 138003542139083)) (lf 3326229))) (node (node (node (lf 900812294115631236) (lf 3293523) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 97318121808009) (lf 9297996775047603634216) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 7453151213295266594824) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 9224254824853300346902) (lf 1876133) (lf 1876133))) (node (node (lf 927828394321764490) (lf 981891933230809140) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879702697) (lf 9372081028500401651824) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 91268860559372) (lf 122609439695047) (lf 122609439695047)) (node (lf 16711852213) (lf 7748434241857140441124) (lf 16711852213) (lf 16711852213))) (node (node (lf 30238650327047) (lf 7379481339386699038744) (lf 30238650327047) (lf 30238650327047)) (node (lf 100617327796375) (lf 141303754113038) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 6567779558648170446862) (lf 135804250415315) (lf 135804250415315)) (node (lf 17114816759) (lf 909835989533933636) (lf 17114816759) (lf 17114816759))) (node (node (lf 103914386137229) (lf 8043744272225569259548) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 13288915105) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 8707601874500905631764) (lf 6241820701) (lf 6241820701)) (lf 3391773))) (node (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 8043618181331607306286) (lf 1417261) (lf 1417261)) (node (lf 50032947060747) (lf 801732002264268808) (lf 50032947060747) (lf 50032947060747)) (node (lf 1639378441600868428) (lf 91270471254042) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 82209907429036952849055752) (lf 7526974222785304559632) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 100617462112403) (lf 91270270746632) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448525) (lf 1062940780920668172) (lf 14027448525) (lf 14027448525)) (node (lf 135805995245751) (lf 1108000968060583972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782145171) (lf 6346391615862070296604) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639529) (lf 135250735955988) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 891810592284098574) (lf 5973401685) (lf 5973401685)) (node (lf 3227907) (lf 1062964974068793426) (lf 3227907) (lf 3227907))) (node (node (lf 52228882882575) (lf 7527055295275178770462) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 909824992068845618) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 7453367392674450538516) (lf 8523604059) (lf 8523604059)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p35519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b243ba8acb0c9219142138425084204e4499810b00e642544ec80af0bca0f1c1168a8b06f640b408e811f217940b610a902ca16f22743f05095884e07b400e863f0836027c32f9095047904e60f6801d0c7e109c20d80e7027208b40589095868207a209cc773043207b403f82230eee2b243ba8acb0c8a109c2108a8b07820dec51d8979035e0474192881b0f1a1f8409c909513b104e63bb877502721baa51dc7730c7e109c20d8a3b023a047c85b4a3b8eee1dcc564858f06f61dd456583c10ef22b1427e82db043207b403f82230ed218dc2138413064a20643c587b10f8e20ac07d8193081602cc0a881fd041e28ea0f6c2230eee1dcc564877515961de4562863f084e1094210841b0cda19bc5588a65217e24cc10c90c1045a2a2c1e090c503da2764861837b006201644bc858f023e065c192903f0f8d43163bb877315920dec3ba8acb07821de4562866f14ca19b4558811d064a20643c587c7218a00c402c89790b1e065a862c4250842430e7ce826aa1831dcc3bb8ac90ef22b143368ab10cde299485f8933210e1dd4565863f084e106c53a8679166e020432f89d903da0d04010823ca17f1924213842500ae043285ec1af12f142ee3378a64a17310e484b8226a16f07a44ec50878cae421a446c7df115e1f1a11ac78f1119024e212841b012608d485ac0130559024e3248427084a0044859822d00be024c03c8108a167109420d90b180ea0ab2857c1cb04fe19e404080b1166d29e63bc87770eea1dcc5708add14f219dc0508ac8a15b09b412246f18eee1dcc38246eb8de2193c37550ab8d8e1c12854c01d0021429e0098010a14b005c0084fad8c8a109c2108fad0355428e3bb87750842106c32e86f10dce11543608023004a0d0a850c0a30021427e1618246984f16dc613509d87821d1a84dc8af115942663c4822aa12f1fe441fc873107d2a4e35f86548f9f1e4c3e74a918ee61ddc54987790cc62a4284ac5e503b9424e03784849f6f197c3608fb6a123147442ec00310ba222c3c0508f8ef21dcc354508d8c92191400f801308f1228e00180490ef61e664518798a11715a422e50898cd610ea843c7790eea1a62842c3eb0419420e172822d04c5269e84183bb076e269a841c9a1078a2732837c50720dd420682981dca0ff104c31b820ca0fb17cc83a507b801609ea3acc62f0eb222e443a506d843a17b4836507985be08fc1355077879a41d610e81e8a0e708741e683e7085141c635e8654a0df10fc238506d8c1e193282ec42b0a02183c833905d0c9a122c2cc845496431de4590506b8d860dba834c43f0bde131235cc7790d71419e2f385e908a92dae5b58b6908514196415840aa0c71b04189505d8a02417432650618856114a822d0450815417e35d87048413086c104505d88ca13c282dc6c7062541663c98880a0af08fc1b550558f1a226a829c62f0fbe22bc43b5051915e1ffa052c21d0bee02940f5504f915e218a43ec79110fa18ba826c07504f1412e172902ea093178433e828f095a200c429c87f10a5411e205875d208b20a445cc8bb11711f0645287c0a087091c13150419e0216cc77d503f915e206281ec3e707d2091a81dc1c92073216c3eac8950fa940de03a8010a06b144c08d5033857e09f2590c50d0d710eb61d6835b0d960c5258fcb21163e10a25ebc3e704f92f565ea8bd7085140c610f81ad0c8a10a2817c22d04d940b60ee83250fc240ae44e881aa0531b0c32a502787a20b9421450258cb6198426141a7843e069a103c21b040d408e21f8478a0431f9420587911061407e5b68b710851407630985ca928b086c10f8944a0371d8c3555019885a004280bc2c320053fde2158ff6a01301d480450158b3a06b2809c32f0289404632c8654835b087c0d6500f8ff6216a806c39720170abc13e5009885e0042803c8950f59125e2178496a00b1b2c32a48239176208a801c3b104f940063bc850905d21ae27ffc75f0e153ff63af86a88ebb1dac3ae4ffb8eda179420581dd10563fe645787de9fef151c2954ff590b6229e44a88a69fe701d40544ff180ea0a640534fef8cbe19527f6c6c70ca93fae45d886a90ab22ec42a445d885a1172441c8a311052a1e1a0823c8f87222c3e14a818ef21dd43b98a87150a19dc5404fe98c9218fc0088019002613327f3c649084e109405081089fcb1b2c1d887329fc73eec244477f8efe000a7f0cfb90fa93f2e0398fca8f07000c3c287828fa707c40e480d10fa61eae45287aa908f192431b85c7022e13c42b4818a8ff7225442347898f121fea7efc42f003e12dc22a4fdd906e21627edc0691f453e9e0018fa704553f6603481cd038d3f5e17c8fcd0a353f56439885e9fa7222c42e4fd1821e00427e7c51d05f63f3642f887310293f2e00f80109f931ddc3b9842108261c0c382856b06d53f1e010814c9f8b0044139823c9f8707340954fc1901a1fc645187f08fa31f443d0c8a30f413efe3bb87750a921b9a409c88b10253ef62438fbb8006211c7dcc8950efd3ede3bb877506621ba27d9cfb30871212e439884a9f6b127c2434fb3908620de45188369f631ddc3b985670e053ebe039810101c13eb608a80109f5708a47d4c0031f4f1fc4451877a9f4b01c414384a31f4707340474fa180e600427cfc5690a593e763bc877305861aaa7cdc45708dd) (ReplayFast.packedGroup 6 0x20863bc87730c8a18dc21084130d761afc1b8857710410bfe3bc87730c6e109c210841b08260d0c17f8a91041605545274ac58ef21dcc31b84270842104c088820b06d6293c0aa8a9088e31094210801d0026098c8468ab0841f2e243b9877902e225ec47686490c8a18dc21384250842104c059820f149e055c0aa81f115a62a441b58ac500ea004400e8013003e098c0858ab1126e11c4060845715992b163bc87730c7e109c20d82ff02222a340f48b67023e27a255ac7790ee61aaa557c5e10c5d2a2e10b819701fe219e3e4889d0f652086569815d15211e4e324863f01263efc32b865d0985123e3c8886682e3123c545816f82a21de43b9877715ba1da40b7817302e2293c5698a910b020ddc1ef870d11420d343c98820951729e43bc877311da40da540c8bb103929e632284270842006c00981ae891f1094210841b082640c400987790ee623b403a8011084e108432281ab0eea1ddc097812d0dd5026e2e687150e8502563ba87730ef22b7c3b486490c7e18dc21384250842123403f809b013201cc04a807714ee27a483f893709860f1416b82150bca293c27d8675091e2b5c2e787150e8a1a6c456865b0f1609b43d8803101fd123e10a81b50c02414c0ed448d8ef21dcc324863f084e109420d84c5091e01ec2468ad7021207ac83f8acd126e27a452780c1036a2d12531c7690c9218fc3ef88ad10be1d1c03f89eb8cea13324bec3810e1a065c44f87cd90fe1f32477c1790359217e1e381dc900f044c29447e98ef21dd4339c6570d3519b63bc87730fd219b433947e98ef21dcc5318ab28f6b1094210902e8f1f0ac443a47858c5e1f2444e88788d331e3c3da42b191761fa20ebc11302220ecc2e587308277008c22a40938d32195c0498c1f01261a6432b864f0f0a3ec461d40938d32195c04988ef0eea1ddc3758341151604ec00a8031023a04e43b98637084e109420d8413026609fc55a82ad2166043c098812d00fe02a41058a7910be084c4038677056225f44f58ad10b120e040cb85e30f9242dc0eb48078ef21dd43b98adf159e27a44bd85e10b0e0f1c1c082d5832e22340ee42b1842604e409987750ee619dc4be89eb15a216241c0819703661f14557879704de201c54082d507c60ac242fc7790eea1dcc5298677149d1e1634c86570c9e024c3ba87770dd60ccc18b8773186a301461d87030e0a155c1a282f7102a1e1442f851d0b4a1cc45648c3e8d33024c3ba87770ef21b9c35d869918761de43ba80930eee1b9c34c86bf0d7a1aec47786eb06822a2c562813891df1ddc3ba86510ca61b9a049c1390ef21dd43b98093085a194447688ef0d3219dc60f40939f3a024a565c5191f9a0bda55bc7770ee62ada049ca8b0276005409c80931f6e04448438ab502662fc2049c0930d762fd2049c09315961bc45fa4acb8eee1dcc210841306d60db435d8ab78ae21c0a049ca8b0c921914237809294f70664087818681272a2c09d81390eee1dd4843809314f6197c37486bb184529ee09c9087156e1524545813b210e04e40498acb0c9e00543bb87750ee6191431b84250842104c85980110222043c097857500c21c0c132836f048e09bc3998a7b182a127c60f4acb951604e43bb87750dd21aec35e8c1f158b04cc8598a7b093e3052049c13501262ade0998c1e951710ac545413b827204ec5628acb210e19143248471156d2b2e2308b06956f2adc60f4ac58276302255bc7790eea1dcc55b8677156504ce3bc87750ee604cc5628ade959316d45dd4a7b8c7e18dc2e68495185919f63bb87750d820ccc374467b821a24da09dc42d02721ddc3ba87730c92191421284210836104c23c9087159640c40878b0f0cfa19ec1a0813b1592425233dc7770eea1dcc375813d1822425433b867b156a29ea84ac7790eea1dcc56f8133156b42cc008467d8c92191423c87790eee1dcc55a867c8ce719cc5354c118cbe08ea587c4250826106c2109031021e10b4136826b0682008432f823d0022116c0bc8271048d2b2e324864508f210b43bb87750c7e18dc21384250842106c565826d0682008432f823d0dd61ba422d85490d7615dc0878011028a025c0f54acb8c92191423c87770eea1dcc5588ab5159319dc5648ae0956b192432284790eee1dcc6088b0f08c22ad4531c66f14c52b263368ab6958b19ec53d41338ef21dcc0994ab18ef21ddc3b9867d95ba29ac3398ab2826719dc33e8a7682631ddc3ba813302621baa545c553214529d60aa8b9c94cb24cc21c49d98842106c2a9834292f310f4499d09704511ee6160824283db1e4c3dc41398eee1dcc5648779158a42ec09c89d9084a1dcc3bb8ac90ef22b14210826d03da421c20d842502720ab400990b30ee601fc018877715921de4562863f084e015c02c8933015225e410c82db09fa03fc2c783810f661e343e48197023a07a24ecc139210e1dcc3bb8ac90eea2b2c3bc8ac50c7e109c2128421083629d4336866f15622994136805700a224cc85789d903d628ee03a80aa82731dcc3bb8ac90ef22b1485d87730eee2b243bc8ac5027207b63368ab0827307b403f82230ee61dd45658779158a04e401880571266086416d84fd01fe1ec43c587ff14762a2c1168a750cf20f141474a3b8ee604e402c897900ae28ec499502d8232004209cc1ed003a01fc11187770ee6)) (q (ReplayFast.packedGroup 6 0x412204ac425084209b2027c7730ef20264546889911da1ddc56e87750c8a109c21284210836104c02781ab206204b400a813f159e0ccc049858701da0dfc1bb8a6b152201641b78ab300221aec04a865d0dcd03b63b987770ef205ec56e404f81221dcc3bb877915ba19242138425009e24dc0b8810c809f1dcc3bb877915ba0504569858101322a3443b87eb0eea2b7c2f2821501221da402781e907fa0dfc1bb8a6b152205dc0ba8199149e181c317820301e203b457841e98ee61de40a08ad311321dcc3bb877915ba16040bd4177884e108432281af00621dcc3bb877915ba160443b87b10eea2b7c2f282150ed2016455984fb0c5e03f430380b320fe293a027c7790ee623b432284270842106c16c82d705a629ac53b8a85045a09c40bb81af0686013c7d6417783321ed20a0c7730ef20264546882b0eea2b7c1e3821501221ddc56e87690c92109c212817702e605e45278a9106ee0f7c20581410332043449b82d905ae29ac3da8a7682831dcc3bc877715ba19142138421035e05040b8893682831de43b988ed05b20b5c1698a6b14ee2a1402782710021026641587eb0f8e1dd43b9877915be0f1c10a80910eee2b743b48649084e10941bd809912f607a431185810b0e162c5698acf15660b440a0817702f2293c54883df0816080c0598109126e094c107414181221de43b988ed0c8a109c21081ab027a024c2a9814085a31914213842102e604bc0d542538ef21dcc322842107fe0b640758a6b0406016452781770359083e3b987790eee2b740f4858b1566160456986230f8e02644bd837b10561fac3ba8adf078e08540488769163205dc0bc8a4f15220f7c205820305b203bc535805915e107a63b987790eee2b741bd889902f71da4386417180a601543364141891a004204cc37b042a163c08f819281231dd43b9877915be1ddc56e8091151a05c44bd83810b1e01fc3b4870d11321e2c3ef8131013227a2098c2170bca047c42f40998ee61de423888ed0c7e109c20d81e9013204c400840998132024a048c7730ef2024423888ed02e225ec0bd820f02823edc81b811505fe2e720a0c7770ee60d84855409182f611c43b987770ef22b740b8897b0702163c10b807f0eea2b7c476811d02220cbc0a0801100e6094c0cb87c70f921e2c3c687df0f66217c4f480970122026453b893702720b5c27c80fe84a71de43b98649084e1094210803104da042c535803d126d05ee10787790ee60b443248ab10c8a29d423b8243048a2b14535817b149e1ddc56e817112f60e042c782170eea2b7c3b484210826197444b822304a60dbc35d87030e1a1b9c22b889b087e2b343c681390c1213cc43c8aae84a71dcc3bb877915ba05c44bd83810b1e085c4768151159224dc01e82d9032a094c3e5888f0ff92b263248427084a042c2908fcb02fe117244bc4210836225a53acac505a211c40b884210836016c0808ac9112f0d0c53a88969593197416884710ee61de447682391fce428c36987730ef223b432a4ac585a22ac43b9877908e21ddc56e817112f60e042c7807f0eea2b7c47686490c8a108420d84790062016c56283430cbe08e404f89e90bca0f1c16a8121159e1b4c32a42d5842e0b52562c7730eee1de456e817112f6163c10b8769023a25f20a0c7750ee61de456f85e50bba27a40a08ace94eb11c43b9877911da043c81b42d185a204743b987790eee2b740b8897b0b1e085c3b4842508420d044be89d9806209b244bc7730ef205ec527817112f61ddc3ba8421082619744ec86e70d760dbc53a8a9085a311c43b9877902f6293c107817112f6192431f8427084a108420d8343044609641168a7705a22a440aa8247112e2e740c1800b03d2029c160810a912f1ddc3b9905e878b1ddc3ba85450d7e1b9a168c7750ee61de456f83c502f6293c107877715ba05c44bd8381042e01fc3b4823f150a0f8c168840b10561e2c3ff828a903b22743e445218c92109c21280d5021511c62128421158905ee29087730ef223b40bd881d08e2004240ec637084e104c08a820a88e305ec7db84250842225a0bdc5210ef21dcc47684250842104c238881d06de05ec0088ac5803a225e009908d04da2ac240ec471041e18dc213841306d2082a238ca910a42083c3b9877911da11c4008801d00262072416c82d08152076212842121591486213807320fd11c631b84270826082c0a887730eee1de456e817112f60e042c7877515be1da431f84270836104c08781e913d21c342f283c7112e22643cb878b103a22b41a6874307ae1c541d98aa8841f1de43b988ed0eee11c4107807500221484527817b02fa1c245fa4821873e2aa2290c7730ef205c44bd877715ba0e042c787690a421bc63c588990e1914863ba87730ef22b7c20d820f08e223b403a80110c7e109c08781e913d20f1c2f2817112f6045c10b807f0ed218dc3ef88ad03b61d0c0da87150b9a2b5a107c4710ee61de40b8897b11da2e2403a8011041e11163bc87770eea1dcc32286370842104c32f8fb710420dac3738a9102ba2b4c29086f10aed083e0b88b890ee61de44bd820f00ea23b42388011158a0bfc22287770eea191431f842508421bac41086e90cba09942aa805b02323f240808b5e888b1dd43b987790eee25ec3248645084a10841318ab10dd62084374844508f1) (q (ReplayFast.packedGroup 6 0x191431f84270842015404a897b035604740ec87e501261e4445a8747013627aa04ac0550ee61de42098637009e0544213820b149e1dd456f877715ba191431f815702aa2b4c5488095025a2b3c28f85cd0aee1bfc399412d8702163c1e385e5042a1da409081d90de21f7a04ac04f0ee61de4209863702a2109c1058a4f02aa055c3bb8add0b1e01542d2877515be0f1c2f28215072e0264567812103b22d9c37583330fc22eac3c68fcf10ca14e202ac7730ef223b402a807d012a004204cc7730ef2104c31b804f02a2109c1058a4f0eea2b7c3bb8add0ed218fc2c7838102ae2b4c28f85cd0e2a0f1c2f2812c80ab1dcc3bc84130c6e013c0a884270416293c0d98aa903ea1dd456f83c70bca1ddc56e8769083602641d987150b8e046c08e8055159e04d40978a8d12f60dec2c7812d8e8603b637888ac80ab1dd43b9877915be0f1c2f2821501221ddc56e87690c92109c21285870e8622b445888b50f161e343c887c710ee21943f2862f0a76217c253813909162b3427b84f5126e2acc08690bf00aa00c4535897b06fe065a04ac7730ef2104c31b804f02a2109c1058a4f03662aa40fa81f3042a1ddc56e87690c8a10840968131159e161c07681ab012a25ec018812112f903b63b987770ef22b742c3804f02a21dd456f83c70bca085404887690c92109c21284210836104c08e8015021a40c4076893712f61e2c1c087c7105621dc0cb840b01ee18ba098c7730ef2104c31b8151084e082c52780910eee1dd432486450c7e04c409e8143004625ec0ab8ad30a3e17342bb86c301261ba432b84cc82631dcc3bc84130c6e0544213820b149e1ddc3ba86450c7e108420d81ab12f6055c569851f0b9a15542bb86c30762112c1a186e8825b013c0a887790ee6191431f84270842008400b8025035625ec0ab8ad3012a2b3c078c51f0aa902563b987770ef22b742138421009e054432281ab12f60e0432484250122043449b877515be0f1c10a876901da02543c58b1515ee20ac079840a813305443bc87730c8a109c210830502222a440d5809881370f1c2f287690c7e18dc32e83c5013502660aa897a809f1dd43b9877915be0f1c2f28769009e1e2c456812d0266013c3c587df01221de43b988ed0c9218fc26684c902ee01f40788fe901da0264567843f156503c610a87750ee61de456f83c70bca013c3c587df03ba04740488b1901e2108420d816f022a25ec1a18131151905de0bb87730ef2024420d842501e20ab453b863f0c9204cc264842701020a1c49b810900fa09e41608bc482ef1dcc3bc804f0f1622b43ba8adf078e17943b48746826703c404887790ee6109420d8139210e0ab453b8133010e2cda078c7790ee61dd456f83c7009e1e2c45685e50ed203c4096c6750e8d03c609680f1009e1e2c43187750ee61de456f85e5012223b43bb8add0c9218fc10784cd099210cc21f8acf0b0e14ec090897b02ee01f47f4428b80fa0042129c0790021083e027878b115a1f7c3ba87730ef22b7c1e385e50ed21d0c10787150eea1dcc3bc8adf078e179410a80910836104c0ed8fb707662084594420f8ee61de409c812d01221ddc56e8083126e42fc3348a6a825b03c400b804f0f1622b43ba87730ef22b7c1e385e5012223b43bb87690c9218fc09687470cea07a4266813902661bac1168ab083d319842294171899204cc09c412d81e2005c111804f0f1622b440c87750ee61de456f83c70bca23b43bb8add0ed204b45588171151a0dec08f8743064225ec0bb801105e21c543ba87730ef22b7c31f86370836104c1d98aa90e362b5c03e85ce82ef109c210811d0c8a05bc0d541718446013c3c588ad0ffe1dd43b9877915be0f1c2f287690836104c1168a7702e23edc3a1871500f20ecc13d41718eea1dcc3bc8adf078e02443248427084a042449b808105ae0a2a096c0f10c92109421380910ee61de43ba8adf0bca0854027878b0fbe217c3bb8add078e20641118141151a04b449b810902e208b433641718eea1dcc3bc8adf078e013c3c588ad0bca1da43a3867501e21ddc56e8819044605045468215002e024447686490c7e04cc09c8a630992198403d82390022096409a8b70825b1de43b980e7010204b453b414186f60c92096c017045a017a078c7790ee6013c3c580ed159e192421284270122043449b88ad0fbe1dd456f83c70bca1da432284210e8e19d4078811d035e25ec08f8a8d025a11e421f8139010604cc578822d007a29aa096c7730ef2109c2108645023a06bc4bd811f151a19242128091021a24dc5598ab1013208b40408a7681e31dcc3bc8649084a109c048810d126e1dd456f85e5042a18fc42f80830272133421f8ab30aa61dcc3bc8649084a109c048810d126e191421081af15ee00fc4bd40ed8ee61de43248425084e02440868937115a218c3ef877515be0f1c2f282150eee2b743b4863f0b0e1d1c33a809510be14ec0418433099a04e204ac7790ee619142138421023a048404a40998ee61de43248425084e024408689370eea2b7c1e385e5042a191421081dd15e2047401f8095835e25ea027c7750ee61de456f83c7042a02443bb8add0c92191421384250f8e0264546804f12f6163c1c08195032600c4090810d159e24dc01e803f14d62acc04a8223045a29dc040847905ae10cc21f813909f2) (ReplayFast.packedGroup 6 0x1e1a40bc827102d1f6e41387da8f7f209c3df47a9904e1ea23cfc8270f3d1f6643987d88f7b21cc3de47a790e61e9a3cec8730f39215e447885690a3223c4284809911e2022400c88f100121b644e886c90cb2274432484f915e213a017c8bb005d1f5e44587d68f77222c3dd4877912a22123d1c8950f451e6e452879a8c5f2204317487590f618ba418c8790c5d20be43b862e8f2b21d4317440b9062102a3bdc82f081500be3ca802e80071dec00147878f0e000a3bec77d000521c62158fca8403084c10040fd843203f2101c213040516e63ba85b88cd3088433445878442161a190c01f0641160621885808897087c22541e9804a07a227ac42b09e913ce21584f282ef00840bb420f8432083a09dc42b0275201e218880690d710ac83348638b3241ba419c21b210920ae1c590829053141c8344821803a3fc2086c2210219041e1108106820b0884082410b8442042a228c42b08a10426110810883cf08740f341e5843a07920f5c21d03d5124e21784928417086c105444f8856113a22ac42b08a914a621885288a4f10c4293444d8856113222dc42d08b5116621684588a5710c4295452d886214b20d7c21f035d06a610f81a88357087c0d54495885e1252389c7770e25083610d820c8ecf1dcc3b347538eea1d4a3dbc0750f6d0bbe11082ee814b0f4c052481b80fa125a40cc40b0c5e416441947ff9052102a3fec40b106a20ca3f2c4ef08b91f7e039810101551f2e08080dc8f9312dc15643c580f20f123dbc2a104f51e063c080028f6b0b0412347b380f203923d6c3971f9d1e5e7ce8be28cf701b433d47938eea1dcc7f24427884e1924212810b002604223c8c88b11511e3e04e82ac8f1b1e346138bb68f1b16d42d88bb2809f1ddc3b9804f15b619bc534478b8c7e18dc2e747698ef21dd40278ad50e322a7a37fc0710b6e1222378c7211fea14720bdc71d0e3605ea370c77502722a5c38b8a948d9f19f4064c90f0192246a33ec0c10186280233ccac1157a19e4538467b83e200b406880031f721eb2336c6cf0dc21952334c2e70211182630b85728a2306840a5447586ba0c541f5818285df1444177810a88e711cc32184748b730f543a9458b8a0e17a432645878a1e04222c0c6c7023214b20a7c3c70e8905260a78007029113d632c845089e7196422a44a78c5e1e3c101448d8432020c2f181dc88ef08541e1808103b911c60018fe10385114e35f843102261524295444b8b2e06aa222c02300210f16160827c86ff006c81b437b917621ac2ad43778d8a3ec2190c4b700ee02a217fc1210bbe0b52168c87f0f6d083e16d84fd01f505ee3bb87750ee62b84331804e82ef197c54341438bca217c0a1874682e315a40c2416f885a00642338450828722d40a0c87f0fc904fe35d8654827b1b0432a41358cba1952049c09313ce273c0e089988127024c51581b5154904ce32f8657055904c635f812f885a1952076c43f0999026621681170d7e3e7a04ac04f0eee1dcc556866f14c1024e0dd81b3149502461cf8fce809f1de43b9863f084e106c048804f03d627a202ac46700b9013e04887730ef2192421384250842106c209804f02a202540869031126e25ec02a813901062bc40c7809316290156324809100aa18fc26486750ee61ddc3bc8add084a104c20d8421009e054404a903112f60e042c7877515be0f1c2f2876901d9025602a87750ee61de456f83c70bca02443bb8add0ed2192431f8031012a2b3c098897b0b1e0e0404c8139099219d4076c0ed0e8d026610a87750ee61de456f85e5078e00c404a8acf013204cc0ed813112f61ddc56e858f070204bc08f8a8d009e054404888ed0c92109c212841b0106021c49b8a77021204d41568079002e08b400887b9088904d624c908682671f7c3c588990ee61de40188095159e04c44bd877715ba163c1c0817a825f085409741318132015402781510eea1dcc3bc8adf078e179410a80910eee2b743b486490c8a18fc21384250842106c0d5813f023a2a340ec87e10fca1e343c8881b116a05043a382230cea0ab40b8409980aa013c0a887790ee6191431f8637084e1084209820b149e06cc0da8aa915ae173c2e5872f013225ec3c981aa812b015402781510eea1dcc3bc8adf078e17943bb8add0ed2191431f8637084e108420985870262082c52781b515ae173c2e587150a261d0c458878d10ca14e408e8121012904c63b987770ef22b742c3877515be01540278151078e179410a80910c92191431f8427084204c44bd81ab023a07643f0878d10ca14ec21984c5012504c62c3821507020484097c197111a076204dc015002102560d5897a80ab11ec027815101221de43ba87730c6e109c21084130416293c02a8ad7036a180458e809512f60554548809b023e2a340978bc10e6a1cc417e906a825f1dd43b9877915be106c20987150e362aa4096c2fd0765026e3b987770ef22b741c0858f0eea2b7c1e385e5042a02443b48649084e10940ec87df0f161f1c43b81970c5e00c407a867a812b1dcc3bc84130c6e013c0a884270416293c30081b50eea2b7c1e385e5042a02443b486490c8a18fc210841b035604740ec87dd0fca024c3cb879110e222d42dc87470e2a1c6c33a8aa9099a0ecc32e867c80ab013c0a887750ee61de456f83c70bca085404887690c92)))) (q (q (ReplayFast.packedGroup 6 0x18fc3b484c304ca438c22487150ef21dcc35586e103ae09bc02741d78c9e194433c807500221e5c22d87790ee61aac354908f04f6299c0eb8521014d1e2e0898ff68dc3423c3c541398eea04e456087190dc119e633c87938c7e1dcc3ba864f0e62423c31b85cb0e660e5c2d287790d560abc35484cf0842104c7ce82c90f2605ec5d38b4b041a0db43e98847171119e684787690c9218fc26487790eee18dc2e78b250cf22eec61f85b7157e198c55e4679964a18fc31b908f0b9e1da432484c9163a2cdc33c908f0ed2192431f84c9164a04e43bc87770eea1c5c5618663158d2c7658e863f0c6e423c2e787790ee61aac118826f009e2cde7ce8bf8963b2c9431f8637211e173c20d81eb0ed2192426487790ee61aac212842108260ab459b8679163a2f545e08b3d050e0b244d1820d036a27da58ec7690836109415681390eea16dc38b8ba314e60a1c58e46798ef21dd433c4b378ed2106c21282ad164a18fc31b908f0b9e07ac32484c90ef21dcc3558b37177630fc2db8a7113aa02041648109125d2c9659284a30ed23e745f84b259f3a2c92873c35f03051f7e00987dea1cb16cc28d50e3a11e1da4324863f0882130a870c7fb21bf01c42444b7196e210ea86ec81305ed3f463288fd0812316d404850db90ee1a023e9c06d005a1f4a86cca21142205744a450d78e2e28aa86ac06d16cd434e03e827aa10f01f413e4ad980ee12dc2494a6380e2298a55ac299003a08e2555c6c30aed2a9e00b825904711fa615084c48ed31da43db908f21a21e5c21686490c7e421c2628659027d1da655a826f0fd105ee3cb83770c7e18dc2e540958cae1952027c769012a05ec0274a678c7e106c20983b3022241d252fc11f05a91da63bc87770eea1da40bd8717154e2aac3378a5e8ed31dd43b48ad90cde299c38c8a5c95b31ddc3ba8ad90e322a82868cf9d17e9433e41b843a917f22fc359508fa11e13843cb50cd8cae432e2178654a193205417d50c79f92145a826c2a12099112e08c852c83af1dd43b9863f0c6e108420d8413002201840b981d70895431632d8654a187426c41750c1893214bc456499980ce266245fc235117d42fe12c8242a17b01dc25d8492a1770e2438950b78be60f340f550b38bce173a857c0db215542b60128450a1570fd410641af80b20e440d74b51969e2d4432650a381ca037c84ec2e102192a161578a84a12f023c84ac7a9109942160888deaa1071d0c84d9064a103127c21e84870a5e1694295507f868a0912837c1cd011e41ae3d1877ea0d3095c1a78244a0cf00b44f4505f8f021f5c0e2505987a20b742145057805227a2599cb33166210a25dbcbb7176a10a280dc2cd2035414e320864b043a088426180a8a09315cc0c24fcd8946127c67b4b9d9f9a20ec3fd8485099e2e7422e4ab18d960cac55850458332052a821c50308b140c6822875a954b118455250278ff6121a7fdc239047a3fc61c5826a9fd30cc41884fe795ba2a4219bc33718213f962d2851a9fc3142c3344fcd886a117c22d8b9d8aae2e727e5c5191f93117c7e0c55708b53efe24c84549f73046418a4fb7a08609027d8c3850ec60dba7d6c02b0efd3e7e24f843c987700ac4f4c77f16ce1fec4f44c3585f630b64098780816302c400280ac980b1374578444f8d9214ac294844f0b863012613c11906252c6622c8b1908b5308e233845a983f1694295852f182b2b7421e45438226150c2954c09887227a64f48484978b2f142954c058b2615ea5f1c5450a522f16003845497671b242964bab906e10e25cec51910b621643fd8837090a27a421a4b7188be11625b3cadd08712d7e0148d62968b1224594d00f0a352c66275857694c316cc5304b15951a090a587c7a910812c1e22e845b099e117c57bcfb309092bc6231845895c31fbc20548258fde209256fc01500c12b7641b800295b716942434ad78e7619fa56ac10100bd2b4e1a28ad184920912567c18f005605ae0b587c30f012b36014878295931e0c40a82f6958b1e1c426848495671cec3414ab1874e0c4a557c38506dd22a633088a886770cec11e4aad8e461952554c25706dd095615d825504852a9624f8438952f140c17686b89523127c29a843c951b09241134a8784a2089a542c345048d29de4458a75891229ae2ab8a69899e1172531c5b308b2116c267855714c31224807888a949f00ac3c149eb89de11624bec31d12f927a622f84cf08b1279e35e874b0e6d273e29a88a4933300a4074877f0f4602324bec2f712f73f04115493788561af409a491b862e09fc11e48ed885a227245dc87d118122be3308454915b198401284549153009411e48a58a323f7421e489d8d7a3fba44dc4a30909225e17d8895902e2132447c3170455222e2d9851c910b1acc11a88749103154c32e813a90ff17a42e6487b842a42020a1c215028521e610a8ffa85ff162417f4475822a11d2288c0150a21053e3b6814e90e71dbc84e485f842a217a41ac38b204d209e1c2905683b708540ed41d9842a07620eec21503b91d6e3b5875a8eaf1dac3ab40f9843203e2386c76f0e191d063b6874081ff086407f40fb843203ea0cbc217032d064e10b8192832b085c0ca47438eda1d0a3a3c76d0e8d1cfe3b6873e8e8b1db43a246b38ee21aca402c83510091f9e41a87e68fdf21fc3f74787904e) (ReplayFast.packedGroup 6 0x7c0118b1315de457447e8987127e063c01e8b17133a060c131823f22c303748b289aaa2bb006400f8aef22ba09248b0515d8032007c5778023162600940038005083e088410d84190846087c8ae818f023e2c5c0c19163068624745038a5504c608fc06e8a7d22cb02fc5885163800e007c5fa515d8032007c5778023004a001c20f821b0846087c4ab894b22c6098c5f58b17005601243cd915d0ef9458600f84110846107c20c8025163e008c003825122c1458e58984110846107c20c8b1f043e0d0c593831d12c14586589841f0832087c4ab818f023e2fd41a18a54a2bf2f6c00f8b22a2bb06c458d515b85fa0d0a8acc4611609035628280d4a2af0e2c1c18244a2ab16d428e4867801a0bac16f80e08afb0e042c7819510ce03f22bcc57d0c6615e28a9c64b0c8e11ba8a8c431085a164c2b9514f885610b431a863308dd41e61c29078a29b0e04386514b8052320a8a4c5b50a35451e2cc859108b50a9e2e885cf0c1e159422e42a385460a9c21451458a323f7421d504380f6138c2494b219642410c35c514388b211742c98478a2831d24399513f89d2124a89ec365048d44ee3df8840a2730e1c122513788f2116a89ac3f90c3e0832899c5eb0ea544a614c9128a263140c352827905220a6c35c512f8536196c34e512d871210a2895c65f027d44a613c827b0fa62ad206ac2e101aa0422893c29905361332892c6110e5a1d9a891c3f707da421a890c3ef07ce421a88fc6bd0e714476012866100fa440411e823904f60f24884511b8c3644661f98766a22f01f4457c8af0995445635491138d5e42b617186b8915f009433088af092a42b42cc860f0bce140432651118996206c887c45908ba162e306858aa20b128421c50fd8c3242aa55ac01d05322ad487e910504792d162d88b44a21b430c3a1510b855e09e2883c27b04f208e411e91010792441a882c3c9220944268698279220f0fa4882c2df0851440e41c843aa20308f41c58238a1ff118421c50fd8532007455a838b047943ee2c8857aa1f3186410650f78fb6213287ac0e9008d43be00b825921dd43ce3cf8046a1e317bc32650ef84720f4411d44cb80fa124a263c4cb0c7a131a3cfc79f10811f2625a87c8a1db0e440c150eb831e0122846c5b1211943a630786150a59439e03c82c120b341641e250e384fa0f2c13c50d1856a0bb4121508f858609e22c5c5930b1542362449073a01e147237ad0bb0dea0252836c3a904f5414641d87fb212528ee121905104f902b615087b7015a28ec1e6801b20e9417603e908720b3090c828c27907ce40961c28f9ca02709f47ce82789fef0b0c7fb909f07e208327fbc61d0c3e1aba7cec2e5079610a261fc45709e12fe65c28af917ab088410f8bd497eb2c8c5f58b1697ab005c5ea4bf1839a2bd25f5c21b043e439a5eac25900b52f06110821b17452eee010821d043e04448094ba7971210f25d1c2c101b92e5624c843c96b72d6c5a6806d17512e267ee851a96b70b245a5c2210436037259ec21d043e04440a34b378d9a14a2592c591163b18543264add8ebe1c0a54bc6ab0d5e2a5c1214ac78b8e1252561c6cb06252b061f5861304151e3e173878e957f1b2c1884abd80e6040400987df01520f4c83a4ab78b2a1c4a54ac1170ad61b142944a79a0a20a3252cc61714b1299e07181818c3206041f8820a94b30fcc380876693f312d424949f58b2616840c349ed8caa1a2435c493383be006c0a2488d8ae21172423c88d032521163688654906b0b0c82647d380ea09e41f4827a8f2f17a42f7852a81a300b43d587c101a229ac0b6404f809e41622c5c04f0b151e4e027905c8f1b013c8364779809e20d23bbc04f20e51936027864c8853013c2144775852a09e23b9c04f04f2090c1238295070a10a23b4cadd08751b863c482268cf3169440d464982722922322c1b5139918fe499843a8c6f0f943ad45c98f86059a290c6c90ca9145e45c875a8893275451c81b31529109e4bf89f9037627d2212c10100b91086365812e809f1e5c21690d1009e04fa20dca6b0a2d104e4f68a5902ae25521bbc83f0875075e361812e82f715c41b64139954606cc4f2404fa11e013c7ce8bea819f15a4296404f809e3e743c98bf8809f19e403a908f0c9218fc38a804f204a007414c844904f5013e2908f9d0f2e19e432787770eea191431f84210836104c0678007003629e409c8ab7009e0db41a181870ad21554375404f8ef21dcc35582c9019e109c33c801b000e075c327817b062a013c189417b8c7e106c13790750161013e3cb8139084a3e742108679019e004c1318715211e18fc31b82fd211a116c2b485c9009d04e62128f9d084219e4067801304c6006c29087730f2e423c32787770eea191431f841321a21c141bb817b06d6155437582fd009d033e7ce864f0eee1dcc067870317e9033e7ce8bf50c9e3e74328867900ea00443b987790f2e155c38a86e103ae112429086ab0592423c3bb863f0842106c209870506ee2adc1b5878d022204e483a80a901ce033c3b486490c8a18fc31b8b5b093e2d42067c7790ee61aac15786a9099e01bc244884510921eac7e980cf0a3a00b45ca45218e2a075c33c801f08923e74212842104ca1c54370804e889319e403a87790ee61aac328826f015e299c00841d79f3a10942108649211e)) (q (ReplayFast.packedGroup 6 0x1efc0948317063a418c5d440b7843e086c4a5821d127e004c00d801d000e001411080b7017625940d98afb1742056401a802b0172255c5d28b83168624740c140bb800e007400d8013016e087c10d894b043a24fc05d896d036a2e840ac80050442086c05c8ba517462d0a0acc3770006049486740bb816e087c10d894b043a24fc0ac80bb024a25a4078896b0f62255c3b48161006a2be23d8c41f084609b205dc41f0832108c10f896106860bf405d826d048a2e1a05dc21f12c6086c4a5815f00061e643f880bb04920ddc1228bc286ef000c3f88221043a2d9c115849902d709fc05840bb809208a457e40b7960602dc05d8159171a00ac0018799009209245ed8245068a2b3c2ab845b180d056610f821d127e107c10d8419030a060c0788969024a456c4b040bb843e086c4a5821d127e25940d98bac816f087c10d894b043a24fc4b681b5175900be01c8013003600748ae8007000a02dc0178b030066063c5c680bb17b62fac0ac831d17f5056610f821b03060d145f58ac917f502ee003821f043600bc8ae803900262c0c0c78b8d030600f4002801d003602dc3238639083e088420c864b0c82457c5f58bfb06860c745038a55016a08fc06e8b50805f00140038039003a006c00980b702d600f405d811f02b200bc1bb880f15fd00be003821b007a00e40098af90036007420f8419005e02e45038aff17d60d0a017c03d05b203e401787ae82b300e40028007003a006c00980b70176047c090843b10821e2411583c302d60b6401e915d083e086c20c8aff101e0ddc0a98159005a056c5168a07142603e451786e506860bf43d880f11466286484d8a310bca1c6c3a1480f8442086c407806d15f502ee00280070072007400d801302d600f405b80bb1362245c57f49b197d62bfa05dc41f043a106405d8b00922f087410d898704422be40a98377016a203e5d18af286ef088410e878700062d9c42087f1093210ec058812304fe08aa0b5c0b7083e086c10e8423043e45d48b48987133a098c0b5823f030626e40aa8af90066000c05a87b5168108ce360831082d7087410d8987016e107c110841901ba26ac05f8af3031e2d045f58b4d01770d0c18e89b0816f107c110821b043a108c10f8afd031e00f45c28183016e261c4ce8263047e037405d89aa816f087c10d8afd031e2e140c1803d083e0884211811f016e29545038263047e037453e80bb817e2d1a05bc21f0436060c20f841908460d0c5f582fd04c6296c4f781b3174100e68ae841f0442086c10e841908461044595816b0072242c4c38b3913de02dc08f9175140e08cc58f40b78442086c01c890b043a261c59189d9142605ac59c89ef047e27f400280dd162202ec05b915d1656107c20c842308222c4c0108b1f043a087c3c38003108245ba01cc16b000e0014110821b043e0ddc0a98b170306245c591880f16260054577802900722c4448a891d847e0372407c00702d60ddc0a98b17043a088448b88fd16462fac593821f0436060c1a2880f05f6205441f915d1656048421d4917800e087c10d816b06ee054c58b8183000a088405c803316222bbc06e916500c5203e003821f043605ac1bb8153162e060c110821d15a223f48b08b3922ca26721bbc16b22ba2cac20f8221043a10642118411101e0ddc56888fd22ce2c6c59c8aef037a005c5fa800286ef203c0b5915d1656088410e891711fa24844ec8121023e247c48e82fd164e440c1bb8814922f245c5914bf5a2d22c7a48bc16b1672203c8ae8b2b083e088420c84230822087c48b8aef17aa018c58f917522c208fc8b14917901e05ac8b389d922d645dc40a480f82d64574595800716260054577916716462764568880f1672245c5fa8b2722e630d248bc4110846107c20c8021163e0054577821d043e45cc52787870ff221048b6480f96260054577916713b20084110891f1242245c48e880f05fa2c9a407c4110846107c20c8b1f05ea203c3cd8251008d245e00a8aef164645745958021043a087c18b81490a5e245c879843a922f1044211841f08322c7c1108249048608941378916a2d7001c0c7910317ea2c9a8b4c8370fe210ec0918228a207047c17a4b398442087c124803d00c62bba0b5c2210436087410f88f7127e252c59189d922d2258c4af823f00c6255c577803516720da458b816b0aae116c596416ba2e605aa568c1b31635276659180070436087c1a28183162e056456889d882b3086c10f815f02b2252a4ecc007043e086c1a28183162e45c4591915d1656276412c802104662bbc589818f009225843cd812522052766003821f04360d140c18b1716464574595841f044210642118411163e27645778015162645d447b894b22d6058c4b580f112d2049411487f922ef1e0c8b9c0b522e62c428bac121023e18fa4ecc423083e001c10f821b068a060c58b89d922e145ce0028bc0a2e3086c10f89ef02aa255a8b7c7f122db10ec114852f062e05228b4c0050442086c8b440f18c8e1904078516b843e086c4a5896d036a2c6a52bc221043e295c4b1803d123d45a615780bf01ba2c428b3c221043a087c47e893f007a26748b0916322cb08fc5915163843e087449f821b130e001c0c189b902aa2c5a8b0c21d0436261c11088fd000a45828aec007000a107c110821b043a108c10f80250032) (q (ReplayFast.packedGroup 6 0x155c8a249efa1c2216a4ecc3a520f60c4a4dcc96f226d26c6306857493571864105499d85ce04324c3c06d0f0d152e2a5854f0c9925ee25a849492e70b2413e497180e229824b7c45b0a0211724b6c3d1068525ae35d809492d31b0c39c4965a2aa16d481d4963892a13fc24b49618d7a1d2439b495f8f021eec409812b03760be24adc84d0911252e297814c925b14d421d883d1fa62452495c3310d821bba162c01704a50ade16282b7085124a618983830629249e18e89218456247e17c827f123b0e5c13d491987ce08f48128c10922f1194830479789fe1b243cb86c917662c9429549158a6a146a0f4c42b03d1242e0098fa091fb146c7fa871e91ef27e43078494904b1af404a43a386a60ca41874201875e448c88f415987b60e8c4128200818b190431c80c50a2605642e54865800e02a242fc3971fad211e14382269073088410e801d0151203e20f84190846104458f8067168d05660ac84e902b2203c411c4e116a5203e0ac806d0fdb13845d7417b883e086c208821f030605ec0c247698fda019c3b447ed962201a45a141598442086c03280df00ca124c407806d174a192c211815909261ec416187ec901f192c2118b490f620b0c35c87ed8d1e09e23f5c45f08b22cb23f1c05d002e09923f0c39705f11f76320864b0c72191c5a8807f002611e4579846100011ec616186ac874304f41b7416b8aae0612062c06502d6031412583a0818b03140348067168503160628b110ed301b458d46298442086c06f43a1818a088410d8065175e01b40348b1117462c8a1bbc22104360b2427480e28497088410d819189c6037a062c16b085e01940c88013074240b40b583a10b8e019410e82210322004c053827f018a208410f8b5b049601b45a38b61073e05c418b831d167e044c0a2424b80ca087411081910026029c13f8821043e2e8412582270492016a125c24b044208740328191002602a424c821f06ed0e860628b5700da2ed21bbc7f9107e10e4158c45f00b906460b5819109c2088410e83210c8e192c23c8458849703140b58221043a0c8432386390c9619045a8806d175906460628b5300da2eba0b8c97b05f105ae062816b00e201bc5a1416b818a2d540368bb082b30b0c078c6b90d5903161108065043602ee16480dc816f0c7417c40ad8436087c08b81708073191c31c864b0c822d4429a8b568003088410d821d043e001c8ae8039003a006c009800111fa23dc48580ad0242249c05d80f1125606d45d68afb016e2e8205dc2210436242c10f88f7043a23f40c2892902ae2e1457c8b8d016f09448ba40ad8442086c000821f11ee087447e80390026006c00e915d000e107c20c842308222bd45738b7516d602b406280f10176249c5b185df0b12060c0ac819116ca088410d890b043e23dc10e88fd042210440d881b3124205ac496860b040600a405b837706fa092c1df819303b7207441641918fd61fb47fc881d03ba10040c9416b8e0244920acc3fb07fa211c0ee40c58442086c485821d11fa24ac0da8b648177107c01c801b08321044211801d16d6004c57a8005000245745ba80c5203e092c110821b1216087c47b81530322001c0568ae7043a23f410880f1124e177c05d8377077e07740a0840b03fa0ac205dc21d043600e400d82210002242c05d88fc818b088410d890b043e23dc0aa891f02a6106420f842308222dac48a80b704c608fc06e8919018a2cfa056c2210436242c10f88f7030a24a40ab8b62800300140038039003a006c0098001015a056457a803d083e086c10e8423043e261c4ce826302d608fc0c189b902aa2d8a0b5c21d0436261c11080dd03b626aa0acc0390036004c0008af5015a00f40198419083e0074211841116d645745ba8005043605644f78263016e088410d816b05632e8c59f416b80da2d920accb750832107c211841116d602dc05dc1b116c902de110821d00062d9c3f8849902d6089a056c03900364574000801315ea001c10d821d043e24fc4a580bb036206d44b680b70bbe02b205bcb750436087c4b4843b01e221040c2878700562d8a056c0010176087c10d894b043a24fc0da81b312ca25b40568727016e25c445a814110bd02b601c801b000245745ba821f043a24fc10d894b017606d44b681b1036625940ac80050562106431c82210c82173428980ad0ea625c442f87e10fc6219434c85390c5209bc058895b09320b5c5b380b901f50ac610f821b1296088406e895f03b702fc59f40ad8442190425d80ac82b3087c4b6821b1296087449f86390c82173c38a872d0e4e25cc4b8860b07ca217c28b87dc817700e400d800116c902de38a872712e200be1e38742800300e48ae821b043a087c017893f129602dc0d88bad043e086c017894b043a24fc8ae8039016e06c400e8ba1043e086c017894b043a24fc8ae8039016e06c40098afb043e086c017894b043a24fc8ae8039016e06c405a80010176056421d88390f36094402441598442001410d821f005e252c10e893f22ba00e405b81b1016a2d0c06e80df0bbe05640ed83c304de256a0acc21f0fc61a6410786a512dd02ee10f821b1296087449f803900360074003841f083225941ed83b9017614bc2ef81250a6a076c4b08bb50fba1afc1a18b370562208c178831504020e84305871514b225ca05dc43b1082) (ReplayFast.packedGroup 6 0x1d5c54441fb843e259c11089250436288c0fb81f307c60f7c2be8a7f151e00c401e907914b9064e0fd84fd05b6206420581d103aa0b443e6820f03e2064a0fdc2db03f607e40fa840b05a21f345fa41b7864a038c10f8967043a0884492821b1446156438681b706ea0de45478a8915a21cf454f809309fa182c10f8967043a271c10d8a2304221b7c36c8a9b0272177c2c4910c864b038c32584230ee222ea0dbc0e311861c340db8221124a1564568832509fa2a7a461c21b144608741f283df01261cf4547470d843a038c4e3821b14460efc1e38a890db204e2192c21f12ce08744e3821b1446084420590650f9a426c1928a9b0bbe1624090881903ea064a315c7cd05a216343ff43258dae04e42f28742836f088449282db15a22a7a071c5590442086c108821d15c20c940d983b9121e038c311862b0b12160c2c78a3f1486291c0c8837d0126181c33781b70ff919be10d83790dbe282a303c8c30eb50df6323841f0dee1c4a0c8c21b043a0f5c1ee8a150e7a024a071c21b064a06cc110890f07722b842ac8211043a06444f9803d05b20df4303809301c629143b884fd03b60f5c50a873d0cde291a0edc37d05b200f420581db05a21c32071c2210436243c10886a10d4628f40718a0109ee19f41ec8ae5159d181e570837d0442086c0d9890f05b200f41dc82110ed60f740ed87fd0816073446182d101fe18943ad419184360c940d98221121e2b842ac8211043a181c0c883fd06ea0e041bc8a15148e282c5688a4509fa1cf4049886f0df6290c302875b118221f436c8b2490df191c20f87128e7b191c20f86f90e25064619281b30436235c10e819107b20f5c1ee8a01142a024c11f86a3148a132439e88318c72107c208876706da1b2c39b473d84361be43318a46899308fc20f84190c82108c39e875283230c940d982210436243c0c881b785b613220c8c3250366086c0c88a0b15c2088448782110c0e0ee4416881d08160b443ff81410ffa21a445b81b710621b9451f85df10d9064610883250366181c1dc882d103a2b8408f8191032d21b60908197091a14ec0198b6690630c941dc81b30ab2086c592874314911ffe01f84fb0ebb065c386c1cd01fd181e10d877109932b44522419184360c940d9864b084606443b886b914890646192821b03662b84110890f007e28c4018811f062e0ee43238211043a192c2058141091a11240c89023147d06462468221043608743258641043e14bc2ef814908ee077403f899909922cfc03d819116ed0c96570841f0442086c108821d0846087c4c8890307b6181c4f2870d0db21b5c4da814913ba0ed41bc81230b122b9c0ed899f15a2278416d882d103a40ac0cb83250062088c13641db807a0b640ed81968e1b087438647578dc6195239ec89d04c9181e10e86070e1b278c10e84230c961ae433189e08de71efc7e1460787761db410d821d13220f6c110890315c21564108864b0846181c04986b913c20b6c3ab88bd1186426c3fe874306f217744da86df13b9181e39d86390822181c3b386bd0e6d181e10d821d13222b842ac821f0df21bdc4dd818902aa1d7c5cf45598c72086c10e8411043e1c543ae87670e1a1bcc37c86f703121564303839f15c21ffc0d988d313be26ec0b1873c8fff086c10f818911ae2854521815d0e7b2e2c18786dd0ca9181e10d821f0c82106438a87530442084410e864b0846288c4928aa3138e259c54e8a8f0eda17941e385830c0e0dd41ef86b9153e0b6c27e88188ab31c5432084190ea6086c108821f0b5216d42d78b51127a19143b6873d036a252486c8a210b0620c443685588e7b1db410d821f03120884108821d130a23ec4db89c502aa0dd41ef85830ab22e5c4378feb0e7a1f3c3ff879501ee06525a8c21b043a2eca386c75d0c82106438a8753043608745a8870d176707040dd871b132d1c36110821d13961c344a481b511f613f427b89c90d422702386c93d0b1e0e0432084190e2a1d4c322876d0b5e16a4108870c943b088410d890905b628924e5c21b043a289c0da89ca8c8b086c10e86449293088410d890909fa13dc51286a1143924f610d821d043e24f40da89488e1b21f444f870c96a31c5432084190ea6088410d82110c96108c10f86b917662d4451189251546259c5508a9f0eda2ce61e383810b1e0b6c59c81ed0f9e1ff40fb81f317eb083c0e6819296a3088410d821107320e7457081b3148e29244878b5114892ece1108211043a087c4e389e513c6240c4a189e107320e745a8c76d0702163c16d87fd167322843864b2d93c606cc5234b25836617945244ae18436087410f894f0366250a3aec64108321c543a98221043608743258423012629f453089250eba0b6c45d475d843a271c32084190e2a1d4c55185e5078e086c511860b07ca1dac108875d208d22ee35c8a9e8ebb086c511860b07ca087c4b38221124a1dac323841f04220dd41c08379151e2a845448ad1153e13f438986df0df62a6c3ae8a9d0afe22ea568c64b08461ae2567c0fd0d321dea564c15506ea2b841014a7d8436087438e87190c91298610d821d0e2e19163228a2894b7088410e841908460ab403a801f015129565d88b1b09462ee2519c38306e128be00585c7158e149c2f78a2da28e1932509c1250879279e2f489e6940f116422e845f13fb))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffe10d821d13c206cc522475d827e21ba3abc639082225ac3b3471783ee1c5c550464983ee086c10e86488e870a6c13b471784360874596470d83ee086c10e8a8f142206d44db46918436087c00381848cef11bc02e46378d222ab22c0c6a70e6913563af896883ef2ef40fb84d48ab3088410d8a3d126a02fc54144d5805e09f4006896a894f1b142b3852c87c713a424b43e185b61aca1e0c2db09fa2212144c4310ca9083e03b84bb092905660c18b8281c703745a1402f87820f8410e802f041e04e411084190c8209fc0588b1b07c602044ea89bf01c61c5438d875313ad038e07183e1043a00bc1078139044209fc0588b1b07c602044ea8601137e2ee41448bbf02b2447c06082770d4e274a1f1c02f07c208841078139124624bc1f182210832190438a871b0ea624c21f1c21d005e083c09c83e10442231c5dc827f01622c6c14384a717410f061e0821d005e2ee41078bb10272038c11083e31742208458d806b09aa2efc39b873b0d06221c3d3884b090a02342678221043603045a1807901bd135601783e1041e04e45d8841f0832108c20884d5086223942d88bb689ab00bc1f18ba107823fba253c89d177d0f8e11183e1078200bc107813907c61cdc5df84a7175a296c5388a730e3629b2253c02f1772083c09c84a70d0213543fc883f0cca10e226ac22704922e94264c2c30485129e110821f110e222441f87890872089c22f824900c6118457d43e387c208740178bb9041e2ec409c82210832190410f873b0ea61a0c4438889107e1e2449b8bad1f3e10e4113822b0a5e117c124831700c6052457d8b650082284c47f43e18c82083c32584c30cba10ac32a83c18d7600bc5de439ba0e6121a192c27f04f5083e843802f03ef0b0c5d2413997622ee4110821d0932295424f80b11042296c5d640e383ee038c09c41f7a23e04e20ecc1d90e361c6452541d9a1ae288a09cc21b005e2efc5dc813903ee19dc31c864b0c8210440ec83251446235450d89fb0e2e083c51543258c72086c325864108221c6c38c88d714722804525820f8ece1a9c35d86550cba206c26141d9843600bc5df8bb9027207dc33b86390c96190420882af041e1c6c38c88d714720764525420f855e086c0178bbf177204e40fb86770c72192c32084111446235450d8717145607663b386bb0caa197484384c28273086c0178bbf0c8210643a981f702722ba431c841f084610445248a290bb61c741dc8a530ece083c0ec83d907ae0e6c5018a1717521a9c380858110362edc2d88bb083b3086c110891105b6087c4a98211081605040ec8121023e290450786df0cc62942107c21f0436254c1ba8381142e1cf452841f78846192c10d8641083207dc3a9802f177e1ae45128a450e3629320fbc139005e07dc32584230d72086c52688d9043e254410e81f30cda28340a4811f16c907ee039862883ef1cec39a80e3805e038a09cc21d043600bc09c8997043a086c466821f127207cc3368983131a05240918b648273086c10e8991130a00bc39d871b177e1cd4071c75f177900be10d821d083219042ac80e3005e07040dd813903ee024c88f83dd0ea61d6c4cb88bd0bb20eec10741f781c600bc0e081bb03ee04e410e8221043623e4568899309fa1dc42ac8211083219040fd875f0ea6265c2ec83bb2219083e84d874283f7087410d8647083e1c4c331899483ef087410d821f1272160c2c7898f06fa26520f9c6e3108904e601780e3038206ec10d821d0bfe024c2fd898f06fa26545688663132500be32584230d72086c09c80e3005e272c3318a2481db1f3c0f6875c805f07cc10d813901c608740fb80ed005e17ec2ff8a2106fa024a0f9c21b0272192c211877103e503b610d8139043a2614071893d0c8e107c2c485830b1a287c5108a1906fa024c5688a1d01da1c4c36f86fb0dae281450886450782047c1bc83e110f103b610d8221121208744c2864b0c8201fc04180ed143507de10d82211212192c21184fd03e500be071821b043a04e44c285db0422192c211887d105e18bc45a8ff9209e07b43e7802f03e71ae4512402f81c6086c10e8139130a06e42ed8221121224f42ac82db04360884484821d130a00bc51486d70db2287c5028379077e1ffc43641398442087407181b511f62b444e484fd043607cc049876b0272180449e855904221064320875b1182447c3a986450bb221f42c789cb117a426c4608211043a17643a1887d078216244d786df138507ce10e80e3036a192c21181f30d7227220f9c139043a038c0da893d0ab2191c20f821b043e07cc0fb89cb0e7a0df44db818902aa2e7c3af871283ef088410e81b511f626a405f84fd05b61dc4300893d0422163c0fb887d10160aca0f9c13901c6088410e81b511f613f43b88601127a084435389c1018207dc0f989cb0e7a0df44db89c502aa160c25341f38b1e07ca0fbc21d119e17642ea89cd0cda270a0f9c221043a23ec27e877104221e5442a84d48273088410e80e3036a23ec467893d0ab2086c1ff83e503ee07cc1f183df012626a44db86a30e7a27244e584fd0afa00f44cd84c9047e2fdc3af883081c7038c3258423027222ea0dbc60b0c6d04e610f80e312ce06dc550858f07020c94470821d138e0884492821b1446084420c864105b613f459c81390ea61af40fd8193077e) (ReplayFast.packedGroup 6 0x84407e82d1029e06dc38b81930db225844da8aed076a102a0dbc21d044203e448180ff01fa0b4407d89c7043626441ed821f128600bc3238639083e0844208876f070215f4205815102aa055c1db83b51376277c4d289b506de15dc34983010511053e10e822101f2240c07f80fd0f5e22e416889c7043626441ed821f128607dc0a787170afa05540ab81f51376277c3ad87010125053e07d821d01f2271c10d899107b608440c981b708160ed40a741b7843a03e44e388d303ee00bc10d87710ed62bb43ff80930e461a1432a4193843e087407c894306f2053e36c89b481f703fc10e80f9138e07dc10d8991037a0f6c11089030c92053c31085e10bba11244ee819101f6024c39a8193036e03f428b87ae836f087c10e89430442240c01f803313a22d9c0d9c43f182d064e07c821d0436264411089030182276c05f89ad03ee03ec049819101fe271c01786750d4a06dc45f87fe81f7087410d80f91322088448180fb13b6064c05f86a71359064e07c821d01f6276c324814f0bba277410d81f70bc2112431089c707761db407f899107b6087c4a182211206084456489bb0e7a1c5c1c0877b08161a643f780fd040600c401f815713a2277c22b886281f7087407c8649029e17744ee821b03ee17842248621138e0eec3b680ff13220f6c10f89430442240c10880c1159226ec39e871707021dec34c885701fa03ec01f807f13a220a423d84d2829f19240a781918e2a18e4208821b043a07dc32480f9138e1c64049876711a625ac017414f843a03e44e383bb0eda086c4c883db043e250c0fb802f0cea08443a288ab116e22e43fe8375070226ec38b873d0126182c3ad40ff843a03e44e3821b13220f6c10f89430442240c46981f7005e19d432382110c5a189c27c84fd09ee11243ff89db0d1e1a2c32489a701fe1d1445b87fd06ea0e044dd86f50e2d03fe0fb821b043a1c64350809281f307dc01786750442086c0c98ae10366243c0e981d503a20ff41ce83d903221c5c2c780ff0c922c940a788b1116622dc40e869903b2065c0768195039a13dc33d80f883b307dc0c981b3043608844878ae103a607540e883d914020f5c0ec8a1481ff07dc0c98ae10366074c0ea81d103221c5c2c7821b043a0f7404983d914020f5c50a8221121e0ee4017867504221a8c3ff84fd01fe109c34b8a390106178c0ed889105a2214c43e80fb095613443538a3c83b7088410d890f09fa0f8207fc4fd01020a3440182d101fe0766018803d20f227ca0eac221043607dc0c981b3121e00bc10e87710eda1ffc524868b0d1a28e4058808315c5074e110821b03ee064c0d9890f05a60b6c50087ff0d46088410d81f7032606cc48782db0ffe00bc10e82d7084e1a3c51c80830d1a192439a81d90f6e2cea0e8c21b03ee064c0d983b915c2084410e81d10c46160c2c4858f148628fc38b837d0cde024c3fe86070dae29f20e8c21b03ee064c0d98ae1005e19d410e81d106ea0e041bc8a150e2e282c39e80930db219245928a7d029e22ac45c875b0c0a290c37d886e83a3088410d81f7032606cc48783b915c2191c108821d0c961dec3fe9065081620044288235116e3fe43e6862b1462074c0ed81d5051e20642f181d10bbe11240cb884f147d0a3e0fb81930366086c110890f077200bc33a86210d661ffc14786490e8a076435086a30cfa28f2147c221043607dc0c981b3121e0ee4570802f0cea0874346868b084e28e4040828f08ee45d425641d58422064c1dc906503a61dec11a86990442086c0fb81b3121e00bc33a821d01f60204041842708921a3c1f087fe83a7088410d81f7032606cc48783b9005e19d410e84f909fa11243ff868f084e020453c419383ee00bc110821b0422087410f88e11446259c49281d3080e1b7c38b876f0b1e195c4b0882f01260f940c98a9f03aa2a643528a7f05a602fc3bd88090565075610881f70436288c1108925043e259c36f87170ede163c20381d3043a00bc32b88e112c220bc04983e503262a7c305867509ee03040ea82d714de1a3432485e510fa22d43a341d58ef6206434c81d501f51b7e017865711c21d72203c1d30442249410f89670436288c0fb802f0cea084410e840706ea0e041bc870d0e2e2a2439e80930c161b6436f8649153617942c481210e8e050c45a8081010621f4537844909fa1a3c54f484f8062408a0e9c1f7005e100420183c303a60efc0e783c714de2a24551868d153e213c110892509fa087c4b38a8b0b12163c54d86df0e2d213e5378a890442249410f8967083e108c018803d205e2972422c74709f2430a418c21d0442240c4e381f7005e0b5c16d89a50d1a1ffa417c639082204fc3b347418d16298239fc4f9010620bc42784aa81eb07dc3a0893d005e258433a82210436084410e821f119e23ec4c287570c02024c3b5873f0dae1b640a489c3135e17542c4837902462e042db85b516f214e41078869209e2c4c3e7882f01ea065a39fc21b043a26141f286010c8a29842ec88450e7d1d06017896103ee19d410d821d03760704466875701261c742ff83dd1062265c1dd8741108b145c45548318436087c10e89390dae1b640a4898d1306202e0918b808647086c10e81f7005e25844698757012626441ed8ae104220e6453e839f0dae1b644ee89b506f2048c832903f0645)) (q (ReplayFast.packedGroup 6 0x6ec01780f501da16b411088f9119a1d5c39186370caa26243498427016202148698b2e81eb086c10e81bb0382233438a875681db086c10e81f701e6024c07a80ef006606ec10f81c11272163c11088f90ede00bc33a821101ee0fec1ec898101fa03b44cb8745116a21f427e86a3132503b601780f50ede07dc07780330376070410d821f043a24e42c780f707f603f40a7880507fe088447c8675042203b443a8235032226240c980ff084d064e042828c832303b433a821b043a064207ec21b043a23342ec85d5132e19b44c640f7843608740fb80f501de00cc0dd821f038224e42c7822111f21dbc017867501ee224c07e8427076e0b5c0a786270bb2175c4cb898903231a2c3598992829f22dc33a821b04220874317874501da265a07ec21d0442086c47c821101fa18bc27c84fd13121a3c4c940fd843608740a740f781ea07dc07780330376086c10f821d038224e41c0822111f21dbc017821101fa109c07b814f8bb2175c4cb8697131103de0fb821d043603bc01981c1042203d43b781bb044223e410f8939070203f4213858f005e19d407b899701ff1a341e0899281fb0edc16b87fc81ef03d40fb80ef006606ec10d821f043a070449c83810b1e088447c876f005e19d410883bb0e8a1ff445a82db05ae21f44c9842709f21a3c4c440f381ea07dc07780330376086c10f821d038224e41c0858f044223e43b7802f0cea084438e85ff07ba03cc4cb85d907761d1445a88b710fa1ff427c84fd05ae26244c9868f084d03ce01983dd01de17fc38e80f503ee06ec10d821f043a070449c8381044223e43b7802f042203cc2eb89890d161a5c4c9842705b60edc81840f3805e07dc07780330376070407683dd0bfe1c7407a821b043e087449c858f0ede08443ac40ed843a088410d88f909f213f44c4868b132500ce07a876f01de07dc01786750442086c108821d127a163c1c0865712c203cc0da85db1212235441780930bfe00cc01f84fb01f203b443e840305ae22d43a384270d1a1912019c0ef043608740fb802f0cae258407981b511aa20bc04985ff044224242ed80f5127a163c3b78211006613e443e889f229900ce07781f701e606d410d821d005e195c4b088d5105e024c2ff8221121206e42ed80f5127a0e042c7876f143600cc076868f084e0f0c04082d5023e281417f86550da6287a076c21b044224241088a25143a13f407640338436286c50c82211212163c323864b006200cc5b3819308f2226421f904f143e048429d40f3805e25840fb80ef127a088410d821d11f626140df80f3007e00cc4de80f70bae17542d489bf16ce06cc4e140f781de07dc10d821d130a088447d893d005e195c4b088cf105e024c1f2860101ea0e042c7876f042203dc0c9889f114221f43fe84f909fa26fc4e4868f0d16269a07bc21d044223ec0fb80ef127a03cc01e899b04362614017865712c2233c417809307ca180407a858f0ede19d410882db05ae0b4c07b89c9134226a43ca887d0d1a2a0445a864510e603f2079c21b043a07dc017865712c2233c417809301de2614300822111f603d449e83810b1e1dbc33a8211029e06444e480f308060b5c4d0868f0d1a26fc422864481e70874108893d044223ec10d89850c0206444e483e501e613e407f8741137d064616d84fd01e5053e10e81f7005e258407785d90bae169c2d48645137e30bc34b90d281fb087407781f7036a088447d81bf01ea24f41c08031006641e43c1870d102a055417c834a81e703cc31781ed01f903fe110821d11f619d4108862709f226fc347868b134e19143fe88b70e8903e601f84fb01db03b431740f581ea07dc07781bb036a086c513802f0cae086c46a875c81eb03bc0fb80f501f103ee2b8845a81f3086c10e89cb03822652077c1f7005e191c20f8221043a03e446989c7120603ec16b82db134a1ffc34480ef0e2e04fc38940ef805e03e407d81f7043a271c110890305b61ffc07788310c920b5c4d2868f13aa178427c868905b2267c16989ad080a102410d8991043e250c4698675042210442c780ff032a05440aa81f5137621f441388b510e626d4180865481ff03e407d88310c920874110890305ae269401781f7138e0b6c3ff868f13aa178420186750f8e426c0c8874481e707c40fc8785032903be10e822112060b644cf82d3135a0b5c4d2841f084600c407980ef04da09ac15482cf162103ee10d821d01f2264410f89430442240c4e381f7083e108c07d80ff03e2053c20083b7076a26944da86d90e2e163c0db8195006200f4817899e836f087407c80ff043626441108903017e26b406089db0d4e271c0fb8093036e07e41ed85170f89053e0a781b7843a03e410d899103ee271c1ed821f1286234c0178211036d03fe10e80f9138e07dc10d899107b6087c4a188d3005e084407f81b78e2a0e6432b882f01261dac19187170b1e0e044169055229903fe10e80f9138e07dc10d8991037a087c4a18221120603fc018803d0066267c3c187f9029e0edc1da89a5044e26d4415822d078a2d1a0a7c21f043a03e44a180fb029e1c5c1c0876f138e086c4c883db042220b482a821f043a03e44a1814f0e2e064e2c7914c829f087c10e80f9128600bc4b086d90dae26d44ee8149101503fe07d80ff043a03e44e3821b13220f6c1108903005e) (q (ReplayFast.packedGroup 6 0xe5c0e44875831a059a203c06d0016101a439c31d0451101e7d384070cf519de005834b0cbe001c32482c3043e088432386771001053e3fc8815029d21be18e880890db1d7c1d9481d80162072396c4e903720b2424b872d0d5d218e18e858e90bb20543fc892690af36cc0888e2c8c9319241618855848e0e1412148039006125a429c2eb100121461cf8964909f0404053484584c20cd411b48319baa043c716482f823a40d2416c11d023520ae1ab82469053373c0878e24903b075440e48279bda043c722481d858241643da480b9bf2043c72948098f12205c0a7480587160992401c1b905922b0407248018486091c1c2826c8fff118412890b88ffb017402d845f049242e23e3c7550375174e6b885d30d2f1a5c85c84390cce12c23b7c2c304f91d760af8fce8d2f19ac33282270d2e1a023adc5350a7624542d28495093210f442085178f12145a369c345213d18c61b48244829f002c49040f192be218428d4045823204543ad80f1029e197432b80451eee398c75b8ca51ec21b4c7bf4045822a04443e386310ffa01146e48db91bfa3814369c071005611843694045822a1dbc08a85b300e2011472b875d1cc9011608880070016063c0158a4f00061fe43cc8251150e08a4022827f062e039c3a385f68ffb326c62e8c6f194e16cc038849f061e2a423e3ceeb1bb23a0c63b8ee31dde16cc038875d8a6a1d740b7476f9d561ebc70f46319c02328c73087af1ebd053e08a81110f8e053a220c27f0ee1053e3b786310c6a18cc55e814f088211ba0a7c101000e053a3f7c3b104f51f762d9807106011f3603885b30956256a3e3c00b0f8e187410583eb01b609f20a7c235029e017a3e3c00b020202ea3e2d13b0879069e0d3805a8963436c41d40f1801613a424984b101e11ebe29a82510f3b00ac0c7846102de1e7c024476f80161dba338c6810ce2089a3cbc6570f0b1d7c8898ffc8ef7193c24a873109322b5a078c65705920d2c0784771859209e23b7c1011f5e037c1fa820a8ed714d400584970926169424c8ba68ebb127c187d0271075076e80183610c9e0ec415f830f04f6076c027475b9ae21d666cd81ab86c2427a0d3c1a70356168402f47578daa1cca3a3c64f053a27622fbc0a7015617dc83a47458c1e42ca3a0c19914f643f40c1473f8ff21cf641f884b18111cd641f8fd50e473f2c21d471d87a21c661e4827a8e2f10641db470d80ee0f0c32684d709251c0e24f89e88deb0e941e8827a8dbf125c249860d10fd1b6626f83c28daf002c1db46d3893e2d9a35ac46104a218fa359c21d0442029a351c1cb038d1a863ce87f88d33043c1bf469790ee1fd2349c64f0ba11a361f7804e83c30784057468b94d2437a342cc2d05f119be00585d48c93002c15582c30696091c13e864587ce10a21e1c4b1078518de1238aaf048518b6327862c8c5f11ac22d462d8aba451c294462b8332066c0bc8245048e0b7c1364627892e258c58e462586aa43b4122412985ee05740944623859a091c1f986ae8c17182c21446218ebe1cc2305c3570c0f097412246058ca2193c31987650c031c2c37a87028bff137435a86ac8bfb087c10e81448be309242f1c34504810f1e03a83c68bc308a42eed0dd0fed176e0e580ae85570b0c87142a585560a9421444f9823213e22ecc27f072e434a2ebc789102e160a2eac2c3055115f67cf849f108225e440b857c8ba709fc84745d18ebe1c122dcc5b3090d163e3fc88150b0708a42bec24920fe0bda29dc85910c21fc428bc817124d13f608884f986c20c421ecc369012615c41ec888c89ef11a422c44d382320c42268c5e70bde125225cc49f090112b62558861111512ae038878688ef16cc86f444b8c221aa2224c18d087f006c0a5442780ee13642588492884b052c0c6804888130ec40c9440784fe442a202c5c7158e1e5c24b44038bce1932200c3d908b90ffe03a81bf078e44b40de43fd8b6601c47de43fb84fe247417a43e590ba45221f0c11306fd0f7617d8721068a1d5438543db899e19e21ecc6a70e150f5e13f897c878f0a7483643c3897219321e0c5cd005d0eee1cf85b51fad0ee60a2901502990e062d28380876f13841d1c493073b443c24b439989c2281a1c0c49909290df624c845f16cd0d2e14982b904f10c8e5a48d7109c24442180c85d0a350b6e10c873e85b30b8c4f642d7803e1f7216ac65f12310b4603e910885670fa455a42a99476091a0a1c3c7028503d627f80f4851f12d447b428d80ee2d2a134c10f0135099e82e8246849701945ad423580261092116c65d17c503de32c80f68407197c49541f78cba008c2a9906083eb1b3422541ed84d2107413340cf822e033a0edc6c10745076687387b483ab01e45e041d3822a2faa0e8c079174506fe3618ffe837b1b0c56e41bb85861aba0dcc07912e506de03d824a8367046459b41af8b4206ba0cac6cd1f71064e3668c26832317e42dc416f88c210ea0a7c39103550426282810881ff01f424a40fd8be21d4a07bc4b502dd03d6280865d08a103ce1d282b681df174c31885d081db0aec123409386d2091a019c6c10dd900be10d821d005e19d40fb80ef006606ec0e080f3012603d407686210c4a17f44c580f7132e0eec3a288b3046a0874110821b11f21a841f0899281ef086c10e81f701e6024c07780330382) (ReplayFast.packedGroup 6 0x10cc33a887a948b0edc6fa42d38cbe0b4a442c1cb11091c3624f8a3c8ce320dc21c88830fe219c2169c70d093e291451e82d2948f22644d58d6c85a71c3424f8a45144e0b4c088893085a71c3424f8a45144e0b4c0a88a68948b1c3424f82d3148a0ff45308111148d291674f81111b910e760058bd9073a35b2386ca6d02220b4c3868a21948a3c22386ca3b14da04441698a211e0d1b6636c85c50b7e1c32538d11110fa0aa2536c51314da2864537c151145929b65108de694d326ac6a64a67805a4352530c02d1afe20747834a5d84fe2aca52dc4ef140d214e3f284ef059e1ed43dc8a5510a6299a52ac7e509de0b3c3da87b914ce015c22c4a538392058c17d4a51893e289a526c7d703910b4e32f82d2949722fc7494a49917e379a220c2af01a10b4e22082d3093e11ec0a88a27147a29142e9c9ab1a951106169800b088229242e94441893e002c40e8ecf08821a5a2e9c49f0ba6358a524c2d3093e00b41fe8a0e948f11ec33a84331132379a51ec5b914c6210c22f8baa944f01bc8334129939e10f442087bf102e04a236cc4970db21252169c65f05a528460db839c9187002c27083b70c962f548a144e389c606dc888487b801613841db84930c82192c10e8221104213323b5d11110fa099a391c86110821c8a169c2f10ed60b4a416c5350e691dae289815105e220b22d5c4e10ed51296016806d11850e0621e83810a350b4e5088a2705a62914768448d80161f9416787b509de060407242d3947a29145f48be502a226ac6b9802d00da07c4520878310c221040a7848d099e0b4a246c31b0efa1f0422e8459140e155c22f85310a6614740b6843911b216ac17984a510f611c2169c02d00da1e0c0a7831b06321df43d5881503e2002c33d80cd055e0b4c13e8279072e09fc17d84710d2e0d24810848c948b19d4521c4331131290601689869133001c005864920a6226251ec675086628ae33b8f1e944f284428981510236289c5158a3b82a228c62898a2d801613841db845d0c9618e432386df0f2e15da515ca211d9d289e0a88a1d1446289c514c00b13562d241db4a278cea289632484e108462c843d84a2382a228844018d70944319d450fc4330ced26ae00584ef03721f9416480e507d626aa50ec02d00da21fc0f8887911861df43bf81cb062e14bc3e087d5029206340b481670a2a0bcc0e44803801613a44014a1b95821eca33bc6491132192c33b4a119422273633a89cc94332de433a86491bd1285e5b483b69423283c33a8513142128562ab90909407002c5014a11801613841db845d0c962ef43c286de941f2ebc33a86491d2528365bb86750c92379a505c4a9140b0a1c4cc4a0389a228b22b0c5610c5d0e7682184e3073906fe32781be9403280408c81111c1528067a781131be927b603885b31f6916e603885b89307260c08b81191c59278e729811712d125e64bc811913c50c164f68dc6837f1d7c0df83050e7127ee2518fa5212a121a4f9ce4f021e37d24f6c10f1c352796080800b1f5e037413e861d07d6082a4adc95b022e046470d49e392f2045c0898db693c33afc08c8ea093bf30943248f28939b273474a49dd875e09f2349c6d50d251c3e32786490ebe06f40df86d50e1e1ccc1d7836a82e309fc1cb817093b7276c08b810f1bd5276e72181131b69275e33a864893ab38640878dc493a72b4c17a49d19b8a044c74b49cd9762192632488989397197c4e549b78cae26da4e5c6571ded26064c081171393197c70b49c59342045c4e1c6571f11085e75f81171c41049e10a8217024d26960e485a50a4d25464d2811312a127064e08113021e39aa4e0ce0b022e36ea4dfcdcb02263afa4dec9bd0226043c71949bd9b66045c6ee49bb9376044c0878e729377384c08b8dbe936f197c6ef810f1c6926d676281131b9d269e32b865f134d26be32b89ad8cbe3a224d4cec5022e38924d3cefd022e38d24d2c951022e36c24d0c6571cd9267e32b8ec09337195c70649978ebe1cca4cac4a90f8b1f147e14993839a26ca4c7c7a70ff10fee18e87f907f62b4c439498d80d630521fdc00b0ff220541fd822a93173a0432d8ea4930b0e5c0dc49839dbe0454719487f83e2002c3c084710fae0e5c0e2827d0b4a21fa4c0c65f1d0d25e64bc810f022a37da4bcce51022236f24b9cb0f011d25a67ab81151ce5259e32b8ec492cb421478549638cba195c689495f863a053a4adce23022a3a8a4a9c287213125466e6810f1c452526798881d1b4d24f630e820a926b044c6aa881d1d2d24c6697881d1b8924be2548287011d24ae034906e924b019c6a44923850e19c2490c919022a34ec40e8e1892333a3c40e8d4c922301a43c349098cae373a47fc1e5079a0f4c13d48fb85d6042245fc00b117d23de02d858700c12266005889891cb39fc40e8d4891b312a40348b6691ab197c32b8cf4919f0ba435c48cd858642fa463c75f152d230e0058c150f0e12644308fe5092923060a8811a917f0b0c45ec2790462090a45dc6571c4922e632b8dec916f1d7c1618a96916b092426448b380d21e0a458c28711570b0c58a48a180ce2d9a44fc2c30125226616182ab04f2090c17282ac91271eac066489183921f6440a488581ce029a43fc49710fb0abc267867a90f3002c203806d03e2133c3bf8fa7092e1f5413f85a504f6)))) (q (q (ReplayFast.packedGroup 6 0x195c6bb440b8692049c16d81a7032e088c40e865715690fee2ae86a70c9a1d2c3984349824e0b6c0d3819702a20d2418e840b07f615fa2efc25110e5176e24f873c8aff05444d58d7300e2127c39e814e87f7102c1fd45398016455c1a1896d0e31101e29784068817054409382db034e065c514840b034d123e10d8207057e0aa220dc00b076e13840628496881719d44e644078ace149a1a4c11306920fec4d58d3087f719d41118a428693044c33a822314d2289469843478932176a0cbc34700da00b43c18113032e0c741fd88791f4e101c13f84cf050a15fa0cbc06d005a000c3f8877d03e2065c4cd828504fe089c124844111710a16036802d0f021f5c0f8800b04f609e41cb82af039219ec23e8a26832f01b4016877f200e1e043e180030fe21df40f881bf001621e453f887f08360c6418d8285042a177c29c8869091e1f3c2c48a87044e065c124824d02ce11041a48b6f0815162613f808104f20abc0654441848a090c1a28440868f2944036802d0f060d1c18e83fb10f2101c267857f88ba159c796434794a201b401680030fe2261c444811304460d1c50c841b80da00b43c087c303e206fc43c8a7f10fe0c6c14285df0a7207743f38868868f12a449188d8850b15fc2c48168834f0b6c089812708360a140d38a9885cf0a1c7d2898f0455069e33a80710446054454f871b068e35c464182c9000e002c13c90e313ca0ab420e82e505ce069a1a3c67510ed0a1609382db083601c4089802d0f060a14547886313690a1609382db083601c401687810f86261c4448841109a07c4327849f1f3e299c243852f0b4a149c2ab816d02d20d1c7cf849f00e2000c3f8800b154a19c4491827f050a09ec17f839708e1106e20d8a990446106c5118a8a936b195c791441b822600b4111843308360c744da88791e3d26d6036802d133f1e0c431441b8836379a16dc1bf02a2046c08e82db12ca06fc32b8f571e8e267c7a78a51091a360a4cfc1bf14de3d1a4a4c0710e0524c6270845c85b7049c0a8811b12320b6c498894889db15b4276845c929306fc1118657126b3cc46188648926306fc0a88a510cff19d411185fb935635d45ab864885b724640df893113860a0c0df867f005a01b43bf90070f021f5c3e181f110f229fc43f83170a5e072c2ef8149031a087c0b481672222155c2bf82f3099e116c0e480cd08be17ec16d8a66926319d411181bf14de277a48cc1bf1e42195c43bc223143d15f622e896f0c9e15f238dca4f04a21fe443946978cae252233fc6571865174e32b8f7e8afb137c51742838cae3e245348da6824f05444cf81271d26195c74c8a510ba5049e4cf8a0f0506044c2be867f024e195c2468d56824f267c5078283022615f433f8127123119fe016806f14a21e0c4318a3a8afb242452889308507267c0df81510236047432b89b514a224d2093c8630f7a0c74093884b107e127c2be84390d2e14dc22f866b0cca0a14141845910e6133c3fa87f7090221dc409867f05ee0be43b6871b06920d1c841499f933e002c7498ba5076e3a52564cbed076d267e32b8a0f0446267c4e6c2231449267e4e6899e941f088c50784a4958f28944ef4ac18cae19224f0c3b713c12af622f8a62905b20b442e4a1d8bd6172a0dfc657037d224644882fa8e1f20b4431430f861e10f20dfc65f037d1a2e2d9868a837f287438781bf02a226ac55acb590c9235da54ec5b300e21e1c345c861109a222c2ab868a94ef403c48a49ef8b6627bc48a4a738416037250eca730e1f197c3878a1d00de00b43c38861109a2a742d98a76956715b4556c4eb08b92a7650e847b037e10cc44c8e988e1f197c0df8c1d143a01bc01681510f0e1dfc43087d5153a04447a48eb90b6607c444581c90aae0e7c7c1870f1f092a7650e81bf153a1f7475c4a1d8cbe2872305c2b50c15296e29a8a5a95470c5c0e58515029206340b44a3b8cae3a9250eca1d037e28ea550c6571ea128ee32b8c290c923caa50eca3b14392a6e5be83b6943b287454d4a9f9a6620746f34a9d8a6a2a3a539c1bf14e52a6e0df8a998cae29ce6cc881d1e4528760df8a1d022229cc54c8535037e29fc2524a99837e2a3e32b8e04943b06fc50e8a738cae3de250ec1bf143a002c32b8a72943b195c0df8e051dde3d2450e84a494e73bbc3ad8f48905f195c7a444a58cae3ae220dc6570ced0b4e0348cb883b7106c24041bf94e60b4c29a8151105e129424f8a91114a20ec41e85570ff63f4c2dc89150b4a16c40ed89ab1ab206fc6ad41db8016076a252c151094a29cc5478a9b117e2a6254dc151094a29cc54786750866226454cc9ab1ae52a3e2528a731517365440e8f1e95070a1c541460b857e182a539ca8f151600b425282d30a6a29cc54488bf1d292a3e54582d30a6a00b42528a7315122732545ca8f05a6129445f802d15152a3e25286750866226401684a505a62a2e78f8a8980de3f9a541c06912e712a40e6897308792a063718732894b12942d582d2900712a40338c14896312c421e41db975e3aec75e81db1d25129632f815110060b4c33a84330cee129253fc00b005a01b40f88781182a1f5c24c84950926169426781c914fb403433d44a59d2635c429a84a494f319dc7834a7394821c8a536c49f0b6616e44218849106e3f4c21ad0c7086929a60058a1094c3) (ReplayFast.packedGroup 6 0x3d4243bc04501aa1b641418115105a14d450384cf10ee27bc76e4877808a035436c8283022a05cc416c9830cb6278a141c6d901aa011441685350506196c50384cf10ee27bc7364877808a035436c817310590a0e02280d50db220b429a8a07099e27bc0228282905b260c32d8e53023225a236cc0d50db20454416865f1d0120b641685350db215f4503811501aa138432f8edc905b1b6436bc115022e035436b8f4f00e2127c58385711eb11b5e06a8c010dad1b6602286d913911c5e06a804502e6256a36cc7170afa011436c471781aa011438b48278232159c72a47178cbe260a0dfce4f023239aa06ac007001603540df87171fa2242433a81bf01aa197c0228433104e06fc38b80d50016001c7e88b65076d1c5e02280d5037e1c5c32b88288e2f011406a8b830cea1c5c11181bf001610cc1db8827913227523e7c3b71b751c5e02280d5139106fe00581bf105a035402287170cae26a238bc675037e0c7411180d5008a10cc38b82170f9e053c2ed806f0c9222646a547cf81aa011438b82170cea06fc18e82230866053c2ed806f1356226469f471781aa002c38b8117176a0eda38bc0d5008a002c5c183b68d2f126407f41bf81aa195c4d681bf01aa1a5c29a849f173a01bc32f88e48d2f035432f800b0d2d1b6632f82838016049c71841bf81aa01144c040d5837e035423d86d905061c34022822308661c5c32b88988e2f195c4134283844611ec0228433050619d444c89da8db306fc06a8045136e127c51e865f1379181e89a870a8b5714d41fdca07099e27ba0dfc657037d0d1e003800b0f6e0a841a341bf8b56045c1fd81bf063a088c404871b126916ae1fd81bf0446035423d80450866226472243fb837e035403885db12bd0d1e1cb82f9102a1ef441f812b068e10f20dfc3fb0cbe06fa1fdc0d500e2127c58383fb022e15c42be865f1dfd15f629a8a6c87f70354038849f160e047417880450236159c32f8e3681ab195c2d580d5008a15f4003800b07f63f4454d435586aa181a1fdc5ab01aa01142be8a3107f515f6003800b13423f444cd43fb81aa16ac02282838cae26ea06ac0d50b561c6c43789cb02e714d41cc40d58b561f3c5348045134e0c740a7828300da1e0c014831d023a0bc400580d50e2a0e7c17c880d0fe208ac13f827b04f20fa438b83b281ab195c003800b07f6045c7988f95195630c488882a9056a0afc36c81730852035412e819f00b50fee32b864f0016046c7228b971cf64444154857d0b8e137c26b83fa85070a0c08b86571a8d1f3e02289c48f8b1f3c04946d9a222193c1d4874d0d4e1cca2d5c7c50b5619d4219887710f619d4003800b14623f44512862f96da0eda0b9c00b0db205cc31748778f8a16ac33a804513b622fc51241af86d215c40d780fa90d314747ee84388f8b16ac02287c5117e1eca3fac39705f51f162d580450cea10cc44c87b39bd2043c720464989de0b243f2817d0f6516ae3248675086621ec32485ab0c921f1433a8ac70fcd05ce003800b08ae05cc2b1805d0db203523f3c00b15911f3e1b4857101f6137c85581af848a06bc0c447c58c92045c33a8045144a002c5c383b68c93197c33a80450f8a1f3c38d886f1da22f3432447cf8cea277a3e2c675022e39045c886488e3714d43914127970a0eda022c65f024e011433f8045024e3b3c5e589d6824f049c32f80450cae06fe5e886491da9049e09381bf093e011432f8a2711ca01c458385671dae20746b5469797420edc74245399aaa04646a6448f88c200ac5b341bf8cbe06fc0938113008a193c0058ecf1da239fc6e98bc314d244446ae84cf09be135c0168a7f00da07c433d8a030efe1df443f82af0faa1f04090827d02d20e5c2ab89a4837f197c34b81bf024e011440e848f0cae35a2247c02d008a207408c811302a2002c4d789cb00da07c424785390e3629fc43f877d024a04843e0844102d2251c2ab81af08b51c6e32b8dde8d2f06fc32f80450cff195c77741bf917e06fa2fdc00b117906fe0df86750866289444c41bf917e19d40228bcb0c91069e69b81111b05049e0d385fb037e049c0a882db037e0114769865b1e62127c51381268bf722fc02281bf0016102e5e785d4834f049c02281bf0866069c02281bf117e002c5e783b71de9069e7698f290cb621ea093c1bf1e4206fc02288bf1dd9011620581bf024e069c0a880450232088c34b86750bf5011608881190446011475b8e031a3212842e98fa50f461e9c3fa883b110e248c21c440b837e049c20581a702a2046433f8282850b195c69241a7805a1c6c03687830ff21df40f8840b024e04640df81a714a20a1413f82270492110432b8f30834f1c6c0938119044606fc3e281a70cae277a3e2c40b024e044408c81bf14de382a38dc40b024e046417881bf00162ed44f081bf024e04642058a5112cd102e093811912310e767908c1b15810d2625087c485b726ac6ba419788c243aa093c15108660d241118197024e195c5238657044628941ce41278692065c093802d00da07c43c1877d0ff20b6c2058aa1050a09fc113824908821c6632b8f0c88170b6c1a481970446294451042db8692065c16d8113024e002c0d38de316e629c21a4c19704463c1c5fe8ac0834f01b4016887914fe049443f41978692049c16d81a7032e054420589ab0aff)) (q (ReplayFast.packedGroup 6 0x76e40181db001625a44c08111040610d65b285d48407127c02280070b6627b44218849106e220c7e984350a5e080a4c0c1510a26046c00589810a5e0d042ea821f043a05224c0c007008a095c24f800b086622944b9c5571372191c2ea4969808a003c38686550d763a6a4afc06b19bd200e0ed800b1006257c088896796f217524afc00b0baa0b0c208841904fa23b41d9494996121752401c045000e002c1cc86491d2a33ec6b984a9005a261c533886108be116c476855722aa3cba16ec3b3005d095e5ea82dc83b7200c24f8935093e14d4548883b0ff620f47e981db0b621b5c022800f0016095c8028bbf0ba9095e0a88675008a003c00584c90baa427c161825708220dbc54b86fd0ca924d629a8045000e002c1cc8649173a248e037806b1961200e4018535001613242ea824904b21e745844921985e1752401c8e50a6a13bc6b9802d008a001c0058399100633ea48dc04501aa144c007800b20e21954077891b0baa427c155841117a600bc1b083b292371aec76b4919968e1752484c00b16fe0eda472c535140d230e71481151d5122fe4ca891b12e522f62d280fe8dbf13841db845d0caa1b7c31c8647155522ee267888c91333a8408a8e2090ff27cc08a81111b7521e614c817690ef19246ad42038662080c52e823c85530a6411e412788f6002c154810f024d215e27088318dbe1172416c5b7090d106e00584e1083611641be8492904f1bb4374874b0aa90b7687790bf04b22a9c122823b05ba0fbc8ab84289017104420f836e8f8b0d1c29286548c5f127c0388c08891b07240af82fa85b700ac64242a980162da41db8dda81ab035431782db0cea0114005909f05860aa409741af82363854246888d012606bc27590aa85b70114007800b13a225944ed8bed1e6605441db90291e523cd424f80710b6e0e7c24388490fae07240f882da8c5f035421987c51016230c089800b0c5d202e089800b142d1f1608980d5008a202c3e2882d104e3742416c117022601142648259104e318c7078dc100562522413c6c5025d1f1608989d11bd21f146f7480b822603546ed8dc31bc21f162b38346873344a414c86b281ab03541cc87c48f9f13bc16786ac8f8b19d4022800f00163a5c84f82c30caa0aa654b82a90dfa30da38cc06f13d1065e01581968c9319244d5457d8dde1b9c1c78ab681ab03541cc800b08660edc5e788c317d9036e06d857c8e2f290472146d98052261a2bec7c5111903562be83990db219fc06a8f588db33d3c79481ab1f1519fe022800f027915f61cc82f10af919de0d7809301b6223430e90aa8afb047408d857d01aa0d1c79985d382fe427a2becf29113e3e2a29dc00f0caa1494498439d801e19521ccc045001e2a4a1a3c49f00e22c1a182c6c50ca906fe007902881ab127c06a414f8e760c5c37740d5823a01c458385710ace046a022c0d5008a0c140878a8f008a0c1408780d5141a0114182810f01aa2922022c0d5037e01141a3814f09490d1e08a8e1e829f03540df83991d3e0c7402280d5037e0d1c005814f0eb620fc5488eb4873303540df8e8301aa06fc52543479c3e045c75b41bf81aa01141a38115073210cc33a865f068e045406a8045037d0d1e1a380d5105e0d1c06a84330cea29e41a380d5117e3c1a1a3c305022e0e742be831d01aa002c2e985350eb6217429d87bd122a3f0c2d98d17068e3de22e9c0d50ba515f632f80d50cfd0e761828117073a15f4219867504460354005875b0cee3c821cec3050afa1c5c038849f0db2088c08b80d507391c5e21986750446035451546d98a6a16cc18746d78b6601c424f830e8afb15f433a80d50866197c33b457d81aa0fee32f8ece860b035402283050733195c7324305808a035421986750cbe06fe33b8e3e81ab011406a81bf07320c1408a81111b610e661fd8111037e011408a8b6300161f3c1fd8111037e011408a83990cae36fa1fdc0d5008a06fc1fd865710150fee06a8045037e25e4003800b07f63f445b9870d14890fee06a8045037e25e42898399145a27ca1ccc0d5008a06fc3868978837f01140df83fb022a22ec0df804507f604541cc87171c410fee06a81bf023a15f4747848d07f63a9a2bec57d01aa011436c457d837e03541cc87171d410e6606a8045037e0e6403789208733035402281bf12b60a0e24f8535173906fe1cc8535140e138414183990a6a03540df8115023a15f405983fb140e133c4f78f52850715f40df8115023a03541418a6907f6361a141c57d037e045414185ab0731036e44681af01b6024a141c283044603544298d808afb06fc08a80d50afa1c62303c5710fc915f60df83990afa045406a800b1e122f641db43fb8c9e15c40d783690c0d0e6606a8045037e045c36b882c837f06fc29a8399037e14d441383fb008a26820dfc1bf0232011441380d5105b195c4b44827837e046451688270afa19d41418223008a10cc44c8e40904f06fc08c804500162e4c1db81bf0506011433a8119044610cc44c8e42837f035402281bf0db3195c72941bf823a046c28980d5008a2e2c00586d9076e06fa36cc0d5008a01c424f8827160d0a0e06a80450506197c42b811510610a0e06a80450db20a0c416865b1c4a04544c5482d9d02045470b42838db203540228283022a20b429a88770cb6281c267817313de) (q (ReplayFast.packedGroup 6 0x1344093469d854212ec34e487f873e452443088170e1d21ee022882890a30bc4022800b0baa0b0c155841104fa20a41d9415f82be214243bc02d00de1202414c00f20e11cbe81c8fd88bbb1d24377439987320bc402284330bba432a392c6390c8e15dc4dc45dd80160edc270887b0822106424b829b21a61cbc1d943998732054441488bf05e203540228433001e001c005811b1e6e0cec14d86550c82192c31c86b304f613142ee87250d3d1b462508cfe873322fc1cc80d50da23e321ccc877105222fc1cc46d1808a10cc007800700160cec14d86d0873314d4022800700163a6c33b84a107320cec14d86b316450e6606a8045000e002c1cc8cfe8da31954320864b047a1acc26286d10d3d21de45f843510530bc445f882902a2202a42bc5cb005d20a600588bf103a0954003804504ae2c843e7882901aa2394267885690530354414891b021e31847068d3910df00a454e48579d9227bc7c6481d8536423a404c31d05ee205c38d47e780e201b46cf45dd867617743e2c6410b991efe0f881c88e1f1b4c17d46df853608f233bc5b3165216e2317c0690a75177619d8411000e0cec10182dc8ba70bec40b868a8a7700ac7d68781212214e63ea881314a514962508b9c890316c420dc7872122213453a43c1863a202438d43bb863a14d41dd433b800e002c14d9106835f00a4646417f8822190420c83b3078104ae2d98f2e825325ac72241278b36155206dc10f0ced035602280db0a76049c06a80db008a003c00586df076e138408a88e51801036e09580d501b604640948f0881b70114007812b0f8a036a095c67f025204ac06a8f08825719fc06d870d01aa3c2a094c0d501b619d4022800b0256427c2ea811502fe0d1c5ff40d5801e01140948521022e0354093831d01b626ac29d865510121b140b98f911cde368c1cf802d00da1a120d3c5350a36198c21e4129824e035418e8129034e120438d87e6834f06bc45f80d5024e0c7406d88091f1605ce420884d0c5d04a617880451212036c17881a7024e047408d86770016174c2ea83471849036e0b9811901b6002c0948ba9076d05ce06d817312b604a4271841b0a71036e02281290a76036a094c33b1d36003c022830502510cee0948117067512063c48817045611062ec82f881b7036c0b98e9681b704a417889490252011486582f10cea036c4b34173825205cc09342178bba21ca094c129042e054433a804502563a5a094c217088204a474a8649008a003c528848110ee40148148d868883085c0a8833b8cea0114095d09f025e0c244b34129824e14d406a831d034e04a424c84a9093e1c6c18e800700161efc3c4812b0456072c13f80af19f5085e19d8e970676085c24f80d5024e256c18e85d7109a210421c845f08b2133c84989508677011400781af11321204461902903b506be093871b01aa21bc09341a781aa1c3c093c1af024e04640898b73001617546f14127835e069c4b2833b035e069c093870d07b73c240888de886770114007907110ad069e09381af01aa207419d8979034e29441ed8a008677011409381af001e002c386833b02a21b7c29243db801601b401681f10efe1df400184410faa1fc4124822704fe09e413d82af072e0f6a292c81d008a04bc06a800700161494036802d03e21dfc3be80030882401c3f88249044e09fc143827904f60abc1cb830b019611c44428d068677049c3868045035e003c005887f067606bc093870d10fe0114484c00f00161b7c06d89488a4b36040888d34835f01140078655035e1b142928113126a14ec1a38e0e835f06bc4848045001e19540a882f10cea002c36f864912ce3ca45288d7492cf002c84f82c30baa202c37e8ad10d5524d6022800f0caa24244b386c51269259e0d7890912ce26fc271841b1aa9259e0d7890914a225463248d54926b3b1c0898dd0835f24244ed8909126a270402281ae929313842e9845c835f0bc429d81ae926b01140078655121225441a38525126a276a2e9c5d3101524d617881af801606bc0878b930ba905b6036802d03e205b43c04831801620c242bc00b10ad246e178880b80161754405909e9213049c38688bf123622fc022890887b719ec1ed81c89213144c007800b0dbe043c484491b80163cb461585d4824f22fc48d8ec3024e002c508841b1ab1246e74d8127093e20745138d58917f0114434c00f027d106e016841a890316c4240483d862e175a401c5b5073e1ece036802d03e229343c04481893e1ecc26784811086212441b8fd308723f2428e47b388b2117422f855710d1036e08780da8d2f1a5c08a81111b811a5e6fd810f1ca910d66f7810f1c8d076e71381151d4d049e713810f1ba1035606a81db02e6076c21a812701a905b63e1816c824f144c022800f0016049c0a886de8cc7169434b443594c2076a19dc1150dbd080e14b833a83b7035448d81db0406200c3d98663001620f40878434907b002c5c185d48cc7127c29a8007008a095c33a843304aa273c2ab896f08b62c844dc863b228e167c2618abb0cc62ae2401c0d51236080c24f81db0f6624d44ea47b381aa246c386820383b6080c003804504ae1ecc29a800b086625240b7883d1fa625cc28c47b38016259c0878b910ba9080e0ed804500161ecc29a8e95040633ec5f39128840701140038069117d) (ReplayFast.packedGroup 6 0xeec1d18165072e19ba1d1c3bb02ca0e7c1cb842d07462904430884d13da112c36185390ca9112e4b58f38874705941cf8397085a112c361865507461c342bf444b837235ea1ddcf2d077629044308803085a3cbc361865508960e5c29cc6c30a261d7c39c87330b4a17ac28e85cb0aae18d427586050f09112e40186931e5d0eee1dd8d73085a05440ed84ed00f2004444e896b059201e413e90e304f20ebc3c78a7287770eec1cf8f2e87773cbc6b9842d0d7616d403c844b1bd20eec7f78ed0889710b40ed893506fe32143178cfa83b30764225853902ca0e5c1cf875d148221347c389ed05863e0c13e87258d7a1c923aec3c51b351c9632b8697801a195229cc1d902be3dea225cf2503b3057c28981d91482200c426844b0d2e16cc4f681f1016614e40778f8512d63fdc46b469782be07644018f7d089614e636182c312ce1d7c29c86ab072e140c86887b30d721694256c7490e61112e0ec844b02be3c7c0b28397148221344f686c31e461d7c8a0444b90063c9a0ecc44b02be07640b28397073e12b429cc6c305861d7c3998749152d12b60dc8d9c83b330640ec8d948897057c78f8d71074726140b2c5b300e20594256877f0a721e020b2c5b300e20e8c0e487d51022216c17d816511150e8e0b0875c834f0b248268cf882bf112c0af81a70746290438d842f02a2076c289843300fa1dac0088725002a2dfa1d1c4e300fa2d742ea41a782be069c036802d0896202c34b8e070e5a0e5c1619086834f057c225815105e221ec6cd415f8896057c0d3886d14821c6c0ed806d005a1df4217807d00221dac211813f0cbe2da41d18935055e2002436c42f00fa069c271813f0cbe24623adc4e108b10776036802d0efa1f0429781f10e5a0c5c17981dc8eaf118412890f4834f076c271842f00fa069c036866310ea0dfc3b485d48cc701f43ad41a789c6069c3ab43a383e219ec06884cf068a11641d18245083e014413641a780fa076c016802b0cc6069c4368875967e1752436c93515e61752331c789102e198a3bdc77b1bb2005c62e477b8042005463b415f889601f40ea815f0ef601b40348d63196e0a64847477b8896057c3bd8803005a10bc40586970586421c1cb872d1bb22274704477b80fa0754217912b1ac5057e225807d03aa10bc178815f00da01a465b896b05860aac213834b210e1ae4355912310d9057e225807d03aa057c3abc0030f021fc44098663858601f484382790be30e5c13f82fb0be2089a0afc07d085e076c016802b0022314c0098015196e057c69941d585820754415891a8897112c33184e310ea138c3bd807d03b63b5c6bc802d0d2e37bc3ab817710f2118414d8d0111b23cda3bdc4e30ef621d60368d788ef7138c03e81db1af200b440580030d2e1fc46f78757150e176439647579bde24d4645466388963c920eec875029505060a081dc889725a422586870cc51cb6016806d0f02204c3e1852f03e2256a343c4e10ebe132c7fe86af0a121a1c85646938ebe00b403687811026193c3d982fb0b4a0d1434987308cc725a44da807d0896193c396875f1ae201b40168a411016222433187b30eae4242331c07d0b4a14543bd86650cc51d5e2ab83970eae06f24b9c07d0e59112e4b489730a26195c270881b099617a422585cd0a121d9488a49738cae3c9c4018d7100fa0b2427482790d5a40042654729802a320a0afc535063a1ca47e140918b6a02440af909092d310bc09f49678ebe06ea4b2c1d503b1198e848866316cd256e3d9847115460be24a8cda3091a36ba4a4c075225124d6216809a891b16cc038839f0d161f6c40b848d095506b60d6863b03d5249e03c827a92371ee416082cb20250e064308841070124260f888d691cb01a42468910901701b4016880a906301e441848c38e921a7a460c3171f4d069e4308841034d1eee14d87490d35049e35e81268e531eec3de87f7102a249a33fc4970e521aa20edc045001e41c40ed42cb86ce0b2c12343098b622e247cf41db861219fc0ed80451133003c09f8f248cff002c33f414f90261e4417c814f0e3d19fe84f82ab058619fc13e48318582438c418487b8f6a1ee48908aae90630f143da867f87ce0eca225c48b08961732184c045001e3fb433f804506111a5e29a880a8613003c84f83090ca919fe0ed8f248cdf06e46bc41db8a2619fc34b811d1182076a2d5c06f00ce341a0edc6970732076c43d85ab106213842d5c5ab17fe19bc78441db873222640ed480b8f0e30544308499117a146a34bc8990732202c34b48bf94821a2a405c15110163c3a44cc00f12d601140078fed10a30e6406a8f0d07320354601866e82170bac08542cf89de1f941678a5508b2164c2ff8478903b2dcc0878b8a881700b41ebc06f0f050e662058399086a22fc799800b213e0b0c1a283d704f1102e02280d50732002c428840b008a03541cc88bf10a2002c40e8f92824f1d240934435886a0e6445f8f32886b22fc1cc843490a32fb4798833b1da510d6178800b101617540878b7a87830e141b64399886a0f0421a8851073239fc06a8ed50a6a0bc4022800f20e23b641cf85b52292216c42c87d5106e3f6467782a10f6e1f4c1d98751172a1a7a442c00f104910d621a8851117e011474d88291e760e7c2da86490f6635e221ac851117e10d2093c6ef0dd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272424584330c96190489384190846004c15686950d1e432c03e86390c82104433f86a90b9a1b143b341278c52272403e842f0866192c32091270832108c0088013055a1a5432a84330c9619048938159024e1b1c5e941278866192c32091270c522724217807d002200540ac8b690442086c0e88b470026203c20884190846107c58f82ad0d2a09fc24c81270b4a122c5d08221043a073404787a50f461f5c3bf81c50172031c4804127883e10641a1807d0866104401783b307c6049a0acc4330c9619048938419084618a44e4842f00fa004400982ad0d2a0054110821b03a209fc24c8159091600bc1cb826f0ed21954121824704920d1418382270ff21fdc3d3881305f62c9c5b98fa317510566217807d092e05643ae865482b301f424b80c50832108c217801100260ab400a82210436074413f841f043e0d0c2918b4316ca2ea418e8fa712fa00b41a281588a4701f424b842f0022005421986390c82148c09385cc8a4701f424b842f0022004c00a82210436074432a80c5083e086c208821f0d8a148c0c2836f048a092485c82270fd61fe43d38783011e073459f802d16c51d7631c90050d9a1d724e1c461138a42e2314c27f0866192c32091271392270c062848b139a18a4219864b22862c12314c49913ae18a44e789db8ff22a1a314c07d0c51275e20f84190846104458f899913ab0ddc5a349cf8f4e20fc3c18439005200dc0468b10939b272403e842f2141272e110821b043e2d9c00187f1044e2d245c38041008607c447949c988661fa632586410fd1270e0178273085e42844e146218d8618824e1c4330c961904893841908460ab434a89c2938b09445e149c3805e106420889c107661b0486549c18d7a432a4dfcb5713322cca4dec021068217f24ddc6fd0ecd26de110821f00b926d65dd80170866191c110864b043e0d042fe805d03b6044c237839918011fa63f484c2935f16941cb802e935b18e432085ca8ffb088410f87fc93571b1c18849a987260b9413549a78d823fa2019c3310cbe00ca4d2c4a1061d26861b080ec93371c4c55b859b0a51265615d824305da1ab24c7c6ab09d61d9a4c5c5970b3a14a227ec6c709f9260e2c98f9a821b0bac086420987e2061c10443a7874e2b0a4c0c5b30b623af2334c65b047107960f280150be507ae28484c4813f0f4c04f86690c7a07aa334c09f0cd125e61f78bd692d316cc0e2496784860daa4add01304850b56360833105a90f061f883c092a3105c2f94089a0d6022249ec5410e1923be1c388ee83c301dc359864d07860782322c3830c891a361c187ef0d1a400a490c74912c21ccc30885e70b951d1e03a86f50e8d0c9e1a983270621246e166913c8be705140a585f303d5246603c8649002123be2cb88ee8f7f01b43df48899aaa367c2db8daa82bf0b1c0af487b90f621fe43f85b30b6a3db243fcf710b6e3d9a43dceb31d5e16c47564875a1a21aaa436c86d1d1a3a1c2d88e8490db41042db85b51de9211603e83ab206520c67958f15095233ea415c64f062504ae0958f351d2e16dc794412b825616d42d88e94825704ac74e480b8d9a0464295462789a2189a3c7c07d04f11e161b1818a8edb04940a1475d8eba03ba3b5c1951466064a3aec5cd0bd2132a396c0dd127a0382269c6cd09a517e62fc81ea832306442fc87b703d50b5616a83128e1b1afc29542e387de0b8c21446278b22189a126c24d0451162e2c590608d2701ac25084868cdf168c1ca87128c5f222c80785b88b1711542c5852a8c0b09242f0453ba0c211442c890f08a73137422c45218eca1c1227cc4b708a113b62da87b2891b0d0460841278cae049a16cc50d05b1050e3b6814284070084101433b8cb60cea1f1c4310a410f16010884487471b1427c434b80ea0d2a02ac01900a908b635f822c8433004c56a40f9843203e20ecc07903b1075603c81d4851701ec1f1420b885a3e820eec8b703b907663da87b9078a07541f38aae82cb10bc145415f857210a2048c15f03b2082c1d1815105e202440ee82f30123082c1d1815105e20b0c84f8243070a0dbc1f98a9707460244246820b05e20544418909f0586090c1c2836f07e63fdc28980ef02ca0e5c2d987b704ee1aac34784ed03e228e42508d2c89db082c4a843bb943a1cca167c7cf0f720b3c165c2ed1641082e04883a3041622dc216902902ca0e5c161875f04ee09d634486aa8417076c0a883a3012205941cb820b091a08bc45f870d1b5908be216896a841710b4276807905821ee4165801104ea082c172822f03a2012e025880085e71af4068c657025d02461d1842d02a20bc404880d120e2195c0eec2c3213e090c7d88a9681a30bc44188da310063e42048c3a3085a076c048902907762904391871b0a7201b40168783102a000c3f8877d03e2272c4cd85830e5a0bcc0ee839701a2001480543bb874602444b283bb0a7319d445b43bb885a0eea048c3a3085a076c048802d1482200c38d8e1106fe25ac6918f8f11b2117c22d844b8586427c52c8a9681230e8c0488da500f22482048c3a312ca02445aa80650ba902465aa839f0b6a0e8c0ed80910a76155c62a845b058621fc2ea909f1056090c2978535000a0d9c12d80591a6a10a419f814a877725ac6d043a3877605941cf842d0746112c520884d1e7627b44128f368897) (ReplayFast.packedGroup 6 0x1ac44d41d38d960ec418a416b87620652093c3b1037102d631c8641085e10c42e540ad8e56011a000c001022a074c3678bf2800300045fe80b509c200040938b01016a06dc5a6802900fa0544110821d092e132c0628499015a2fec1908b2701d205ac40e800317521e840e6808a82d700040568bfb016a132c03e842f0022110c22c40ad800202b460080b500fa125c06285a5024e2c040db8b4d0052086c10f8857142a0612093c0b500fa05ac093908e82d700045ec4127800202d42178221043e049c5e3801717aa059402d811710ae08c40bf8bfb00aa40a40b54127816a10bc03e80010832108c11181270d220ab43f58bfb003219640b2811720e205fa3f5c0b500fa00041118127092610bc1348b7304fe088410d821f10ae06143f58457015a018c60082490a6a1b841c048578002045c0ed8c008d23088410e80130151049e020812717f502d60008bfd00022ffc05d8b4d00de1a4459380750436087c21680ad180202d40c280110aae004c5d48b010b6623d205ac001015a300405d8b4d04421a445938bff043e1a3c0ed8ba909322fec02a80b516011a460008bff02a218e4110821b043a19040358691022e20745d48c010b9607342d9802f120626441cb875d017202ec5a6469190ae18e432086910b95215e0008bff0442086c10f8ba917b207440c28b4d0aae1fac0568c010b66222c42d87fb0586156426784768fd700045fe40bb8442086c03c80ba8f5b14d460a475d8f021f5c7ec40bf817e030c51a4691800202b45fe41898832108c16187b107c609f413b86892161000600080ad022e086c10f818903060da461041898002045c178841f0436104410f81890309085e18e8216892312d427a4189830615ac1b6417ba05205fa0b5c6470c72107c10d8411043e15cc1b6818880030bc420f8423000205fc0b5817b0fd615c449b849111da0992248c0070c8e088410f805b137105ee432800103b60bc40bf8937182505ae178800110ca076c3988c068003086c10f818302d610bc348800116ee2194178841f0436106410f817b0d76061437d817f113a0d0c5e5831d120214bc29a86ed0cba301a0bdc6470c72086c10f904882d705ec1a2816a82f7086c10f818282d70004432821b043e05ac60c86390c822ebc2e585b30f5a00ba000c2f102f61fac3ae8c1305e205ec43286910436087c0c187eb030a155c1a2875d000205fc17988570a6a146442c8861106e205c17d8397005e26b42488b7090af2df403e8b79093e18bc5b24001868a10b41788419084600440bf82f3000200bc42b85a5018a06dc28e9091113a218440b82f712fa2cfc0148af5216a09ea4bec31d17a508fe5ba831d179100061a286470c960e5c17d8fcf113a2054406883f1faa1fc428c823f00fe004c23c800112fa2dd45e485df160525f629a846115e908fe2d282210832192c3208423043e009c15684cd04f2125411f806308be24ec29a8439162612845bc493b975a16cc605475d85e21cc649b817e8d23219417886470436192c10f810f0d2205ec0c18185068a155c398852f0aa6240428c831710c217f440b801505f60e5c42b84790eb51cc621689bd05e208743258423043e051c0a48023002a0c5c17b88151faa14742d2817f20e21af4371914310021a9c3984691821e191c31c821b043a087c3ae81470d22060c2b9836917bd1d7608788650a5e154c603893b0bfa1a4400a85570eba451249dc52f021e0c5c480c21b043e060c0c283450aae2b2a47ac029212123ce270881a90cb306c5f687eb186d05fe31c817e90af18e432088568d9f086c10f86ce901f1b0c86247eb8436087c06d857103091f26584818f16f11d768ac8c068e571e6c3be46cf86c6060a34ac6390c821044017876b0b951a3e110821d001621922acc22104361b3c2ac467f80121952314c0291f522a1a21ac783149e00a45a0424b883e108c7db4159883e10642118411137d049e20c84230f9102d601483fc8083126432586410866449c09381db0082045c08a8c010732306a020c27f02b201045e189c315fd01060ed827f0442086c10e821f03a20104088811916162f3c5bd8b5717262ed4015818f148201b40f888410c523e9a020c221043607440ed827f0cfe010457c8b4117262e2c014811316c62e0c18e806d1f4d0106110821b03a2076c13f821d043e02d41258b011802293c01581130ff21e1c5b38fa7182a2dcc11388411426048c02088f0816b076c20f821b043a106410f80b515e62d0c5ab802b02260d0c59f818f063a3e9c4a381b1127502d60ed80b5023a044c21a8c1a816b00b420f82210436106410f834300862bec5b2818f063a23d47d380b5128d010e01682210436087c03681f114ce1e0c7d387f9063a089c57a8043008223ca33fc1db083e086c10e8419043e2bf45e78b85168e044c5b483431742063c36c81f1128e2104314ca13127105660ed80070442086c10f805d00b61ff422f8bcf022e2e845c2815903a2299c5a34159883e108c1324127939201f421784330c961904893827f093218e410d84190846104410f8629024e0564017826f0cfe060c0b28013055a1a5434786ab0caa1cac4dd467f8442086c008801301ba1da45e183071692148e0168b8682b3272403e842f02b20042183c221043e2d9c001845f0fe22a3403141598c52)) (q (ReplayFast.packedGroup 6 0x19040bf813b0a46030409c815b0b9e00bc146868f016201d415080a90ce209bc00d80dd06ea10de015802d15e50dd631c86410b9e022421b855900da07c41ba877d0d9a14b440587c10aae14bc0b48c150f92127c2db8c3c8ab32d542db8b60886f02243d98b5516b201c424f8fbc851b0224110821b16762cbc2db87b316220744591415b82b6030409c808901fe169409d87b30e022c420adc17f0a4604e404480ff0b4a01f434386cd023204ec110821d0162208433887b313aa056c0158b05036e2bca0adc27f018a3e9c00183170fe20c4c113826f04920a341218b48827304e43f684ca82730304291808904420874071c0e316362ec40588075054219c409c8afb18762eba071c0c5005e0194110821b043a2c6c5d880b100de09bc07140c18ab203040358069176103ae2db8fbc818305fc09d85230ab202ec31c86410b9e022406084a117622d5401681f106ea11c408c86cd0a5a0734043855716f205b45dd8345179a230418840c18c7219042e78089083e1064211841101d6056c5d88bbf16862edc2d880c082b7087c1ba8b5516c2056c2db897686eb02241ba8c250e6230e21bac0890f6613b42d98c2e82b702245aa8b570c5e056c1fe40eb8c7219042e780890442086c10f81190d9a14b440585570a5e1a545758c2f17622d540f887b3148200b40b68471129a24342d785a910820dd4075843701f3163407c46958c7219042e7880b0a5e022410d821f0d2a1cac5a185b7147225dc0a98fbc8e6316dc3d9469581121a545b0472b81121a560168c148ab31c042ac46878c7219042e680fe8ab318e432080ff0b9a05fc366807d00fe156416190cb026609e22accba5011204ec07f84cb0b4a1ecc41145238276148c5d68c170442086c60585b703ba07445ed452381fe16941bb81dc888707c45a744358442086c10e89f712fe020c4824421802a051a09dc39702750e8601681f120bd0dae0f881c485b300bc31c87c48497088410e80b105b219c4137824a86430ddc5a7417f882210641d9813b8c72190401785cf210e0b0c15784cb099e0ddc09d41338832108c099413b81122d2433d8ba4818300b47de408980020dac05d8b410182126432e817f08aa007c58b801915f203a409d8b63074209fc210832117060734044417f874200041b580bb16821974215817f17220c8431c86410a5e15145c98b830b9616cc017826f0ab2133c5a28b9f200a1cc21d0c00106d61974215817f1722030424c8221043a02c458b84a3172e1a7c336800106d619740bf8b910182088410e849901622c5c2518b9711862e7c42d80bb168210841908455027600145b1827b072e1d745c1436b800205fc5c880c10932088410e876b171905fe1b5817f0cba432a1b5c69502ff0dac36086bf0d7a05fa1b5c00106d62c5c0608b8d095243345cb436b8642030424c80010442087403b88390d2202c45c28af904fe2e3c0db843513b50c860008b83171e01b4038868716810306000822104360c8458b80c100ce1fba060c00106422c5c0608b91085e107c32586410822110c5a0872b171a1fac4cc8af90ffa0c1c291836b171e0014270875b0926014426682450cae25ac1d047fd800203045c8842f0ff91fae00080c1172210bc3f587fd970a197c42b47eb80020c8458b80c1172210bc1438b970cae1faa395c0010cba03045c8842f0caa1a5636086bf0e610dae000802908420dac57c87fd1719110e00080c108862e42190c00101822e44110821d064201dc5c6867115f22e3c0db8b4100521a543958b668d2b00040368b828153088410e80a88ce3004c34a869088af1af432586410caa24dc32b84c284eb003400486b2836b10ac80840c180022e3c00080c108f6107c10d821d0832192c32082750b4a216c0178b9f07622e2c5c185b31726114c5b1881d0cbe19745c2834309860c744d981b5141109d623d845704ea0304243884310ca00045cb847b0442087432586410cbe19745c28b8d098619c413f828701622c5a432c42d10af00043f5c13f1731115e000822104361faa060c00108ae000442b8b9f10b611ec31c82210436192c32080b30b9e219421688d7119213c406088e690cb195c208841910ae11ec31c86410b9e00bc09e83b290b700042db8b8290af000432b8b8f103b10b483847ef96821fae0e88b8686d70004014836a8fc7000c3cc87568ed7128424f8b17172e0a84058470180f644fa054c0a90d2b01043594687836e2e42210c0010442087c014842088af02ec5a0442188422be2221c1b700022e3a210c055171d0dae5fc852285b3088410e882084eb00045a0806f172107ce365842d200605ac3f782d90762401480b81f304ea265c36a81bc84eb0004498869483e7000432386390822115c7fe876b0aed07760008bad169e1ecc5c6416b82d6405c216816b08b607cc000841f08220dac1b7870103ba0b0c13a827886d7427c0b541f38002191c31c9029088505ae110821f0d9e018c57f800102d623b41b58b8682d710b40008639083e190420886cb076200bc210816b06e21a1c3af85cb0e6607cc204416b876200bc31c864102d61d6c2e5436b8d9e2714000841f08220dac3f1917108c224dc5ed47e38442087c52b8913007e2552334c29b0cd11cae0008af908c22e32367c41f0442108c10f87e304d5110e1f185768463) (q (ReplayFast.packedGroup 6 0x2fa061c089005a010c24c8c0b00de3ef205ac083181a301c320864b008601fc262807d01122eb40db8b4f03e200b403484990efa04cc3d581cd0b122dd44cc8113126a2c0a058c6cd0a920ccc37740838086192c320808300fe131405880430c82192c041807f098a02d4266842f0a2618e441285cc817f24740ee40bb81621312041c0431656020c05f80bb0fd2038c0618bac81c702243598bad00e6110a061cb2b011202fc05d81f1169e01cc0418c0b00e2010c24c82210436004c06f8b03099e00ac060cfbb090502fe32080830a2618e42e540bb81062cac2898043005e02ec1cb801b017e002c3f486b2817f087410f85fd028e0c5c2978fd706662fea041c083165502ee10e821b1322087c4a786470c822dd42aa8121147d020e0588083016b00bc1cb81dc816306dc60340838086122c04181fb169d020e021848b018a022401690910aae11746034043810622f402180b1169e020c5d6808900fa132c26780b481631c04041c0430106021e05d8b4e8107020c06083b1005e02240218bad03e2021c13f802d181601c404180c10c7219042e58409062e02c4595800302661fc40e68b75177608ac5e440b18086020c060807503e6301a043c0430442087405880871655020e02180f901762d3c13f80e31656022431c8221043608743258bad03e2020c4868989133207345818b75018600bc51c827304de24ec4ff8c0d017e044c49a84f08187010c5d6808901f202ec5a7822103e2086c041890d01c62cac10e8989148221340e68b7504fe26645818c0b00d618e432085a50b96120c08980c3180e27fc13889348107022402180c101f202ec5a78bad03e200b460580e3165601ac31c8221043619042518c0f0efa1eac0998083118a032c06682af099e11f448785cb0d5a1b2434486548267022401687810fae04ca07cc04301c62cac0438043011202ec5a781f11759038e0218bfb0112107c110821b043a087c05880e30036007400980bb16ea25b411f8b03169e2eb40c781f1128d038e110821d1fe5010e0608043011203fc03e84cb0176169406285c7099e038c5ab8b4301222d340f98b5281c7022403e802d016a1e1c4308baf0822106420f8423176e076c03e86470c9605ac48a8b65126a11e205aca7d0f65010e0448221043a010c0718043176202d407c8089018202ec5a1802d0f0e2104250821d043e2ebc21e84390a5e117c0b580050016051a09cc3170d0902d602180f9016a12845d840f980d62ec205ac0bb0169021e0438434816b010c5b280890182010c5a1802d0f0e21344308647083e086c20c86410846104410f86bd016a2ef407c8bb70aaa14d428c897502ae28da07ccc15080e2eba05acadb1761010e060821d0272010c034877f0faa02ec05a813b094203e40ac8b3f039a234444e415989420224110821b043a087c0f88087131210d44cc81cd05362df457a88d9002e0ac209dc06901122de45aa81cd026707c40e189af074103e603480030f4203e45a38b3f16aa3e940e68b59011e09fc05440f980d2022410d821d03e2021c4c48999039a2bd41838b68816b030409c80b50085021e110821b043a021c4c480811219021e110821b043a021c04288f8816b02ec04480b516aa07c407c80a902ee10d46148287179903e605d806900fe09fc099829b01f212a4614413384fe1af4044821d0832108c10f82ad179a3e9c18b81490a923094490809107622ffa05ac0bb00d201fc25080b504fe04cc07c83e30176022431c86410b9600bc1cb83b1027602442d987b3169904ee5e78159060e2c2a07cc9bd136a044c0ed8159161502d625086bd11661fe44888841109a01a410e821f015205dc60a8b670a5e052418b80b517a227b45e78113210102d622f80690112088410d821f1f4e08a4143824916b2018c0f88b0d129a00fc48640a98cae230a021c0b5027202240608221043a02ec0218821165e2c443b484ab0f66213442085b3166210c436490c50caa011409d4043818202ec05a81390112107c110821b0832108c208821f00862b8c5978b11163e1da425581f10f66000c42084710b4a16b42d985a70fe200bc59883b1164e114c5898343039e0c744398251049a093c4a3890705fe03e421d4043818202ec05a813900ea02a402182d700ea088410e80b10d2202240608001083e108c20887b30b4a00bc1d8824b04de09b44b3404380ea02a400d8221043a02c4150869104fe02ec044841f043610642118411043e05fc0f8815b07622fbc0218bcd15fa2dac24f818f1299010e036808903122c24580849f0085062600089cb093e2f9a0bfc00116aa2d1c5ac8af300e2127c4e540b5827203041cb80b502b700bc06287871082213431c86410b961b24110821d16461a3c05882a117de42045f3413ba1022cd205ac397005e03143c38841109a18e432085cb0d9202d4110821d0276208459782c3218a195459a85fb210104ee1cb802f018a1e1c42686390c82172c2d2813b165e437c2678188827701d43b741398176022401680c116a62d5409d813905e62d6209cc089005a00ac579821f0442001402d824916922f545a38b5316aa04e403a8b10827702240168b4900562bcc5ea8b4716a6030420c8423043e1a4458884a105e60ab45ac828712ba054c21a4139850e1b840b940c1811218e4110821b043a) (ReplayFast.packedGroup 6 0x56e00083fe82b300041db415780020a920aac0010a9503ce00080f282a70004151413d80020ada09dc001202504ce00082d0824700047ce412180020aca07cc0012239038e0009116819b000488840c58002099a061c001115d02fe0008772809f000402740bb80021e4a05ac0010ef10226000864c810f0004214408380021174307896f0a5218b4201406386d21b6c38340558b620e6a021c0a1133900f603d828e807304543c2402f8856197409f4001800200f46104001800200e420c8043082200bc49b83b280031044000803d083e010c1b7821f0072088402a842b0c72190421180630b9e172c36486550cc209b41228bf280c7018c31c80010c8e00f42e385771261018e208803d0c721d9c27086a90072192c211807d13f21ae2021c0390856010c3308655008600e4012866108561b2c36682d906060c2c7e24043843e00e41108055007a00043238639083e108c0218577016a098c041808700c6022205ac21f0072088402a842301470b0c40040838c7200043238577043e00e41108055083e108c208837104c6020c043c9c515fd020e044821b043e104a031c06302c605744a240638112086c10f895902aa27c2021c6cd007210ac09a403f850e2a1a01ec039085600f401f8fec808316c4243403f8cba00e201ec0390cba00e4215863908321904208817b0d8a432c81485cf05b900e604480b5010e010c01f84bb017606dc051803d0932123c020845f007226dc5778af302662fc404380bb036e010422f8039136e020c044803d00861264051848f0176087410f8c150a5e2cf40a38b0102260e6201cc089016a00f402184990146123c043803f097602ec0db821d043e001401c8aef01062bcc3bf8c1503e204cc803852f039a2bd4010814915fa0c5c2c48fa68073001c020845f011202d405d8221043e018c00b801504921b3c22c845b099e155c01c867b150a05b201cc043010e122c01f80bb036e10bc01e8499167e2d1c05f87f9107e10f4297870d007102fe4398b4d0103195c09e4041807a022405a8087008600fc25d80bb036e028c0208499043a192c10f80bf010200545b38a6708722c4459f883b039a1f5486983971fb2070c2d2816102a6206c4a08983127d02fe01e80430932028c04380bb036e020c5b34081811202d4043803f008612ec05d81b7007a1264211821f11ee092405f8a6708722cfc4208b490f122f540408873169a030632b86c1025d02fe10f8423010e010c01f84bb017606dc47b8249007a010424c80890832104405f802d08722d244208bd50f122d1c11483170be6434c0888885076502fe02180a3007a12645b340b5807a021c021803f09762c6c04480bb036e2d0c0168ae901461264110821b0422087410f87870f0621043fc80b515f602fc031805d0492005c00a8ba116ca10e421e8229060e161429b83bd063e048c5098281127223c40ff81fd09f6206205fc03d010e010c04480bb036e2d0c01680a306f902d601e808900861264051848e807f021c0518043007a1264044864b0c82133403b8671007e123c57d403f807a021c320864b0086133403b86710c8e010431c80b5017606dc04180a309322d9c22f877d0f821dfc8038c150d66001c04480bf01822cfc0f884590186133c01f80cc8183117c044818f018607c406040c388be02247e08168818314bc04381b7008600e4386848b08b102fe02184990146021c323803d008218e43258641099a02d403b8671017606dc0418c150a5e1df43e086b3000e022457a8af30a6a07c40998b0b02421afc0b485570a5102ee05d80430112028c01e8499017e2f545ef40bb883e108c06080bb04c903068a980a3007a010c04484990442087c03180bf891e2c1205dc087008600f4020807d211d028e05180c5010e23cc5d740a3818a021c03680a31046206a051c0870146021c1bb8768816b006c0f040878c82021c3258043098a00f40208275012a130a043c64b0c82010c26184c50f6e106420886bd0d820eca041c4370111020601e8043093202245a38a67174100f6040803d175a01b404340818112088410d802d17b607445a7403d8106010c3258641175a00f42628c0b0fd216dc13a8457182d00f601e84cf0cf2020a01ec0810c82192c021803d098a02245d680b5169e19ec157807d224e09e205ac6410c96010c01e80ba810319043258043007a131404185a505162d3c5e486410c96010c01e84c50efe401c2668b2b010602245d6813303e207340668b75010203a45818015016a30342da8c170cae270205ac419043e044c46085f2807b02d460580a3007a2eb2051c4e903f500f605a8c0b0efa1f043bf900700061fc402180890442087410f8b4f0cf607c415780cd017e09fc05188211792089c124803d00b62c0a01ec249011200f45ed85e302cd02fe03b8278816b010c24c8ac48107010c24c8089016a2cac0418b4f00e602fc60587e903f61acc2678013160600ac06180c50181030e04480b51656020c5a78073008602fc3f486b300262c0c015801b16ea063c0fd84cf1816126410d821d043e253c4a18bad036212ac4268482817f0c84041c0b51656088410e8821179202d459580c300ee02fc359827f010630345d6806d011200b405981dd1f4e0e5c18b802f0326171c5fd839f182d02fe06180b51656010c03b80b30146)))) (q (q (ReplayFast.packedGroup 6 0x17ee30a8c3e8bc701cc13e83c7027917761b4818a88330c4c20c89aa883f0064611846701ea107c22c40f581ea2bc2288c06b0942123a19cc3390a21172e1288228874301b41d045bf924206522d1c0290ead1046035841088530a5c214415b8696056a284c509115107a600c81e8842701c4109459d80e220b21e1c00d0785100e2a9840285030aac140423f81b608fa0fdc5c503f5018e32780628b2b0e2c82542d58a8a0b52193c111064d164615a88748a7714044c144f9803e13e212bc01704ad0ade1c282b68a470f3c29144798d8a11e221ac5e90869033e08b80ce85471664151450f92ca3fda085c6bd104d015e28780570215142e0bd80108a13009433084f30dca1a7a222c42b0889138600b816487f3001c00583f889b7135c74843f981ca037c26d83f92139136e00584e12145135e005817e898b128c03585b11f7911b613681ed070a091a0a3c591028d0fe6285845086f70dec3ca43f78c2620ca1c7c3e9009d065635e8657032a19520e7c63b0c8613120cac6bd0e92136c32b86e7071e065400683d1052a021c1d7873304fa0fdc02741958d7a1d240548825085e10c40e781950c3e0fe439b89e70b950fe60e780a9104a10bc218819507f2195c3a4869b0d7a1b9c26d838f08d906560ca85e92039073e35e86570e921b9c054869b0a12209421684310a76003c26d838f0b2a135c0e7873307e61be42ce836e839f0f241f382fd039e0b744b345958e921af40c581850b46165439986b70361165637c90ba8a77165429d81950dee182229dc5e90c1a022226bc6bd0cae1d24373882509ae10c421685790b2a26c437b819489af14ec4128431085e02a426b85e90b95135e32b87490d361af437384db071e135a2cec6b70b5d14ee32b87490d7a1b9c26d838f0c661d84385871289af06544b083ed08db0f2429d43a38c1e16fc26b808883d311b40f4859d00b905561d1836102a91756306857b0c76173a2e4c38305fa1bd40af827c8b8f10b47f6435786ce0d5c04345af86520cb404345ad8026082a2d4c007083e116a2d3c6c50a59167e2da872f2291162e2c2912b1c8d054e043815304bf097c11b41218cb61edc090904c8b1314bc7e34585885a38fa2bbc3af010d010e164807904f2010c07045378c6a14da2b9c07302021cb22afc7490ce50c1621883048437197410d45598f4220dc047843d0396252a2a5c431001e10b412e453b8d6e021a29bc4e52229148e39391328a3f045c366835f0a3305541884507895e022226dc6bd0cae1772256c43112d5065635e84ac82ab13ac0ca403d807a01ec0aa84db13f114161a0817707a626a43764033934e42ec01944eb879240f407684ea89fb127c7d9848689f701a43ae44eba2ae021a138c6bf0e4e09c2270c5010a1e037a26ec34502d9133632787070dba0c42261c4db0925085622d80590489084e10a821312d1093e275824e897718342e742cd859a2a5c1f9824689572ac412a80868497019c12544918c2642aa246c067005203a4449877c891707bc2ab818a88fb0c9c27e836113420c54146824688f3001c22bc567088714b421bc52908ba25bc30785e7228e02220d8c3c9036110d630784ff011110a6148808707da0fdc13e442385be1074207813a883f18540ee441987ce08f411d83850245104e18e85828823128457b440981aa082a1aec31306ba0c52203d04d0d3a1a9485e44058d8a14ac29485bb0abe0222201c6c10cba1bbc011811120c605341e785f8841f083c85e860f0976007c248865901ea13cc2cc886b01110ffe27080cc86bb0e0c84390d32242013a186c11506ba0eac18643f58042080c11d823d05ca021a1e9c02109190f0e32883c2820b0bac08243c384f609e411e910105be0a321dec45908ba11942b7808884d70e4413543b7a202057c13c437d88b608840c2819d08f10dde1b480932156062a1bac9f51371043606e810d01c90dc689e836507ea060a1a1c01503320c8219dc07d02c50c86030805b0a1e11ba18fc5a5061d0c2e230825114c90c1e327856b00c62a520a3c597028d06f60de86d50c41020e32780830a590c0e32782fd15010b8e03485c90f010b761768385010d04b61e483e702590b663af86aa85af0ecc1f4827885ab197435f8bc485a30f9c04342b787ce048a159c3cf010d0ac6007861d0c2a0612000c001134d0a9635f8549100d0a8e2f7828f8a0e0222021c50b00850a361e483e9010d0a06161827d213e0f9c05f427593f219644bd80bb09210436282810c84e701a449242718a3e1bba137cc9108c23cf2133cdfd1c0636e46f980911b91098e30a86170d5d097630c81830af1093e26e8088849b12fc22a4209841208320f0c1130046151c0f041e587de013a04bc00b000a06640a2809707a60792125c1cd074108fe1b48571085a117422d8247048a004402889b90b3e1a9c3844221821e06640c2421f84b60974043421d8a521d14296421b8d7e15140f04211882a0e2c2f941ff8b2215ca0f0c1e10a5107f6280850d1ff907ee21385bf011107ce18a8311207a0f2404340cf8c9e033c2b480828003000416a41e18002162a0afc00102bd0776000853a839f000417141c38002189a0dbc0010d1906c60008644831300044ad417f800217520bdc001067505ae000894882d300043054163800210120b0c0010785) (ReplayFast.packedGroup 6 0x2ec07f44938926125426c85868ce31b3408c835c8a4f151435f852684830b0c12045f5827609e4871840f055904ce366813289ff0074804413386ba1a1c1d283ab024604ca231c7f1108d0b5632e86bf0afa17d42f582d4889b118c22684ff15e1141e351814c898712cc283407b80f6130a324c6bf01290c7e54a856b0a5e0c7c2d344eb909a13aa31fc46703ed180625484388bd338740168d4e8b9b1bf488c45bb805a352a2c3c5c10b7515be01488a2851f116422e856f051d00f625a803d08a9153624f86828a730ccc8314523885a44aa28ec3ab010d039603d8701051613a42f480e5040a1732067c0cf0ad2422c1f190cb0439134e328864f0c0112e676e8e851dea0244718447d8972018c250806b090511e67608e6d1ea202447c44469808a193c874442580e201bc65643a1874a0e82210c02d0d1d0f6635586ad07a3186c3b343a187a209da12fc0170522097a0bac17501b90bde022864f074a19c2170c01502990a160cc8420842b011404141c1874a01e40cbc775010d059e32486aa82bb01940bf406392c6195c67f86570382018c170846111aa335c3488d0b1a3608540ae82510866065c0b3823f1a55065e32b806305c2065c68d42158cae018c170815d11aa070466b86911a160c746648461086614bc10a41c180c60b8423088d504a2195c21981c10a5e1e7466482158a9a15246928d1b13fa26e20e0c6571a36194402281c10022195c695821508f20a1210ac6570a3a14e468541c180c60b84015815d08c22354128865702ce134c685416780ca001418b8045063a000c66487990849018e46a8657008a346c2918d0b02ce07046648015126a019467f86b700c611a4016878300061e1c3fc8815106e1c8c2c1843b050a0c5c22f862d0a92114c0a6878d08b1018e32b8cff1a36059c2918d0b11aa161c66b8d250e461e2440b858308fa34ac2b880628383195c67f81c10cae148c68588d5063a059c2f082f7102a20fc84441c18cae148c68588d5063a059c68d8345048a34ac12488730c7e1fe422f873508b6159c14241678cae346c0228167199214d414286b30105059e29786571a36193c6958cff02ce0f6466b41678cae346c2918d0b0d6e33fc022893500ca005446a802d0f021e0c3e188130ff2160c18b814d0296072c0c6821519d2059c17d81c107411ade32b8cff0cbe214c65e42158332335c1a282151a56159c6928539812233a2291c65719fe147632b84d389ce34aa234c4690a7111fe022864f0a56195c189852309a511f618b88d50cae01143488d0b063a332400a9044874f16bc1d3415d91aa0c2c35a815d0cae23542e58d1b0a5e1adc69287f91faa1fc40cb851d08fe000a0cbc65f0cae00a465e885319fd057632b855702ba00a468d87e51979057646a84610aae172c3f9879b04a201240c688d50b961fdc4098657008a057466b8187068a0bdc685869119fd057632b896311aa118435a852f032e332435b8d250b961fdc40987f91faa1fcc3cd830b04a20114327802b149e012423f851d02ba34ac17b8d0b08fa33fa23fc0650932169423f84951a411ade32b80450c9e14a468d86b38ace34aa0cbc5cb0fe61e6c12886b5032e14d414286570b0f335c0678d1a85c3195c62640d3800a018402d80d305c2161a201c33308051a9652c86a48d4f021c4ca82bb04860b744c746a5a236117234dc0450d351a7603e817e8d37159c041468980f20b2413c86890d591a5600990088d230d7c0f941e783ce17b449e44d382321b3429484d30dd60e2437d899a8d1f0114327868d8efe1e1c3fd84eb908242021f4c4eb06210ace1f482b2814302847f04687870a0e2c269467b8b2615d2320c40f0c8119e610f82428ce7197c549467184ee02d4189464da1a21ae2325c3ab064e021a324c07d04f2438c34482e9119e109c1564647a10e206c1cb85a50f7d19167198e870f66359a273c36103e703b4022864f03e6455c18844018802091a1d3c3a7157e0d3c04344d1808a002c7ef84f915b213442cc84e701111196232855d08b503c60368029130e03c2320c2eb0e5918e622c84cf212518666a580711ae511c62388d3f09b700b426d45978b2e08d2307c3912271182e3058f5b0b6e3d3a305c5b30b6a3d52302c24710aa2004207836e89b700a46324471805a00ac62742f58052267a0acc3450c09011632e804509b60564089860b0c8a0464307831d0c721864320802d008a001c005806d03e21e0c3bf8fa70ff22054803827f10e609ec13c8249072e0abc17a847101960d140e581cd01ce09140538cf68c8b011426b865f1d9919060ac8117008a135c71e415989ae0114322860f1d221904789800b02b23c5431c8619022a22fc71e46458c82135c022800b0cbe3c4c76681591e2a191c305831d1d221a2c40b8f1b0c8a0be2323c04509ae3c4c00581591e2a190431c8619021e38f474885b31e3619143df87db0d1519161cb839f07763c72320c4d7008a3c5a31cc0450c9225947894627868a092410b461f89460ff230cc04509ae35ba307c0450c1d185e2e58acd0ff1184e2ab89708c1f135c78243bb8c9e0eea305c04509ae379226ac3eb01b90eee559875f07761352052c0a502910b5e16b827a8b7716ec0444609895222822cdc6e90dde166c85d45fd8ae2223411081990c3a0822275c4eb0629)) (q (ReplayFast.packedGroup 6 0x141a253cfa7062e156202fc01500bd01ee25b807b09a1129600c816488fb006c804445d89be171440d442580f21dc20cec06b1fc502c608c80b108a614e40ce83cf226506760588453054a1d3c25d40bf817e00bc0ce4411882e0b94204c3b304ed0f6620f8c230cb2112a1e8c2c312362004868859107a21ec20cec19d1d750d7e86883d8833b067405f823f05ef0bac2a9909e84db183c13642cb86be427a11fc937017d0756002817e81b306d445b40d581260da406d888d0b82187485740c1833209b204cc6c9013102fe0ce813101aa144c06081d505ee21ec755815d017e036420d82cb0bd102fe06c80bf1a9e17a411f42e98b623f8a0eac0d50182067409882f708120ba475c8981093e07546a8806f090e21343c3802d113e387a174c13105ee10240ce80d5059610b4174817f00ea112c22e845b099e117c2088ced19d216c427e42e983b60ba2204c19d018225ac0068280880700b420d43ad909a1a4a17bc0c1033a22dc17b819c817f0b0403c87b521c625e405f43a1875219e2060ce8b01823aea17bc725050103060608eb0851f00a411fc06f0835087e260828e8183067411f82eb01aa144c0ed819d02620304753840902fe143c41a82c3213e13240028ceb0bfe0d1412484a1042e17845ce8dd1062e14bc10f814a85d301bc0358d571ab61094184837f0a6a34ba165c7cf05961ee211fc42d01aa067409882f3047e25940ed8ea71d923564204849f0bb627a45ce858f005200b429a831718e2389c6e8817f0586025a11fc2e90d9d087e282860511de0df20e8c3b1075a2b0c161824304ee0e8410f859481ab0bdc75b80d505ee3abc0ce8131035611f406c8e23045e3b1411f806f00d635540e88ce6847f127c20189e881b310b41b4823f000a0362201c02d10a6355217bc0d5033a0bdc26b840285ef067406a84d7060e1b14218813108ae129432a896505ed129633a84a50ca9100e22b8eaa85ef011470f8eb90b5a3542153c457008a40a206acec701aa0a9c75d41d98c4e0762153c19d05d606740988eb11d160bdc75382a712ca356403784c9106a0924675840304510a9e18e8dd10d7e195c2a48453054a0a9c2be42f7833a046428c86cd08620bda175c4c9213e0b0c16586a50d55074616084a68097074416080790f720bac02580108c4f0b0403c913d21c602fa2f5c075214d0bde32a835b069e0b0c26482f70d4d03560ce81310b7a3aec7648eb10d92026406a8e2712ca16b46ac45bd886220922a1c5bd0a8516ee16184f70c09108603784208b5b01bc016868c899b093c4ca447f8666152423f41598992056484f44a7848616b403986411001123e3fc881513a608a2147c24f051d1026216806500de01ac0088d5919d6006c3da87b90c4e3742201c4a10e7d0a9e2f582a6837b10c4324419d9d3600bc09881bd1d3a3a6c2018e931d22076c216896b1d32127c18485351b8a067470c84a718da123c288806f19be10246a544039d2617f474b42d588ae074e0228654837b24dc16a8e7f1d3606f474941b7836e074a0dece9103b604c4216896b20523a6424f81bd0a6a37140ce8e19094e31b43ff848f04fe01940378402894f24d426680790b750b5674b82d5045a3a4a16ace9b1d221b0c16a84ad1d310b5616a8e9288071dc46a54209885604441bf8402833b15c430384a712de2acc0ce820906f90d8e08a83628dab14d418445fd8d360c12266c93500ca27a2253c5710c0e17f44dc41bd893e2e9c45285a50aae06f2204c01b08110d8e2b88363099a171a105c01b041510de34d83e285ab159c06a8437094d08b616a822c8d730e5c13f827688fb0e6475143f38ad21ae2174c2e90daa0c0e007900485d3011435e83b1036e0c4c03a831707061b8c181832d0e6e0fcc0af80870b4a09dc174827f0d5a08ac26787f9109611f236ac6cb036e003480241b7876206dc18940998ad20262367c1d3008a4012096c743000a04b411e45538cb2154a0f9c1f32009154e161841f0d4a1516121859108d9149e2978194812f001403a8199012e05140a590b704ed0dde0c190fd030d036612380db111a15c42e0801101b218741bb41319d6a3b0c2918ec3005e04c2273c42b09cd04c67428ec302623ad21d3c3ad074d04c675685530a8a3b0409881db1d2a149c1678ab30ff2354c3678e21005a05743c146cf8ae20dda2b6c42d09cf139c7f64553916a3a521b0c6c706c20fa22a2c22f1d69149e74a8227108e09fc6728075211d14160cc81a300b22c621fac5af20c507de1a0817703ee016405241dd8cc21aec2a9850481eb0064233845b01ea15b40ee430d865e0c341fa40a58aa6029445641c181e60eac0e04465802e0002226c7f9108d04c60988eb4860f1b1421883070ca910d614f8276845b149c1168465086a117216ac5670aca157432e854505aa113404446b98d7e026608b8437013104c675f86b9042a04c235cc5671d85033e08c86cd019d1466366851888af1b1422b40d78ae222342fe80d7044114fe29f84048d6f16f449e44f78112093c27b46b38206096c02d46a3863a1a12348c8cf0d551a1e2d885b71d45061610481848c371b1429581c30b4d173630d85cc8353262c0d44509853614222fcc3d50bf117062b8818a880b1b1420285c10a5503f61e780fc8d070e7c17c44d98d9a046422140ff8996) (q (ReplayFast.packedGroup 6 0x38ac2b880d70b82134c1a282fb102a205c425871b13da377a29cc47709b213342d984130ac2020c21685391ada40a43af83bb072e1ecc71d8571068e134c786453988ee13340ed84d908261584041842d012240a455984f7077618f43a5862107ee14e42b880d70b820d1c1a28809117114e6216902912d61e5c29c8e4488ef136426684131e0a35bc2d98561010610b48148ab309ee01141dd874b072e18841fb87b31c7a22342e084cf068a225c23b454192d6394a29cc4cf0c260d1a26cc413010610b481483a1077513362098561010610b48148ab30ebe0eec27b83970e9618842d283a11e2e35d43d98e430ae20d1c2698f30874340f416183a088af10b484f817f099217ac3d88179000a23ec1e1805c8827104c22b81db0b6601c4531845f09fa04b421686bd0caa17ac03144579dd2115c78d44ab842223da22bc68b0f1210b435e86e1012a00c47b988b10bd1104e04184131eb110d6161891b086a19e21b8c3710ce6021a209c457082610da21ac3a90869104e0418eff0d7a020c1cc8071085a02547998f930bb61fe440a858f02fe0b0c2098317012e385222bc071085a1af404a8457099a12ac2d98d870d16298c22f84fd1482394a255c071010612ac72844cd80e213342d9809114c6117c27e8e78899b01c40418e750957020c7c98da9005a1c0a23fc2490885115e21b868b1cba29046c8443781063dba116c071045910067e686d08107013404143f38056322a0cec5b703390ca619483108553007415443e99cbe0e7c70e427184e23b4210bc1130889064e3498849109a1f5c40988e4825b12847d9869281a7005c85f825901a6004204cccdf133231b2041c3ff0106064c04c85fd025a3cb204cc083032610b4364843707c6431404c8f2d008a0b3429c90690955020e1ff8082819f01f449a40838106033c0c98d73032605546d140cf8326020c0678119042d033e0c98083019e0464366815509b20fa42ab83451cde05b405f408383260ffc04185fd1ea5020e0c983ff010617f46d1408387fe064c20080831c62064c1ff81170999020e20083ff0326020c7208117042f115c796408387fe02fc041839f0e2a135c84f82c30992115c1a2838504920bec40687f1044e09fc13b903d0ad20dba041c40107fe02fc036819301060ffc79783ff01323902041d09f058613241a2824907fe085c2218acd07e602640418dba87e70ffc1f98e7081070ffc04c808318d5110e3fc8815044e1ae417d440187fe064c05f84431da20ffc036802d08fe3bec1cf8783102a3be417d85670d8a0d1420044cd88ae3be223fc3ff07c61a6c77c444383260ffc05f806d005a110c1cf84cd02261e0c40a82fb05f20d1423f831d0ace1b142008de8899b0ffc05f844303261332221c3ff0326110c02283e3060a3e42266c457073e01b4016878308fe4322221c19308ae11fc0b685570d7e110a23fc3ff068a427c79643a7874e03321e7c31d0d050e9e43e80c484e30c746f440b184e202c2196c1f1045b0e7c2db889081070f8c0228082842b0a642f94193842a08b426c855d0232064c1d386b70999064e21680810232115c36683e909b2157485d834f06b61a942b28417065a2c840c983cf0dd6150423f456588ae1a9a15dc087057619e216ac47b0c950a9e6bd802d1c91085621682d5054e08b416a8215085a1b248628099059a14e684f8aa90991085611682d5013210b48388045042a14e435b85650b750b5621686f90d8a0b521eec5b70dfe0e7c42488130f220f72096c12d05d51bee25090fe825b196c14d817f058604b484f46f9845a06f417545698ad2045c37346a98cc2107a2a1d0510871020e2a18082845b17f41f98e47045a1aa424f8a271af108b61168f1a8d5310b43248f368c9701bc30c447f849e1aa21bec96f06f902c623f80b081ff03fc2284641874a192a20cc2df0c810fe602283f887ab1b1c20c42118722084201ec6590079035e08780d6814b02940bb41dd83ee07720c8c3d503211ace32b87ba84e3046413841f783ee0f4a339c0130d6504ce08c81328c5b19d403145fb886219ca1e1c5010bf5002600483c28a7301143164111822214e237bc5ed20ed0c9e363832686fb043c1be46f589422632373caad08b613241e880590309143684f86a5037503861cf88970dfd027604e8c51005a319a04ec02900563502026c42d123213bc4f5807905921ab407082790a1a013404e899c8dcb044c04d46e38a5e217a370c04510511b7604880be8d6b0c7429a86b48db716cc05f40d781ae24d22f7c06b0bc515562f785548d9f1e2427545e38f0e21342508c1f0d25129e14384a9094d15de1e385770bc51a5e0338d16837f01140df4627808a0f8a181c045060509c622982a508fe14e41998270810724d436486970c5a1b2434b80830aca13da2a1c6c90a85183e28184f08bd334542f48ca08c0b057c4ee80868bd301d42d645bf8526021a2d6c42d214d16a63ee852f08aa165624c83fc836f1b2c0db457d8d7a16fa2a9c5a30f3e43fa253c4a70005149e14384a921710eb655e84fc85731e1c1d6429587620a5415c827689f30ec456142d380e201b416940bb803e02ec27c4519808a16a2021c4e900861c0228acee3012238ba283c06900da32ba282c5271bbd137e2308b6689a3149c77744c187fe358a25dc52f0a2a) (ReplayFast.packedGroup 6 0x35e05f804b0106327c78b8ee700e2020c12880d7159a0b3c6c740d7a13e0b0c1a284428097035c096804b119a3a3a0f1c06f00d632ca096c04b0262014602886a901ad03d629a852481af012c05f4051825a035c07a81e301060e64025842d1d2e02fc81485eb00a23a7466f89230249078e06b804b1d3504b606b804b1d2104a603581258b6212840968fc900a903d602580f48213023405e823081eb197c05f40d78096233405f40d3808a107a025c04b01a6197407a40d3809604940948f2c8097035c0928f09021207bc09280d71e7e076c21680d51c9e17ac683804b1dba014412c80d31b0209140c6802d03e20d14171404b83de049406b8f3f03b6088c0f1804b1b01078e09280d71e7e07bc0ed842d0bd6341c08480d51c9e00b445987f9045e22c47a8410981ae04947a940d783c607bc0928083085a084c1cc80910bd604240fc821f01ae03548148de919f63cbc29a825b873e167a10fc12503c6042479682571df104260f1842d027e087c109822303de02440418399024a013479681091cdd094e00a84ba843f10b40f190708427078c092842d027e3daa0fcce4104ae38c20f1c12503c607e432f8ed083f3049404184c904b23b9425c80d51df1078e02281ef024a10b411185eb03c63c5467d80911c823cb406b8de904e214d4379871a83c70134022842d0bd60b4c09281ef02b2427c26482c302fe0c5c18e83450492096c00284430f06087c04887350a5e07e42b08ab301aa0d5c27b8dbb03c6084a0fcc04503f2383a10fc0451b1a37fc01680971cb1084e02286570aa20b340a68339067e0aea0fcc317002a052c0a6866f0bf21baa0f7c125010607bc0948f2883df020c0928f29010604947a780831ece07bc4668ef483df020c52a87e71b3e0e6484f84c9058605fc0ac834504920c5c18e84431c161e0c04b802d1cd5049609281798cba107a094c41f0cb2119c22c8c050a32116c4f583d9213e1324166864d116e0e1422b836e80a3020c21682c502522142025c42d04a61ee43da804b00a2060422d412982f60b12092c04d024a04a429188cd1e1d05060ca86e30af904960bc81290282084c092809101060e642d980710d161f6c40b88ed03f20e7c0e482fb03de0d142e0858a824b35bc2d980710d161f6c40b88ed1e3a0e7c34187bf038e38f444680d7099e37940928b44842705e40a081291e36005c2168083073200442d98a6308be01d40968d0082f304a404181790282087c1708d75002e10b41098317101e020c79a812b073e1a0c40a87d910961efc37f88bb1c850b860418d7501063cc404183f6843f020c0a08f328427196c36f417982820fa20a1c721099e1f1a0a0c8cd0253020c1dd832d0252182c0a0814300e210b47878a6308be13f44b58f0c8287020c78541418776020c094860b065a05040a180d500e210b4531841b08be13f40bc896b1b0905e6216802d0a81050e1dd832d02520504041860b00e2298c345845f08d6361c27e8a411eba04b432b8e5506aa246c15d8751043e34320a0c08300e2360c0a080d51ca200b452089e902e612847ab88351a1105060418f5882530cb41dd8141028605e4109839f14c61a2c22f881705f6020c1cc80710b661f6c0e481ef068a1704048842d09fa04a2109c09103f3392444680d7099e27bc6f8417987760cb40a0814302f235e41cf80910b66020c1cc807114c61a2c22f87db102e261c10981c903f20bea0bcc3bb02823cea0a1c071028605e42db839f05c2223407d8571099e117c1a390df025a210c42488370fae204c3c8843b038e1a0c3b6871e85c30e7c0418d7501061cc4721417981063cd20a1c0831e650506196808307320eec21681790b6602440a0814301aa17ac1bd8cca82870eec1968179028202440418399086e042471c4141812216cc041839900e20b8406a83c3073e298c345845f0fb6205c27e812d038e072434182fb06360c7418c83df02860d3447e881f0a6605021e1c5b3085a17ac66d837b957a04b2170c43705c107e61a281ef00e207e4063908d168a150c2ab85330a62126c0c58b9b06f50b8604882e0843f055c10f869e85c3298c1e18e7c82f3020c1cc842d02f236ac444839f05c203546a281930bd632ea170c0831b5105e6041817910da3c041cf82e101aa1912170c0831dfd05e6209817901aa020c1cc8071085a0f741cf87310bd633542508693134a1cf4424852f091e1f5c18b831d038e36f40e582e087bb020c1cc8071085a39dc016840282f3020c1cc83dd073e1cc4266810986aa246c15d8417085a17ac286909f02fe0f0c3738109000a05e2266c0831ce9104e04185b707ba035473b8071005a16dc0418399085a100e4f484a10bd634a21eec0831f2d0cb604183bb10fe0cb478283e91e3635bc34587db1e3a0e7c3df8e3d111a15c426786bb07b90fa60418f16865b020c1dd887f00e2104c19680d507d235f42018e4a88ef01d40bf43e987d2364c21bd09f073e0d142e943e981aa1a2c40b8a4107d21c3a196c3bb08263d0c21b8e5d065a36420bcc17900b910de53183c38a1a135c1e186e6865b01c41968f74882701c40418f711b1e3d0421b80d51cb60cb6369832c87ef0d1c0b985710e2d0eee2098083085a133429c84d908ee40a41dd8397085a40a42b08ab309ee1d7c3a5862107ee3b2c0ed85610122))))) (q (q (q (ReplayFast.packedGroup 6 0x6260f78cd282d310b41bf80d707fe347a065c0cb02d206240518d0e8313062404880bf085e0dfc6714189831210bc1bf8cd101da34720c4c0a31a2e32dc623806f00521dfc3fd80bf0fba27b429781951a3505a668c80a38696028a065c0cb01b3343c03a83c705263d92065c01502ca032c36e82d9019600540b28e6119a2350c037837f00ea1af432880bf106a399424f89ed0dae18bc4218849109a14bc44187d70bae0c5c37784bb0e760e5c192854c819734646cb83c70196398c016801502ca3ddc037877f00061fec41b80d91efe3e7c24f852f090a0ce426781bb0ec60aea06cd04d02d23e02065c19906aa0dc2060c3ff009500fe03180c10196033c06c803f07fe06246cf8091047d06260bf8067005a054400284a705e611e206cc0d9007f0ffc6c68c9d00ce2b343fc82f3007e3da206cc3ff01b1033606282b5057e0334312837d010e158c1d4874d0746160206cc0d918aa0bcc1218da081b3019c19f807f18d605fc28782c302b200141be8801062e18ac4a840cf819e012a065c18901b2362c7af8067005a10bc03e877f01363aac80387d5193607c4074848d0196133c157864681b30dac06c83691b2e02446a8436980ce1df43cd83690122168c637436b802a059436e8f76831306246c58f5f00ce10bc03e809b19362b343fc86bd04a2211c04a8f62831306246ca842f00fa026c35e809518a63664121c46104a2149a0c4c24306ca10bc03e850f0586423c13e827f075e0dac312818886d731a44cc86bd012a12a4732436980ce0cfc652436580ce328c19fc0290fc5090e00a816505b23982049c01502ca398404983690e81030623d80c1025a04ee02881098ebe0b0c2a240c180c603040848f6508f602fc0488f80821303046cd806b0a1e0b0c733891b0c4a090c84f8159027609241a28317001a1af404a810908850b6616182430a1e189448d813b0cf20cfc04b40c188f6030416c8d8b1ec202fc01687dd0c3e14bc0ca8f6285b311ec05f84a10d8601ac0488d9703e22904426875f0376133c2468483194a16941d087388183030444f8e56818311ec05f86c305b219fc1b2809306d218c415a8377072203021b2c4a100d6398c2d98ba70a5e065473289ed050e210c426883d0ab10b6632b88b685830cec05f406380c60b0419d80831ef50b06041843106760b04814406383c2018c16c836b08f60f8c1b281510586051e04186372036051c3114365858601fc3648083213e132442a8345049216f42fa815908860c5c41f884b0212362c8408d9882131e0c42587a7159a0d94251828702110d9665380971cc90b6623d808307c60b063af82c303760b640a3c4690c1d0366016802b18a5018e041843100c60b0406c83e119a1036636480d906e9018e0a381e106d60f8c041843105860dfc84f84c910aa33446878cb700c60d141b2824902761a3c2f08029062e025c6234147828e0dd21b5c08300de01c46a8414782a211ec36480830046151c3c580bf0a52113c2d285c300e215ec24c8487028e21240e58d9b0fae0daa1bac3e301060dd46878cb70842018a1bac43106fd0dbe3678846836b1b0c0da88c6843f011400382f91fae2054297884b043d0156250806b00a90c6618c8ede86af0404009805a86a710bc4b5434d8db21c6a1a3c5b7068d086e00c821a868f1a4c87b8fd8865b14d43ee43299ac235ac04880d51a790c6e0148d5c8633035c77a42e39ba614d47664233881a08ca170c07d08890b3e00f9036846710741a88232852705a413e83af0cf109ce283827319b909b6149827881db0da4049863101da09b41bb42c5901643ec0fa42c18ad6024c16084910bb9070e0e1852c846716bc11940398aae00e2160c56b0b4d09d61a2848a83c3197435f81e084b30e7c12c4271873e16d47ec403d800e002c01e8274832f057c0cb42598b6a13ea122c353065108c603b84270c3614fc2c340db81b603ec2b8836906e9087e7df848684271b6c14741f98b620a3a0c0c5b10052106a028c47b05e201440f7804d1af201bc64580290302035a0f7c0d708f60bc402882c30992427c05f846d068a1a2c17288170fea09da0ecc2cf1b2106063c3847b0d1602fa086c02907ad035e0868181005e020c23d82f11e2e0e6406b4181821a11ec17880510586132484f880106ce105c86882e505b21022086c0831e66043449b82f6821b020c0868f32829312842a9410d88f60bc426b80d78106012c06b80bf03f204346438cfd03de084a086c0830096043463d8cf3029225946b3414989421b6442090fe821b020c038814903b2043410f896519762594041842d0a22351406a882507a104360388083068e05cc24f89e90f521e240868287108e00d4046410d99761ee416087b500f20604086421f810625946d341d98106315c62587b903b212841248cab0e7a11320a4c08300e2087c56680290db21fe440a877d108205cc2c1879b062e0c7411880290efa1e6c56687f908c2094454390ff02de168c2b7827f093214bc6638063031a1a7c2fc81488463020c2d18d24843f020c625821f195610b484f82c30bfe20048a18591104a173404a421f894201c40b985db050e1e2444386810cce089a0fcc083009602fc038842d06fe01d423b8ed3190e37ac18e81f9042701346ba41f9959a00a440a891f1f4d07be250807120ad) (ReplayFast.packedGroup 6 0x9c04e8147019a028c0498e090586135c0ac84c9213e05fc18b8249068a110c04b840b1cd1024e23b8e01002a345c033850f0586135c0ac84c9213e0c5c124834508861e0c0168e6101260664110814b04c607fa051c027013a051c08680a3017e0b0c264909f04920d140708443045a031c1eb40a3804e02740a380cd021a3ddc70080a3194600a40ae87f9102a135c09680050b0602fc18b839f028104360868ca8825b0b0c84785f104f904367be810d025905760148783021a1a5a0a4c6bf03861c320a3c10500ee0b0c847909f09920adc843414180da1dfc3ea85b501d212ec848413b850e12a404641258f063e9c40a8440820b01f484782ab05020ab417284c881ab019c19f409d82120354082810901aa009c6c483ff1b02020c04e8d7d0252360a082c4771965027623b80d50212009c1ff804b1b1236040418d830b62078c17b889f013a106a074c06d07c9035609d83ff024a11dc0258083021232547a780271a1203a40a48f4105ee143c26480ef017e03543438105121e07c47284125804e042409d83ff08ee05042d5812504a211840fc80ad1a0d04960258c93024a31120a0c04b02823cfc0fc8c8e8283012c17b82c3213e13241b38411100104ee013810907fe3d540258c9901063d6c4378ea881db3f4c1cf85b522aa03b417d412d8586427c264834508fd04261ff8027021102b601480ac821304b416184c91002103c20840ed84ea0722056c0670159036e32b840681b3019c14386288197093c1de40c5803e196412640ad81d202b205dc1df010d009e26b8027017635fc76d80c51e7a032c7a384310d920cec1608f4500da036464885eb1a0a0f8c264882f04920dba06cc06d06763d143648029029234144c384eb106a3d22065cedb1e7a35fc0658f4501b2324474f8f4500de036c0c48d0481b716cc2508ba70a5e14d40ca8df31e92005414389ed10861fc4447855881b33a7c014806f0f0e21344f68f49032a20d429786f51a09032e76d8f3d1afe10bc03e8e9f00da032c34a809b1a0a37cc29a8a83104a3d22065cf3d192209bc01482510ade02b4001916901d237cc23e8d04818b009c05d82c3036a3d2a05dc02701760ffc02581091b0d02ee04183ff009602ec0848f5881770ffc02582c3021202fc4008995099e3d4c3e68029192d018e022800b15b212dc05d8494807f365c0ed8d8a804f135c01f80631ac6031477180271dd6032c06d8eed01b20b0c1f182d9028e12b445b40d985821b2463b80d907c5036e03180c50196358c0138ee301b63a0c16c851481b7358c775806f18ee2d7c3c3884d1d061f744f684d08197358c0138eeb00de3b8c6ec82c31d06032c77684310d920f8c06c8c770bd60e846788277039a128413f808f0f5213ac3248eee81b3358c0378b5f0db21a344208eef106a1bec31640cb9d06376477185150a6a1b5c3ee8eef16be10d463b40279dc610bc7418165004e04741bf877b19e21b64420846102de1804268402781b6028c01340c580c60b0c0da8ef080c724dc03180c50982020c6b38329017d031649b8083085a0ffc18c812d018a0dfc161909f09920424139834518fa00a43c1881501960bea062cdd71bb631640378029017e1e1c3ee81730a09018e49b808300c6359c6b084c11aca14d405f86d705e635a2031c93701060ffc18c812d02fe0b0c84f84c9017e01d41a280630b660314065c39704ee0b9440040c585f620543ec810d1fb23102031cee5069a31e201fc06307fe24dc01f8063025a031406581ef1a69032e04181ef18aa363435a8d9e818b018c01f8159025a0c74062802902ba1df43cd81ef063a37fc2d18477198903160f78c5e80c724dc01f80cb00c601f40628dfd1b16326c755806d159a2172062c33b0196031418e86631b2e329475b806d0c2d031619d80cb04ce03b47034063807e032c0318dfd1b163d7c64d810d10c5018e01f80cd00c6032c0518cc280c7032c06c80c502763654651806305e904ee05f84a1063a0d242978535032a365c6528a051efd031616080c506ca3652062c0690d920c7425080c507c60c2c32b8ca681b33804699814918b9032e06580d906761a5468c8cc30cc6343a06cc0cb01b2032c09d8169017e0c740a0818980ea0b0c1d0827c8283345c68c85350b661b5c0a08d1a82d3330c1e3826706aa246c15d413b886217ac0668cc28197032c06dc2c30742421a065c0cb01b637f405f831d1ebe3d842d9814105ce3d8a06dc0bf00fe0b4c06d8f771c0214d418e8fc315061ef47bc88150fc215f206dc0db063a0d242978535032a0b9c7bf40db8942380c2d98ba70a5e0654702828713da13f442187f10cd6089a065c07f06760b040f380cb1bfa0c740e680db1ebe10c403f864922ae131c7b1896d050e128c4d140db837a3d7c03f84c71ec6128c4d940cb81960c5c0ac40cb80fe0cec16082d30196033e70080cd863a0562065c0cb063a1b241f18a8f09d60a1c3c488aa8197128403f81e706761b24062843100fe0f8c3248a8f098e264a062c95309d5018e03380691aa100fe49b8063007e032c21680cf06fe05a40c48cb5018a333c06683a719c1033609d8d10818b10b41bf80db00a2344422e80c5215603320c4c18901220ffc11f4189885a0dfc1ff818901b6014465c8c49005209440bf82c3213e01941a287830885)) (q (ReplayFast.packedGroup 6 0x1ca066c305008a03320a9c29b0cbe19a411e8ff105da0cf420782df0abe0ecc3a140a9853606540a9817b05361acc35b81eb01510766130833683a305ac02284fe81d701c407541638c4e058a039c073109d03f6195829713b100ce1989063134e197c360859b01fa1d4c31d803282a7054c05441cf8f4e3f6a0e4c4bd0a9e11520d1c4b50185054e0e78554828f01bc0358cbe826b04d40c04059865e0724010815307aa080c11d830d0be6068c02c8146835b008419781530406074418681ac82a70aa414c80750e8e193c11b87d304f20c441c2815320f106b60d685f283a3008419a8211047507260108415034208541e241c38b6205520d6c1ad077106ee14d86690012142a0dac695009506ce0488130835716e486090e4833b057c35741938b3a2254341418982be1a443c7418180f240620b9c397097505b624c888082d30c5c34140cb980a032c8a38916814b07dc0524161809a0272052c17707a60294172826a82bb19840b54159886610020aac06b1349051e0418b1880f71b1c320406380f6018a028c22300a1050e35d8244814b0d04052413581062142099c10f050904b60138ed280ab02cc02a410d88f6012a084c0830731009e4b28026820b045c18f409d813a009c6ae409d813a01540138ed280ab009c767805507fe3b4408289371d9a0b8c1798ed50dae39fa082c0271d9e01541ff8ed100de374c2168ed90b62041476682e3122a0c244308ed50f0e020418d804b18e5041676c83ff1da201bc0bc818118e501560138ecf020a009c02a80ed1d9e11ec037804b18e600a40868ecd0f0e0422086c93700a9042642082f3154a3b5202ac0271d9e04140138ed91d9e11ec03785b100aa012c6398029212229ac174405588f6044405f83970666009c76c85b102123b340ed806f1d9e13b471580e119de128402a869307fa19dc424831b0fae094c639410980de3b3c440863f093231cc24380291f7504161ff8ed081db0ec408840e1885a1a62067c7650a6d033621886c50caa03342028643095e124a066c53d088e124a063c4310d7e04d2051c7490e661d8c1fa409d81063b3c013c0a3013a03840138efe8147038404e80831de1009e01381ab013a35ac013809d1de210b41ff8ef9017e0b2c71b80a303e60d14016816d14d61f32051c8771e050276013809d02aa009c04e80a3018e147c366811901060b0c06785d5019a06ca067c08303ea098c16240cd843a0332063c0a3004e031c04e40cd8bce173c30881ba818f04cc0768240813b031c04e80271b2e15b404e8da9018f027401380cd0146027434e8027018e15b41658e74818f15b401680c71f2e143423b84cf017e067469340c78ada3e2a04ec0c703b6009c1b080cf013a031c0518d9b1b5e04a423b8cbe819f027406381db0d3a009c1b08da2813b041406381db0d3a009c04e80cf06c20b2c7338e7d08ee04a466c40cf83b60d8404e802d00de1dfc3fd850f017e03bc0f885b313da235c067887701023e0a082c0c70d3a009c04e810503560b2c73781db03560b0c7bd8247017e0d6c35284ed0b220e5c1fa4105813a06ac7c840ed858601f41558845069e0d7c04340e18356009a067c0811f31031e01380c70eb2009c0d580c703b2009c27380a305ed03268028045036d031e01380c7019203360d58f808193009c0d580c701463d9401382cb004e135c34e817f099202fc002806504923dec7c38e67005a1cc47d585a9072e0c5c41540c78146009c0d582c30992427c1ad86a50d560b741d28277053e0baa051c027013b0c0c0e8407780ee07ec24a849709ca0582049c5a30d422a1a01fc43107c100d62db8fd8804f11dc013402f88621b92013c02f006a3b6c0138ef31d060e7c84f8105068a3bac17d80e10b6e204426788a70f8e1c8201ac02f0106042476f80271dc20ffc76e85b11abe012c1478c74805f009c01a80a3013a00bc6bf869d006a009c0638f451e9a3a7c2db8df3049639341838f4a806b024c04e802f004e1a747a38d7f1e8a00d401f8f3d1e9a3a7c06385b100aa1a4c2ab884d1482143c1108e4c807f00542158e9f09ae17ac68280c90cb216a4016803e8193143c7a68f4908961314110802d1c9900d67a28f471e9a3a7c0778034812702740178df3004e3a7c7a38d7f1e9a024c063c4771a09024e2da824b007f393444f8f4a806b16d46bf8c9100521f34267850f05861ec433e82ef019100be0178431013a009c0498d9d0d3a365401f8113006a17ac65b80bf073e16dc10d84530a920a946c5860d0326173c6a185ed050900d604e8093005e00fc013869d017e36546ce8c5308620f8465b8035037a366201ac07109461674421884d03c21e843f887871b1604ec01a8846807f027404980271b3a1a746998d95017e01c41cf85b7079e2054408884b114e050c244402f813a009c0498d9d0d3a365405f80c700e2365c2d8802f1b1600fc34980911092350c3eb881301d9031e23b8cb6805f00bc6cd409788560b3a049c093004e02740a3809701470a940de844a812f033c04b80bf073e1cc40668db9060e381a04bc0cd1c11024e04e8147019a028c04980c71c060b0c26b81590992427c0bf831704920d1404b84430816398a063c09d028e03340518093021a16c403782c30992427c1248345088602fc3ec83d7073e072406380e0821b) (q (ReplayFast.packedGroup 6 0x67c465837700620e0c46f4057811e1614103890880630174217843101da04ac0778053082a103403983b311c20ed418b842b0f6e0dcc007842d002601fc018818d00ae234c0a2811f05fe3c846f28df11bd20c246f64057862e003420a82d7081a0ecc3298651013e064402d83930dd1014e1a5843101da0174217812b01de02fc006801300fe00c4057829d21c6048c13d82b3013a0f341e488eb014e234c46f80ab0bca015c02988e3119616341bc80c8815f021c006815f04fa02bc09783ed11ae067435585030f9603b4007842d085e023c27881f10c2a062c2c2405d801a0174030c3c70696181202ec0bb0026037405d819f016a037c1c28389070601740098061086210ac32881010b32042a080c6530ca21bb206fc19f081a003c0c381830a96083206ec65306b203742e840bb878e194c00680bb069618141c383950ba2040205dc3c7001a02ec302800d0026040c211805a817710c40768585016a023c329842d085e004c20680bf0176155c2bc80dd0ebe137438240bb885a056c79240b5816a037c05d810181da10b479240df816a067c06f40b5801a02d4136857681bf01cc007800d06ae08d406f84230aee0d644fa81008247003420a80b521c5040611a842b085a07f423740df820203b40078357046a037c8a88187024604a41b640df801a081415880de825f0034871827d07d6021a091c00f033e0e140c3405d80e610c4076800f085a004c0cc8123025e04cc12e914f070a01740818264826710c4076800f085a004c8a881ff00ba052c0818804825f29ec1e0822082470664007842b085a0d0c56f86330b26061206ec42b085a0e4c1ca8711064102ee2188653085a02ec12087070a4215d433d859681770e4c1ca8356816b0034009813d053a05ec13d40af801a09f4871827907ce16fa055c8df11b6089446e4073885e03b42168f1f085e02fc097807301da023c05a821d085610b478980bb0b6601b41cb80ed085a003400980dd0932127c79180ab1bce14d409182a1015d048e1e686f720fa23a2055c653001a004c0cc8475015503762d980ed085a121c18788490a5e14d43eb8de7038e072c09940bb886203b42168f208157055c05580af020602ea05ac08f086210b4790842f085a0e5c2c28f1f0b661eca039c12f045e103c03982fd02ea10742078101001e003400981f508320b7c0918867033203743ef861d046a0a8c0a54073825e08bc20b840f0202003c2158653001a004c1888219016a07d420c886700e629ec29d82348433107420b842b085a00341ab821900e616841c78faf0a0211ba09bc49f1e6101ce080801300e604dc2fb417586ae0af4080800d02ea15ca117c00f0ca608bc188823b04830e1c1c2835684770f9c0098777010e0f2c039422f820200341e4822f051a1354043422f871a0e2c1ab4129801a04a2097c653001e0c54189800d0b9104a61f783f101b903b63288257004d00b6016808e81930efc52f408f9ae2023c6bd82f30039023e0648d6d003a07cc6b783231ae635c4216808f013a25ac02840c9803a195c360812f1ae1007600e8d6d03e635bc6bb83231ae608ec6ba8d71025203241418d30819307cc6b783231ae603b4064412986461862064c22f1af500766bb81f31ade0c8c6b98d71019201d400e40c985e207cc6b783231ae6127c65880c90cbe02741438d710ffe012c62740c9996207cc6b783231ae635c42168129019235e20f9c42b0cba04fc6bc40c9a05235ea00ec23b1aea076c2d6842d0022007400d809d1a6214d40f98735019107ce11d8d751a6214d421681f31aee15fc04082111ad9032611d8d7503b610b4008801b1a62007404e842d019221746b64129847635d40948d70811f08ec6ba81db0b620904658892309421a4c42188490f423f4c48a8d31068205dc13f808f0396162428d4241848221e46984241847635d429a8309024235da117cd791ae208ec6ba85b11a960b5411783ad1aed08fe03582b88477020c6b842379e3e01346b9422d9e2601346b741a7809a069a061c6430c6a130c061421d881a045410e4135826a086a10ec351033e061c87c8182843709ec13e829f02bd062603e82970852062210ac6a30bb23e9a0d0cf23050e33e200ac015083a068425540a3842a002c1d882950d96028a10ac303036d05c60dc81710849080e03889fa83f700a46b8419781f2038c13f8499125504d61d283ab032d039616481b912e613a414580e5143502a61018e3f07fe02a472482151c7a38fc0418e431c8204d42d88121053633340bb869314ee36d2054c2151c7e0ffc09a8121053605dc0544135842a38f471f8e411c8a127c178804b18ca161432f81351b6a07ec8388e48826b008443c8177026a333413f89991a7d085671f8e2b042a38f471f858518ca0ffc720805112d6391424f804d1a7e11c403784de842b0bc406042039c7e0ffc71f85851c82197410882031c55084609f805084071614330813f1c8d07ee0418e430daa0ffc72041f992d633fa0fbc02d1c7d07d620b82e50bed07ce1848df11af606bc54441ef8106035c79441eb863a14d47eb8155072e1edc67c41e7832a3c9a0f1c0671599078662d8c8d079e31b20d7c1af1af5024e6bd8093191901ee1a581e0809f0d2c03a832700f609ec13e905b058e013a0f0c42503720a7428e417b879a) (ReplayFast.packedGroup 6 0x47c785810d01ae321c02f8029011e181c0918117000e135c7994007803a135c089811f000e135c091801d00aa3a3c0868c7f1e1e045401480da800f135c00e80890246001c04e86071dad001e02a815d0112048c003801d00aa135c08b811f008a002c031804b008e03040398cdf18da06ec74c84a3014207cc4cc828f04fe04ac83683b680e7047c00e80630096135c02384d70246043c02a8045000e16a42d98073003a002c60280cb0d1621ac3ed80a103e6041c1478c5b188607340e288ff0172240a060c055003a048c04e80a18fca13bc0be83f8811300741ff801d09ae011c11180bf00a21a2c40b85b3023e012c02a8123021e01140078607205207cc14781e080c70ffc00e405589ae076c00e811f00aa3b34748800b000e06ec78c804502d633dc089810d0c3e3204014822c80ab135c00e81db023e0ffc060804701e6320201ec04510d1007626b8e9303b6135c78984d70246043c08b811f00aa00f40318f071bce03e4071827f0532126467c8fdb032e1e943eb82711e4e039407184b30016030c07c8291052e001c00e80a1229607a404485c50402076404340638246045c02a803d09ae043c08f8045000e002c0908f071bce039403180ff10ba068467c8499039d015626b804700aa04bc03885b309ae048c087811f1d9e3c1c05d8d71130a087a02ac12f00da015409884d7008d04c62d984d70246043c08f8f070176087c49b839f1e4d04be26b8123021e047c02280070016011c7838de703763c8c0208815025208f418b891d05f104a613f829919f2128c7ed90950b71048e08f84d7015238ea090c0e50139047e36080450739046630f8112822b011400385a882230444089c3ff008d04460868c810b6a042e147822c82033cd429a8f1c81e711ec11182130459035e04180d71e15036e303808e817b0ffc789408d804205940898f2103b63c4c0ee8f248083212c7ea89ed03563c4a004c1c3001100362508843106e10f429788491fa6002487f8f25190606f479081db0b6224546f3896b0d760ce40068657043604d41cb814f1e0d002625080090082210c41b843d0a5e079a020ce930b723c842568f24801311ec02084a1108620dc88288830fe23c8c332866b0d02211c13f80091d9d0106023806b0942023405e8f2100823c9c3618f24817b02343628f24811b011c25080f303a6011c25080bd01b63c841448f23011a0a1c1fd40bd808e1284079806b090e431432a8f25017a1b6c79040bd80d6128424284cf0d1235c408281f70bc5023625080f30caa011403584870b4a12142678f2301b63c8429584eb0a5e1ea4258808d0d621ab41648d71017a1e1a079c4311e42036e2dc8e92806300c40628f1303b601d482687b71d2604040098c8303f600ac07982331c7d00c60628f1303b601fc78381211d9e01d415081a701b635c402380311e4e16c40f58de71d260b5c080871d1266452c0cc81f6806303147898e93104a065421780310a5e011c64190e510b220dc0b740c5897e1964062842b0cda0a8434f41018206011c08581011e25042e2d9807107fa1f3424d849d0f021f5c3c3886103b62f745f083012122245429886031bce1e5400d8feb0ab602447838111066605ca081c3531e49040600f820f0cb216a4023407b823201740218119020238fc119807a820302c408c805d1906379c0c781510d9a06a40638f131906088c0f6847304a211844ab40ed80e23a4a074c12d01063b3a073cf0b03b63c12070cc810a4a310a004c65f1e4a1aec09f867f001208e206fc49f07363f2427e40dd9e0e064c74940b5816a011a064c0831e4d02ee6f3831d1e0d02d67918cf91bce080c76740af808e1284029812119f9017e02f82f101823c8202fcc870cc202bc02f816b19f9017e330802500d2017c11c823d05be0c5c342839704ed02be6438661004a02bc67e8ffb00bf09fc05a804701c6126402f40b58cc201a414d8f310efe1fec21584a30b3a3cd48148f32815f0a6433080251ff502ae08a8232814f390c04fc3631e6502161118f0b07fe07ba039c07112bd0196345804680bf266402bc0e5011d013e1828f24808f017c001c003014e3c52001c0031da23c7c216912b1e59000e0018f0900ca321435a8de91e3e3cb4216804e80073c7c79683631c82011c0018130809f25ac04f4049873e01b409c8140808f0b6c0ed8c851e5a013c527877d0f0e3c7c3fc879b108201cc19980570a5e11841288439150e011c0428049089233ea02bc16f1909013e1788f1f00e60474027805680e7020c7948c850f5e37a2032c04b1e3d017e0398f288007012c2168f2d06c63904001804d011e00b402f80e91e56209479740039e5a012c29a8de903b624d403283631c8210b4026896b011e00b40018f2a80bf020c79481db01561dfc3d187830ff210cc21686750bd633ec41886090276211c3d6845f01ce092402f8de881570194033801319f5000e00185eb19f618243358462814f1974215813f1e59027e78f804d011e3214795809f19f6038472080a703663c52053c9371e5e200c098409f941628140b68f14809f3c246f483db009d01ce0418f1e80bb00c4485405b809a023a02bccfb00ce08da009c01300620042029c1371e5100c6328816b00a61054206805d00e610c4076800f001a10bc05f80ef02560ecc0dc827d00ae)))) (q (q (ReplayFast.packedGroup 6 0x144c00a8047037210941cb827f0bf603a400b81a709421ffc64180731bce00bc0938e93068e0072017c0831e0e144c2fd802f01d1005e0418015008e03b400b402f817605c200bc42501063c8c00a8047093e17ec28980e904fe01e435f806d0f521e241158017017600bc3ff8c82802f020c00a80b100f6379c7498fdb19f1005634e807d002a020c0198f130072005c2d2809280731a7403e801502c6007404183970ce23c1c1cf8e92806701f400a80830d3a03347924017802e1a7401980150106379c01c85fb01d23c94749809119f206840278fd90fa23f6a019c015002e1a7401f8043011e01f40198217010600e40468cf91e2603a47918a0b190500fe03e842f00e500ce01f8015802e1a74019400380060052009c0030025026600190a4812f000c27c40598006016204ac0030359024e00181488123000c1184089800612ea03bc0030d1901ce001809a80db000c275406980061562032c00320c50006001800080c7000c21f406180060dfa02ec00302990046001801080b7000c18a405780060c42024c003062500e600b869d037a00ce1ff8f20802f1a741ff800300fa005c0db801d00920e941d583970066144c2178f251fda039404780570cea033c0a1820d02be059c3aa8e930b6a1ecc37880391c7d015e00b842f01023c8a024c01700060d7436383ff1e49005e00b83ff1e0d00ce0248033085e3c9432f8fec8093005c7838033800601f4111800f004a406200bc033044601f400b81a3001e040a00bc003009200cc289807d002e009480c80f904fe01f4330816b018633e40728189011e26640398c82802f000c02480170066088c00780bd0cbe3a4c0b58cf900d213845b3846119050126019822300fa126426580e3001e02f4898912f0092013e67c84a91e4501260e88032802f000c289803302ca005c1118025001e452c02b40338066144c0904033809e144c072808f07fe01f4217843300663a4c0368091015209a48a58c83130e04941c083170a5e012406a8cf88093000c28980e5011e006c21f8049003a01dc0d28060809f013c05e403385e20ffc03e80331e25013e1ff82f10446009c28980e5011e016c749806d009e379c05d821480b7000c252914a809f000c170400b80163c4a019c3ff1bce14d41c083ff0a2e3c1a00fc0030bdd0076064800300b6011c79a801d003e3b64012866100ca3c9c74e85a9030206ba00fcf27003a00cc6f88023003e0116001818080670074026808f00c605e4646401d9e3a3cd400e8ed9008a3c9a00ec01d0066016c1118f270096013c64640338066340a00ecf2701063cd474e86c100ba37c400180451db20074681842d012a3ce42548287147a011c03e84e3126a024a02ec01d1a061b040228ed90a6a2a0c0688f38808b10cc111800e80673c9c00ec003003a06d40228033035d00760418f35011200741ff805d008d007600e83631e7500ce00180831e6a082c01940898006020c79a85351be210b41bf406180ea0182042c659039101ce00b81d880cf000c4944065883e3c9a031c0b31e4e007c014805b008e020c79a810100bb1f7474e405b87fe3c9a00fce9d003e023c02d805d1919016e00f846700b60a9c07d8f3a80b7119c0418f3500c63ce407b805b09e9018e0418f3500a20464681405d80ba0144681405d84a200a40418f3501b202b479c845f0cb20ffc228805b8b2a011a00fc0030106023c00f8019004a008c6818c8d035e3b646f8806703c61dfc3fc87d50b96177c18b8f1120c60ffc1cb8e9d02563f6202ad097090d01460018096809f3b6406a805a808b013c0228f1c809f197474e80831e6a007c2d48112808b011404780831e6a10cc0288df1009e003a028c00301063cd474e898708fa0192027c003036a3234022808f1e22020c79a8535063a03c474e40458006020c79a887104163c74019ca5b1be100760018e49054e00ac02e8c8c801f002c026809d001e007414d8297000610b4198912b09f200ca00ec299011e09fc14d83ff008e012c0378159003a0114014899919822a2467f4045988603d462d401d8096011c0ac8099000600840ac806f07fa16e4014884318860d042ac400f813a023c007801d07fe05dc0238029008a16cc11f832d19810116023806f0106337c15c88ed02550076089808f02ee007201ec00308c90076001801d08ca310c62d84a10a6a19dc636401d80de11ec02580e10a6a05dc62d400f8006027421680752151002e1ff8007808e020c78b80071c7a002c025800f0b663a42007c0831e2e042c640400b86c63c6a003c007009a00b2003c0831e2e011c54e8e908007047c00e81db0016135c0018f1b1d2206fc0888f1c8007135c005801d000e011402780030dc200f41f98f3b07fe01340b58047028e1202001c4d70016000c01e800f1dad013e069800a801f0144089400b89ae0152001c00b02fe000c08f8f068007007426b83ff009a000c047806f000e047c0868c7f00560074022800f1e1e40a42408f10803b007426b8083008a013a02ac0451131007600e84d71e41007602a801d023a135c003810900c604b44e88f1700be00ac3548c8680c7135c08f808480ab047c26b8f0a803b001c0a8811f0235001e0918117000e135c08f801d01ce3c5c0848f20803b135c0038123022e3c8426b81130246001c26b81171d2e) (q (ReplayFast.packedGroup 5 0x74012800503ae01140478c8b002a011c01485a91d3500060128013000200140128009014a054c6f64013802a011c0028009004a0114047815d014a316c66080290989004600b8015004a01140478029190e002e01e804a801300240058017002a0134047802d0052390c643809f0095002e004800b001b005c00a8007015e011c0268719011d002e004804d002e19840b5841f19fa321c005801d001a005c00a80470932128c2848f30801b023c0148017002a011c0758e968017005c004866103ae3cca004c04d011e088c0078661004a107c004800b0052136c64480850195002e111800f002a011c026808f00de120449b801c8013088c007866102d6107c0128015008e0134047806f001212042d4801d03ae3a6a004c015008e00a462184a3002631b2002ce93002e3c84008801d000a3c8c004800b001a379c00a804700320094000804102523c1c40a81691151006600a8047002e3c84008801d0b620014004800b001a014405a4011801224dc00540058012002c49b8e9300361264004800b018a33e421580171e4200346f3801d00220014279852f04b60204783401180361264004800b0a123b3c00b801501de007400f800d1bce031467c8e93039a011c79085b3085623fc0088019190607ec0158e3f004600d44e387d5102202dc78380ab0381008e00f8009001610ac0088019190600ac71f81fb1d260e5c1cf827b04fa3c1c14f80ab0279007e00a8047002e3c8474985b3001a379c004800b018a33e432e84fb072e15f400e82590b523c1c00286c100ca09ec13e805b00ce079200dc00d1bce002400580c519f2005c7908e9300270054023806b0b6607341fe85b900aa210c424827f0f421f5c0458fd9038a0e5c05c8927011d00260068de7002e3c8400a80470a6a004c7918031001233e2009c5350dae3a4a006c0171e42005402380231e260034250849f003e33e2006c015008e3a4c03880171e4216cc0118f130b72210c3fd87f1106e003467c80750062006c43c8f231d9e3e7c27e852f07fa004c6418fad03f600ec71f8229044e0c5c13f806300ba09e40cd81df0279003679085b9109a2444421883700e216cc0aa91050a5e00340178ecf00420d040bb827f00d100be03f87f10f423c8c0d0892f027608ac0e58037062e1ca402e4023802e3c841048f07110212640118015008e3a4c49b80710cee18bc2dc801d109203741cf87d7062e022200fc0311e45005e0638083002a011c7898017011e01bc0de8f23093e00bc67c86bf003e07dc0828f24805f020c0de8f231e2600540238017011e01bc03a86bf00ee004c8a5401781063c4c03c80830862) (ReplayFast.packedGroup 3 0x240288cfd09463cc432c85c71e6500260018015008e000400280d7002e04b40288cfd00d600240938097011e0c5c30b8c8708ce18e442187f104560a1c0518f30801300740008017002a011c00280d70012023c74b859d109a29040534009809a0012001c005009a005c0028001002a011c06b8007085a000c04080528007005c04780050002005402380d7000e289c0534001800a000400b80150446003c0048deb004201140478003190e00a40064003804201142168099009601d402c832f0006193c02b825f009203f41684001800a005400580050cc2002400b80011bd6004404a8f0b00be3a5a000c6610002))) (q (ReplayFast.packedGroup 2 0x1c00480710b6610b406f8a6308be24b445c8ded042202046f1400d802a011c0028003000202fc0058007085a018403885b3085a037c51e84a103f23402005c0090006005400080bf008e16cc002842d009a023c32e817904221954360828f18fd002600081610009000e0008005002e005402380d70006) (q (ReplayFast.packedGroup 1 0x6c413b400580020b0c42a800304aa0a5c14d80048013075400040078cbe000a002c087059a0002001c0270003003400a8047000a000c00080bf0016) (ReplayFast.packedGroup 0 0x12001c000800304aa0b0c84f8005047a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35519 : (runProg 6 (evenMask 217) (s35519,get4 s35519 0) p35519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h50 h51 h52 h57 h67 h77 h85 h116 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s35519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z748,Z5230,Z748,Z748⟩,⟨(R u32 Z1632 32),Z6506,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),(R Z7257 u35 35),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z261,Z3764,Z261,Z261⟩,⟨Z1107,Z5558,Z1107,Z1107⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6808 u19 19),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7400 u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z380,Z4760,Z380,Z380⟩,⟨Z1284,Z5986,Z1284,Z1284⟩,⟨(R u112 Z2061 112),(R (R Z6969 u19 19) u59 59),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3044,Z7551,Z3044,Z3044⟩⟩,⟨⟨Z557,Z5059,Z557,Z557⟩,⟨(R u32 Z1432 32),Z6230,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z7120,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3323,(R (R Z7780 u35 35) u59 59),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5262,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),(R (R Z6594 u35 35) u59 59),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),(R Z7299 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z289,Z3864,Z289,Z289⟩,⟨(R u85 Z1131 85),Z5744,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1931,(R Z6846 u59 59),Z1931,Z1931⟩,⟨(R u119 Z2821 119),(R Z7436 u77 77),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z472,Z4849,Z472,Z472⟩,⟨(R Z1329 u58 58),Z6048,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2113,Z7011,Z2113,Z2113⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7598 u19 19) u35 35),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z605,Z5091,Z605,Z605⟩,⟨Z1489,(R Z6294 u77 77),Z1489,Z1489⟩,⟨(R u112 Z2286 112),Z7147,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3372⟩⟩,⟨⟨⟨Z160,Z3641,Z160,Z160⟩,⟨(R (R Z984 u81 81) u115 115),Z5296,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1750,Z6717,Z1750,Z1750⟩,⟨(R u112 Z2480 112),(R Z7324 u19 19),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨(R u85 Z1186 85),Z5809,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1970,(R Z6904 u19 19),Z1970,Z1970⟩,⟨(R u122 (R u113 Z2928 113) 122),(R Z7463 u77 77),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨Z504,Z4915,Z504,Z504⟩,⟨(R u122 Z1353 122),Z6106,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u122 Z2168 122),Z7057,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R Z3180 u58 58),Z7690,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z634,Z5140,Z634,Z634⟩,⟨(R u32 Z1532 32),(R Z6348 u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2332,(R Z7186 u59 59),Z2332,Z2332⟩,Z3424⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3706,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1029,Z5372,Z1029,Z1029⟩,⟨(R u52 Z1834 52),Z6759,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2558 113),(R Z7362 u35 35),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4536,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1235 96),Z5872,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2015 119),(R Z6936 u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u122 Z2989 122),Z7521,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z530,Z4981,Z530,Z530⟩,⟨Z1401,Z6166,Z1401,Z1401⟩,⟨Z2223,Z7085,Z2223,Z2223⟩,⟨(R u119 Z3251 119),(R Z7734 u35 35),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z715,Z5183,Z715,Z715⟩,⟨(R u32 Z1579 32),(R (R Z6415 u19 19) u35 35),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R Z7213 u59 59),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z772 u77 77),Z5238,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1640 32),(R Z6536 u35 35),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2410 48),(R Z7264 u35 35),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z268 u2 2),Z3817,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1115,Z5603,Z1115,Z1115⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6813 u19 19),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2773,(R Z7406 u77 77),Z2773,Z2773⟩⟩,⟨⟨Z403,Z4773,Z403,Z403⟩,⟨Z1296,Z5998,Z1296,Z1296⟩,⟨(R u112 Z2070 112),Z6985,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3050 u115 115),(R Z7580 u19 19),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z563 u67 67),Z5064,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1446 96),(R Z6244 u19 19),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z7127,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3328,Z7798,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5266,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z6610,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2465 48),(R Z7306 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z295,Z3870,Z295,Z295⟩,⟨Z1140,Z5749,Z1140,Z1140⟩,⟨Z1943,(R Z6855 u35 35),Z1943,Z1943⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7443 u77 77),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4862,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u122 Z1337 122),Z6060,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨Z2133,Z7021,Z2133,Z2133⟩,⟨Z3143,(R Z7605 u19 19),Z3143,Z3143⟩⟩,⟨⟨Z613,Z5104,Z613,Z613⟩,⟨(R u85 Z1501 85),(R Z6306 u77 77),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2305,(R Z7156 u59 59),Z2305,Z2305⟩,Z3380⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3666,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z989,Z5305,Z989,Z989⟩,⟨Z1757,Z6723,Z1757,Z1757⟩,⟨(R u112 Z2484 112),(R Z7331 u19 19),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z4032,Z320,Z320⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5815,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1974,Z6912,Z1974,Z1974⟩,⟨(R u113 Z2936 113),(R (R Z7481 u59 59) u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z508,Z4926,Z508,Z508⟩,⟨Z1372,(R Z6118 u19 19),Z1372,Z1372⟩,⟨(R u122 Z2172 122),(R Z7068 u77 77),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3189 122),(R Z7700 u35 35),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨(R Z644 u9 9),Z5144,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1546 96),Z6362,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2342,(R (R Z7193 u35 35) u77 77),Z2342,Z2342⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3715,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1039 u116 116),Z5411,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1851,(R Z6770 u35 35),Z1851,Z1851⟩,⟨(R u52 (R u51 Z2637 51) 52),(R Z7369 u35 35),(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩⟩,⟨⟨Z354,Z4656,Z354,Z354⟩,⟨(R u96 Z1242 96),(R Z5895 u77 77),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2019 119),(R Z6941 u77 77),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u122 Z2994 122),(R Z7529 u59 59),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R Z534 u9 9),Z5014,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1406,Z6178,Z1406,Z1406⟩,⟨Z2230,Z7090,Z2230,Z2230⟩,⟨Z3264,Z7743,Z3264,Z3264⟩⟩,⟨⟨(R Z720 u77 77),Z5189,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1600 96),(R Z6419 u19 19),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),(R Z7219 u19 19),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3557,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z777,Z5247,Z777,Z777⟩,⟨(R u96 Z1646 96),Z6552,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z7271,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z275,Z3831,Z275,Z275⟩,⟨(R u85 Z1122 85),Z5704,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1912,(R Z6830 u35 35),Z1912,Z1912⟩,⟨Z2777,(R (R Z7413 u19 19) u77 77),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),Z4782,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1304 u81 81),Z6030,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u112 Z2076 112),Z6993,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3088,(R Z7587 u19 19),Z3088,Z3088⟩⟩,⟨⟨Z573,Z5068,Z573,Z573⟩,⟨(R u96 Z1456 96),Z6262,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),(R Z7135 u59 59),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3337,(R Z7817 u59 59),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3618,Z141,Z141⟩,⟨Z922,Z5272,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6634,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),Z7312,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z299,Z3876,Z299,Z299⟩,⟨(R (R (R Z1170 u19 19) u21 21) u55 55),Z5760,(R (R (R Z1170 u19 19) u21 21) u55 55),(R (R (R Z1170 u19 19) u21 21) u55 55)⟩,⟨Z1954,(R Z6888 u19 19),Z1954,Z1954⟩,⟨Z2840,(R (R Z7451 u59 59) u77 77),Z2840,Z2840⟩⟩,⟨⟨Z491,Z4874,Z491,Z491⟩,⟨(R u122 Z1342 122),Z6074,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨Z2138,(R Z7040 u19 19),Z2138,Z2138⟩,⟨(R Z3152 u117 117),(R Z7613 u19 19),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z620,Z5117,Z620,Z620⟩,⟨(R u85 Z1510 85),(R Z6318 u77 77),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2312,(R Z7173 u77 77),Z2312,Z2312⟩,Z3393⟩⟩,⟨⟨⟨Z183,Z3675,Z183,Z183⟩,⟨(R u52 Z1005 52),Z5310,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1761,Z6737,Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z7346,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z326,Z4156,Z326,Z326⟩,⟨(R u32 Z1203 32),Z5852,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1992,(R Z6923 u35 35),Z1992,Z1992⟩,⟨(R u122 Z2979 122),(R Z7493 u19 19),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z512,Z4933,Z512,Z512⟩,⟨Z1389,Z6132,Z1389,Z1389⟩,⟨(R u122 Z2181 122),(R (R Z7073 u35 35) u77 77),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 Z3202 122),Z7707,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z678,Z5152,Z678,Z678⟩,⟨(R u96 Z1556 96),Z6382,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2346 u77 77),(R (R Z7200 u59 59) u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3733,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u85 Z1071 85),Z5476,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1866,(R (R Z6791 u59 59) u77 77),Z1866,Z1866⟩,⟨(R u52 Z2647 52),Z7376,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z360,Z4733,Z360,Z360⟩,⟨Z1254,Z5956,Z1254,Z1254⟩,⟨Z2025,(R Z6950 u35 35),Z2025,Z2025⟩,⟨(R u122 Z2998 122),(R (R Z7537 u35 35) u59 59),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z541,Z5019,Z541,Z541⟩,⟨Z1411,(R Z6184 u19 19),Z1411,Z1411⟩,⟨Z2235,(R (R Z7098 u19 19) u35 35),Z2235,Z2235⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7753,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z735,Z5202,Z735,Z735⟩,⟨(R u96 Z1604 96),(R Z6432 u19 19),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),(R Z7226 u19 19),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5258,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),(R Z6570 u35 35),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R (R Z7294 u19 19) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z282,Z3859,Z282,Z282⟩,⟨(R u85 Z1127 85),Z5727,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1924,Z6838,Z1924,Z1924⟩,⟨(R Z2781 u117 117),(R (R Z7418 u19 19) u77 77),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨(R u65 Z452 65),Z4816,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1309,Z6040,Z1309,Z1309⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7002 u35 35),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R Z7592 u19 19),Z3109,Z3109⟩⟩,⟨⟨Z593,Z5072,Z593,Z593⟩,⟨Z1476,(R Z6286 u59 59),Z1476,Z1476⟩,⟨(R u112 Z2279 112),(R Z7140 u35 35),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3351,(R Z7848 u59 59),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z149,Z3633,Z149,Z149⟩,⟨(R Z932 u81 81),Z5280,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6650,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z7319,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z305,Z3880,Z305,Z305⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5798,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1959,Z6893,Z1959,Z1959⟩,⟨(R Z2892 u116 116),(R (R Z7456 u35 35) u77 77),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z498,Z4904,Z498,Z498⟩,⟨(R u122 Z1349 122),(R Z6094 u59 59),(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R Z2159 u58 58),Z7048,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3157 u117 117),(R Z7626 u19 19),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z627,Z5128,Z627,Z627⟩,⟨(R u32 Z1522 32),(R Z6330 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2319,(R Z7179 u35 35),Z2319,Z2319⟩,Z3399⟩⟩,⟨⟨⟨Z187,Z3697,Z187,Z187⟩,⟨Z1018,Z5357,Z1018,Z1018⟩,⟨(R (R Z1814 u67 67) u115 115),Z6750,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2554 113),Z7354,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z342,Z4240,Z342,Z342⟩,⟨(R u32 Z1218 32),Z5866,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2006 119),(R Z6930 u59 59),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u122 Z2985 122),(R Z7500 u19 19),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z520,Z4946,Z520,Z520⟩,⟨Z1396,Z6150,Z1396,Z1396⟩,⟨(R Z2212 u59 59),(R (R Z7080 u59 59) u77 77),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3234 u59 59),(R Z7716 u59 59),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z694,Z5164,Z694,Z694⟩,⟨(R u32 Z1574 32),(R Z6406 u19 19),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R Z7206 u35 35),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3447⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3760,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5507,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R Z1870 u116 116),Z6798,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2749,(R Z7390 u59 59),Z2749,Z2749⟩⟩,⟨⟨Z374,Z4751,Z374,Z374⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5966,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),(R (R Z6962 u19 19) u35 35),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3032,(R Z7544 u59 59),Z3032,Z3032⟩⟩,⟨⟨Z548,Z5028,Z548,Z548⟩,⟨(R u32 Z1425 32),Z6202,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2239,(R (R Z7105 u19 19) u59 59),Z2239,Z2239⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7771 u35 35),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z739,Z5217,Z739,Z739⟩,⟨(R u96 Z1608 96),(R Z6448 u19 19),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),Z7243,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3533,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z749,Z5233,Z749,Z749⟩,⟨(R u32 Z1633 32),Z6514,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),(R Z7258 u35 35),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z262,Z3810,Z262,Z262⟩,⟨Z1108,Z5561,Z1108,Z1108⟩,⟨(R Z1893 u33 33),(R (R Z6809 u19 19) u35 35),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7402 u35 35) u77 77),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z391,Z4763,Z391,Z391⟩,⟨Z1287,Z5990,Z1287,Z1287⟩,⟨(R u112 Z2064 112),(R Z6970 u19 19),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3046 u115 115),(R Z7566 u59 59),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z559 u67 67),Z5060,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1440 96),(R Z6234 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z7121,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3325,(R (R Z7789 u35 35) u59 59),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z5263,Z883,Z883⟩,⟨(R u96 Z1655 96),(R (R Z6596 u35 35) u59 59),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z7300 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨Z1133,Z5745,Z1133,Z1133⟩,⟨Z1934,(R Z6848 u35 35),Z1934,Z1934⟩,⟨(R u119 Z2822 119),(R Z7437 u77 77),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z475,Z4850,Z475,Z475⟩,⟨(R Z1330 u58 58),(R Z6050 u19 19),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2121,Z7015,Z2121,Z2121⟩,⟨Z3132,(R (R Z7600 u19 19) u35 35),Z3132,Z3132⟩⟩,⟨⟨Z606,Z5093,Z606,Z606⟩,⟨(R Z1490 u21 21),(R Z6296 u77 77),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2287 112),(R Z7150 u59 59),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3375⟩⟩,⟨⟨⟨Z161,Z3661,Z161,Z161⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5298,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1751,(R Z6718 u19 19),Z1751,Z1751⟩,⟨(R u112 Z2481 112),(R Z7325 u19 19),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z310,Z3886,Z310,Z310⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5812,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1971,(R Z6908 u35 35),Z1971,Z1971⟩,⟨(R u113 Z2930 113),(R (R Z7466 u59 59) u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z505,Z4916,Z505,Z505⟩,⟨Z1354,(R Z6110 u77 77),Z1354,Z1354⟩,⟨Z2169,(R Z7059 u35 35),Z2169,Z2169⟩,⟨(R Z3181 u58 58),(R Z7695 u59 59),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R Z639 u9 9),Z5141,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1533 32),(R Z6350 u19 19),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2333,(R Z7188 u77 77),Z2333,Z2333⟩,Z3427⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3708,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1036,Z5381,Z1036,Z1036⟩,⟨Z1845,(R Z6762 u59 59),Z1845,Z1845⟩,⟨(R u52 (R u51 Z2633 51) 52),(R Z7363 u35 35),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩⟩,⟨⟨(R Z351 u67 67),Z4572,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1236 96),Z5879,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,(R (R Z6937 u35 35) u77 77),Z2016,Z2016⟩,⟨(R u122 Z2990 122),(R Z7522 u35 35),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z531,Z4992,Z531,Z531⟩,⟨Z1402,Z6170,Z1402,Z1402⟩,⟨Z2224,(R Z7086 u35 35),Z2224,Z2224⟩,⟨(R u119 Z3252 119),(R Z7736 u35 35),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z716,Z5184,Z716,Z716⟩,⟨(R u32 Z1580 32),(R (R Z6416 u19 19) u35 35),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),(R Z7216 u19 19),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z773 u77 77),Z5242,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1642 32),Z6538,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),Z7265,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z269 u2 2),Z3823,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1116 u21 21),Z5624,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1899,(R (R Z6816 u19 19) u59 59),Z1899,Z1899⟩,⟨Z2774,(R (R Z7409 u59 59) u77 77),Z2774,Z2774⟩⟩,⟨⟨Z404,Z4774,Z404,Z404⟩,⟨Z1299,Z6002,Z1299,Z1299⟩,⟨(R u112 Z2071 112),Z6987,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3051 u115 115),(R Z7581 u19 19),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z564 u67 67),Z5065,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1450 96),Z6250,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),(R Z7128 u35 35),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3331,(R Z7801 u59 59),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5267,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6622 u59 59),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2466 48),(R Z7307 u19 19),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z296,Z3873,Z296,Z296⟩,⟨Z1141,Z5750,Z1141,Z1141⟩,⟨Z1948,Z6864,Z1948,Z1948⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z7444 u35 35) u77 77),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4863,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1338,Z6062,Z1338,Z1338⟩,⟨Z2134,(R Z7029 u59 59),Z2134,Z2134⟩,⟨Z3144,(R Z7607 u19 19),Z3144,Z3144⟩⟩,⟨⟨Z614,Z5105,Z614,Z614⟩,⟨(R u85 Z1503 85),(R Z6308 u77 77),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2308,Z7157,Z2308,Z2308⟩,Z3384⟩⟩,⟨⟨⟨Z179,Z3668,Z179,Z179⟩,⟨Z1001,Z5306,Z1001,Z1001⟩,⟨Z1758,Z6724,Z1758,Z1758⟩,⟨(R u112 Z2485 112),Z7343,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z321,Z4104,Z321,Z321⟩,⟨Z1191,Z5816,Z1191,Z1191⟩,⟨Z1975,Z6918,Z1975,Z1975⟩,⟨(R u113 Z2937 113),(R Z7490 u19 19),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z509,Z4927,Z509,Z509⟩,⟨(R Z1381 u19 19),(R Z6120 u19 19),(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u122 Z2176 122),(R (R Z7069 u19 19) u77 77),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z3190 122),(R (R Z7703 u35 35) u59 59),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z671,Z5145,Z671,Z671⟩,⟨(R u96 Z1547 96),(R Z6366 u35 35),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2343 u77 77),(R Z7194 u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3716,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1040 u116 116),Z5414,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1853,Z6771,Z1853,Z1853⟩,⟨(R u52 (R u51 Z2638 51) 52),Z7370,(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩⟩,⟨⟨Z356,Z4704,Z356,Z356⟩,⟨(R u96 Z1244 96),Z5923,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2020 119),(R (R Z6944 u59 59) u77 77),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u122 Z2995 122),(R Z7531 u35 35),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R Z536 u9 9),Z5015,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1407,Z6180,Z1407,Z1407⟩,⟨Z2231,(R Z7093 u59 59),Z2231,Z2231⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7746 u59 59),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z721 u77 77),Z5192,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1601 96),(R Z6420 u19 19),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),(R Z7220 u19 19),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3559,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5248,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),(R Z6562 u59 59),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z7273,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z276,Z3832,Z276,Z276⟩,⟨(R u85 Z1124 85),Z5706,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1920 u117 117),Z6831,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2778,(R (R (R Z7414 u19 19) u35 35) u77 77),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),Z4787,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1305 u81 81),Z6034,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2083,Z6996,Z2083,Z2083⟩,⟨(R Z3103 u116 116),(R (R Z7588 u19 19) u35 35),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z588,Z5069,Z588,Z588⟩,⟨(R u96 Z1457 96),Z6266,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),Z7136,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3339,(R Z7825 u59 59),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z146,Z3619,Z146,Z146⟩,⟨Z923,Z5275,Z923,Z923⟩,⟨Z1712,Z6635,Z1712,Z1712⟩,⟨(R u112 Z2473 112),Z7313,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z300,Z3877,Z300,Z300⟩,⟨(R (R Z1173 u19 19) u55 55),Z5785,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1955,Z6890,Z1955,Z1955⟩,⟨(R Z2864 u55 55),(R Z7452 u77 77),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z492,Z4875,Z492,Z492⟩,⟨(R u122 Z1343 122),Z6076,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨Z2141,(R Z7044 u35 35),Z2141,Z2141⟩,⟨(R Z3153 u117 117),(R (R Z7616 u19 19) u59 59),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z621,Z5118,Z621,Z621⟩,⟨(R Z1515 u77 77),(R Z6320 u77 77),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2313,Z7174,Z2313,Z2313⟩,Z3394⟩⟩,⟨⟨⟨Z184,Z3677,Z184,Z184⟩,⟨(R Z1010 u19 19),Z5312,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1762,(R Z6739 u35 35),Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z7348,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z329,Z4172,Z329,Z329⟩,⟨(R u32 Z1209 32),Z5859,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1999 u35 35),Z6924,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u122 Z2982 122),(R Z7494 u19 19),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z517,Z4935,Z517,Z517⟩,⟨Z1390,(R Z6134 u35 35),Z1390,Z1390⟩,⟨(R u122 Z2182 122),(R Z7074 u77 77),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3208,(R Z7710 u59 59),Z3208,Z3208⟩⟩,⟨⟨Z679,Z5157,Z679,Z679⟩,⟨(R u96 Z1559 96),(R Z6394 u59 59),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2347 u77 77),(R Z7202 u19 19),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u85 Z1076 85),Z5479,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R Z1867 u116 116),(R Z6793 u19 19),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2648 52),Z7378,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z365,Z4734,Z365,Z365⟩,⟨Z1255,Z5958,Z1255,Z1255⟩,⟨(R u48 Z2032 48),Z6952,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3026,(R Z7538 u35 35),Z3026,Z3026⟩⟩,⟨⟨Z542,Z5020,Z542,Z542⟩,⟨Z1413,Z6190,Z1413,Z1413⟩,⟨Z2236,(R Z7099 u19 19),Z2236,Z2236⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7761 u59 59),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z736,Z5203,Z736,Z736⟩,⟨(R u96 Z1605 96),(R (R Z6442 u19 19) u59 59),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),(R Z7239 u35 35),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5259,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),(R Z6574 u35 35),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R Z7296 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z283,Z3860,Z283,Z283⟩,⟨(R u85 Z1128 85),Z5733,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1925,(R Z6839 u35 35),Z1925,Z1925⟩,⟨(R Z2782 u117 117),(R (R (R Z7421 u19 19) u59 59) u77 77),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R Z455 u77 77),Z4821,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1312,(R Z6042 u77 77),Z1312,Z1312⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7004 u35 35),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3115,(R (R Z7595 u19 19) u59 59),Z3115,Z3115⟩⟩,⟨⟨Z594,Z5077,Z594,Z594⟩,⟨Z1479,(R Z6287 u59 59),Z1479,Z1479⟩,⟨(R u112 Z2280 112),(R (R Z7143 u35 35) u59 59),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3352⟩⟩,⟨⟨⟨Z151,Z3635,Z151,Z151⟩,⟨(R Z933 u81 81),Z5284,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6684 u59 59),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R Z7321 u19 19),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z306,Z3881,Z306,Z306⟩,⟨(R u119 Z1181 119),Z5799,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1960,Z6894,Z1960,Z1960⟩,⟨(R u122 (R u113 Z2921 113) 122),(R (R (R Z7459 u35 35) u59 59) u77 77),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z499,Z4908,Z499,Z499⟩,⟨Z1350,Z6098,Z1350,Z1350⟩,⟨(R Z2162 u58 58),(R Z7053 u77 77),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3158,(R (R Z7632 u19 19) u59 59),Z3158,Z3158⟩⟩,⟨⟨Z628,Z5133,Z628,Z628⟩,⟨(R u32 Z1523 32),(R Z6332 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2326,Z7180,Z2326,Z2326⟩,Z3417⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3701,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1021,Z5363,Z1021,Z1021⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6751 u19 19),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2555 113),Z7355,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z346,Z4296,Z346,Z346⟩,⟨(R u32 Z1221 32),Z5867,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z6931,Z2007,Z2007⟩,⟨(R u122 Z2986 122),(R Z7513 u35 35),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨Z521,Z4956,Z521,Z521⟩,⟨Z1397,Z6152,Z1397,Z1397⟩,⟨(R (R Z2214 u35 35) u59 59),(R Z7081 u77 77),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨(R Z3235 u55 55),Z7717,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z695,Z5167,Z695,Z695⟩,⟨(R u32 Z1575 32),(R Z6410 u19 19),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z7207,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5508,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z1871,Z6799,Z1871,Z1871⟩,⟨Z2750,Z7391,Z2750,Z2750⟩⟩,⟨⟨Z377,Z4757,Z377,Z377⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5970 u77 77),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),(R Z6963 u19 19),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3035,Z7545,Z3035,Z3035⟩⟩,⟨⟨Z550,Z5053,Z550,Z550⟩,⟨(R u32 Z1426 32),Z6206,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2240,(R Z7106 u19 19),Z2240,Z2240⟩,⟨Z3317,(R (R Z7774 u35 35) u59 59),Z3317,Z3317⟩⟩,⟨⟨Z740,Z5224,Z740,Z740⟩,⟨(R u32 Z1627 32),Z6494,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),(R Z7246 u59 59),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3534,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z768,Z5236,Z768,Z768⟩,⟨(R u32 Z1636 32),Z6516,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),(R Z7260 u35 35),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z263,Z3813,Z263,Z263⟩,⟨Z1113,Z5583,Z1113,Z1113⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6810 u19 19),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2771,(R Z7403 u77 77),Z2771,Z2771⟩⟩,⟨⟨Z400,Z4769,Z400,Z400⟩,⟨Z1292,(R Z5994 u35 35),Z1292,Z1292⟩,⟨(R u112 Z2065 112),(R Z6983 u35 35),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3047 u115 115),(R Z7578 u19 19),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z560 u67 67),Z5062,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1444 96),Z6238,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z7123,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3326,(R Z7790 u35 35),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z894,Z5264,Z894,Z894⟩,⟨(R u96 Z1656 96),Z6602,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),(R Z7302 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,⟨Z1137,Z5746,Z1137,Z1137⟩,⟨Z1936,(R Z6849 u35 35),Z1936,Z1936⟩,⟨(R u119 Z2823 119),(R Z7439 u77 77),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z478,Z4854,Z478,Z478⟩,⟨(R Z1333 u58 58),(R Z6052 u19 19),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2125,Z7017,Z2125,Z2125⟩,⟨Z3138,(R (R (R Z7603 u19 19) u35 35) u59 59),Z3138,Z3138⟩⟩,⟨⟨Z607,Z5097,Z607,Z607⟩,⟨(R u85 Z1497 85),(R (R Z6298 u19 19) u77 77),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2295,Z7151,Z2295,Z2295⟩,Z3376⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3663,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5303,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1752,Z6720,Z1752,Z1752⟩,⟨(R u112 Z2482 112),(R Z7327 u19 19),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z314,Z3984,Z314,Z314⟩,⟨(R u85 Z1188 85),Z5813,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1972,Z6909,Z1972,Z1972⟩,⟨(R u113 Z2933 113),(R Z7469 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z506,Z4921,Z506,Z506⟩,⟨Z1360,(R Z6112 u77 77),Z1360,Z1360⟩,⟨(R u122 Z2170 122),Z7061,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3182,(R Z7697 u35 35),Z3182,Z3182⟩⟩,⟨⟨(R Z640 u9 9),Z5142,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1534 32),(R Z6352 u19 19),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,(R (R Z7189 u19 19) u77 77),Z2335,Z2335⟩,Z3432⟩⟩,⟨⟨⟨Z194,Z3710,Z194,Z194⟩,⟨(R Z1037 u116 116),Z5389,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1846,(R Z6766 u19 19),Z1846,Z1846⟩,⟨(R u52 (R u51 Z2634 51) 52),(R Z7365 u35 35),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩⟩,⟨⟨(R Z352 u67 67),Z4604,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1238 96),Z5883,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2017 119),(R Z6938 u77 77),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u122 Z2991 122),Z7523,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z532,Z5002,Z532,Z532⟩,⟨Z1403,(R Z6174 u77 77),Z1403,Z1403⟩,⟨Z2226,Z7087,Z2226,Z2226⟩,⟨(R u119 Z3254 119),(R (R Z7739 u35 35) u59 59),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z718 u77 77),Z5185,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1582 32),(R Z6417 u19 19),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),(R Z7217 u19 19),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3553,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z774 u77 77),Z5243,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1644 96),Z6542,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z7267,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3829,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1119 u21 21),Z5649,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1901,(R Z6817 u19 19),Z1901,Z1901⟩,⟨Z2775,(R Z7410 u77 77),Z2775,Z2775⟩⟩,⟨⟨Z405,Z4775,Z405,Z405⟩,⟨(R Z1301 u81 81),Z6010,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2073 112),(R Z6990 u59 59),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7583 u19 19),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z565,Z5066,Z565,Z565⟩,⟨(R u96 Z1451 96),Z6254,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z7129,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3333,(R Z7810 u59 59),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z920,Z5270,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6624 u59 59),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2468 48),Z7309,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z297,Z3874,Z297,Z297⟩,⟨Z1147,Z5751,Z1147,Z1147⟩,⟨Z1950,(R Z6886 u77 77),Z1950,Z1950⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7445 u77 77),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z488,Z4867,Z488,Z488⟩,⟨(R u122 Z1340 122),(R Z6066 u35 35),(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨Z2135,(R Z7036 u59 59),Z2135,Z2135⟩,⟨Z3147,(R (R Z7610 u19 19) u59 59),Z3147,Z3147⟩⟩,⟨⟨Z616,Z5110,Z616,Z616⟩,⟨Z1505,(R Z6310 u77 77),Z1505,Z1505⟩,⟨Z2310,Z7166,Z2310,Z2310⟩,Z3385⟩⟩,⟨⟨⟨Z180,Z3670,Z180,Z180⟩,⟨(R u52 Z1002 52),Z5308,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1759,Z6726,Z1759,Z1759⟩,⟨(R u112 Z2487 112),(R Z7344 u35 35),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z322,Z4124,Z322,Z322⟩,⟨(R u119 Z1192 119),Z5834,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1976,(R Z6919 u19 19),Z1976,Z1976⟩,⟨(R u113 Z2939 113),(R Z7491 u19 19),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z510,Z4928,Z510,Z510⟩,⟨(R (R Z1385 u19 19) u59 59),Z6126,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨(R u122 Z2178 122),(R Z7071 u77 77),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u122 Z3191 122),(R Z7704 u35 35),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z676,Z5146,Z676,Z676⟩,⟨(R u96 Z1548 96),Z6370,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2344 u77 77),(R Z7195 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3719,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1041 u116 116),Z5455,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1859,(R (R Z6780 u19 19) u77 77),Z1859,Z1859⟩,⟨(R u52 Z2645 52),Z7372,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z357,Z4720,Z357,Z357⟩,⟨(R u96 Z1245 96),Z5951,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2021,(R Z6945 u77 77),Z2021,Z2021⟩,⟨(R u122 Z2996 122),(R Z7532 u35 35),(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨(R Z538 u9 9),Z5016,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1408,(R Z6182 u19 19),Z1408,Z1408⟩,⟨Z2232,(R Z7096 u19 19),Z2232,Z2232⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7747,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z723,Z5196,Z723,Z723⟩,⟨(R u96 Z1602 96),(R Z6422 u19 19),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),(R Z7222 u19 19),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3560,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5253,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),(R Z6564 u59 59),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R Z7276 u59 59),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z277,Z3854,Z277,Z277⟩,⟨(R u85 Z1125 85),Z5720,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1922 u117 117),Z6832,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2779,(R (R Z7415 u19 19) u77 77),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),Z4789,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1306 u81 81),Z6036,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2084,(R Z6999 u59 59),Z2084,Z2084⟩,⟨Z3105,(R Z7589 u19 19),Z3105,Z3105⟩⟩,⟨⟨Z590,Z5070,Z590,Z590⟩,⟨(R u96 Z1458 96),Z6268,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),(R Z7137 u35 35),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3340,Z7826,Z3340,Z3340⟩⟩⟩,⟨⟨⟨Z147,Z3620,Z147,Z147⟩,⟨Z926,Z5277,Z926,Z926⟩,⟨(R (R Z1733 u33 33) u50 50),Z6636,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7315,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z302,Z3878,Z302,Z302⟩,⟨(R u85 Z1175 85),Z5787,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1956,Z6891,Z1956,Z1956⟩,⟨(R u119 Z2869 119),(R (R Z7453 u35 35) u77 77),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z495,Z4878,Z495,Z495⟩,⟨Z1347,Z6082,Z1347,Z1347⟩,⟨Z2145,Z7045,Z2145,Z2145⟩,⟨(R Z3155 u117 117),(R Z7617 u19 19),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z622,Z5122,Z622,Z622⟩,⟨(R u32 Z1520 32),(R Z6322 u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,(R Z7175 u19 19),Z2314,Z2314⟩,Z3395⟩⟩,⟨⟨⟨Z185,Z3680,Z185,Z185⟩,⟨Z1016,Z5342,Z1016,Z1016⟩,⟨Z1763,Z6740,Z1763,Z1763⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R Z7351 u59 59),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨Z336,Z4212,Z336,Z336⟩,⟨(R u32 Z1210 32),Z5864,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6925,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u122 Z2983 122),(R Z7496 u19 19),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z518,Z4940,Z518,Z518⟩,⟨Z1394,Z6138,Z1394,Z1394⟩,⟨Z2184,(R Z7075 u77 77),Z2184,Z2184⟩,⟨Z3211,Z7711,Z3211,Z3211⟩⟩,⟨⟨Z680,Z5160,Z680,Z680⟩,⟨(R u96 Z1561 96),Z6398,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z7204,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3445⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3758,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5480,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R Z1868 u116 116),Z6795,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2734,(R Z7381 u59 59),Z2734,Z2734⟩⟩,⟨⟨Z366,Z4738,Z366,Z366⟩,⟨(R (R Z1275 u9 9) u17 17),Z5962,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2035 48),Z6954,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3029,Z7539,Z3029,Z3029⟩⟩,⟨⟨Z544,Z5022,Z544,Z544⟩,⟨(R u32 Z1419 32),Z6194,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2237,(R Z7100 u19 19),Z2237,Z2237⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7768 u59 59),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z737,Z5211,Z737,Z737⟩,⟨(R u96 Z1606 96),(R (R Z6444 u19 19) u59 59),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),Z7240,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5260,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),(R Z6582 u35 35),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R Z7297 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z285,Z3861,Z285,Z285⟩,⟨(R u85 Z1129 85),Z5738,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1929,Z6840,Z1929,Z1929⟩,⟨(R Z2783 u117 117),(R (R Z7422 u19 19) u77 77),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z459,Z4828,Z459,Z459⟩,⟨Z1315,(R Z6044 u77 77),Z1315,Z1315⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7007 u35 35) u59 59),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3121,(R Z7596 u19 19),Z3121,Z3121⟩⟩,⟨⟨Z595,Z5078,Z595,Z595⟩,⟨Z1482,(R Z6288 u59 59),Z1482,Z1482⟩,⟨(R u112 Z2281 112),(R Z7144 u35 35),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3357⟩⟩,⟨⟨⟨Z158,Z3637,Z158,Z158⟩,⟨(R Z934 u81 81),Z5287,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6686,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R Z7322 u19 19),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z307,Z3882,Z307,Z307⟩,⟨(R u119 Z1184 119),Z5807,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1967,Z6896,Z1967,Z1967⟩,⟨(R u122 (R u113 Z2924 113) 122),(R (R Z7460 u35 35) u77 77),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z500,Z4910,Z500,Z500⟩,⟨(R u122 Z1351 122),Z6100,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2164,Z7054,Z2164,Z2164⟩,⟨Z3167,(R Z7688 u35 35),Z3167,Z3167⟩⟩,⟨⟨Z632,Z5138,Z632,Z632⟩,⟨(R u32 Z1530 32),(R (R Z6342 u59 59) u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,Z7181,Z2327,Z2327⟩,Z3418⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3703,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1023,Z5368,Z1023,Z1023⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6755 u35 35),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z7360 u59 59),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨(R Z347 u67 67),Z4352,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1229 96),Z5870,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2009 119),(R Z6932 u77 77),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u122 Z2987 122),Z7514,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z522,Z4957,Z522,Z522⟩,⟨Z1398,(R Z6162 u59 59),Z1398,Z1398⟩,⟨Z2217,(R Z7082 u19 19),Z2217,Z2217⟩,⟨(R (R Z3236 u55 55) u59 59),(R Z7725 u59 59),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨Z697,Z5173,Z697,Z697⟩,⟨(R u32 Z1576 32),(R (R Z6413 u19 19) u35 35),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),Z7208,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3451⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3762,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5511,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1873,(R Z6804 u59 59),Z1873,Z1873⟩,⟨Z2754,(R Z7397 u59 59),Z2754,Z2754⟩⟩,⟨⟨Z378,Z4758,Z378,Z378⟩,⟨Z1281,Z5974,Z1281,Z1281⟩,⟨(R u48 Z2050 48),(R Z6964 u19 19),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3038,Z7547,Z3038,Z3038⟩⟩,⟨⟨Z551,Z5056,Z551,Z551⟩,⟨(R u32 Z1430 32),Z6214,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2241,Z7118,Z2241,Z2241⟩,⟨Z3319,(R Z7775 u35 35),Z3319,Z3319⟩⟩,⟨⟨Z741,Z5225,Z741,Z741⟩,⟨(R u32 Z1628 32),(R Z6498 u35 35),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),(R Z7248 u35 35),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z771 u77 77),Z5237,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1638 32),(R Z6534 u35 35),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2408 48),(R (R Z7263 u35 35) u59 59),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z267,Z3816,Z267,Z267⟩,⟨Z1114,Z5586,Z1114,Z1114⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6811 u19 19),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2772,(R Z7404 u77 77),Z2772,Z2772⟩⟩,⟨⟨Z401,Z4771,Z401,Z401⟩,⟨Z1293,(R Z5996 u35 35),Z1293,Z1293⟩,⟨(R u112 Z2067 112),Z6984,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3049 u115 115),(R (R Z7579 u19 19) u35 35),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z562 u67 67),Z5063,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1445 96),(R Z6242 u19 19),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R Z7126 u59 59),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3327,(R (R Z7796 u35 35) u59 59),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3613,Z87,Z87⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5265,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z6604,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R (R Z7305 u59 59) u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z294,Z3869,Z294,Z294⟩,⟨Z1138,Z5748,Z1138,Z1138⟩,⟨Z1937,(R Z6851 u35 35),Z1937,Z1937⟩,⟨(R u119 Z2833 119),(R (R Z7442 u59 59) u77 77),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4861,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1336,Z6058,Z1336,Z1336⟩,⟨Z2130,(R Z7020 u59 59),Z2130,Z2130⟩,⟨Z3141,(R (R Z7604 u19 19) u35 35),Z3141,Z3141⟩⟩,⟨⟨Z612,Z5100,Z612,Z612⟩,⟨Z1499,(R (R Z6300 u19 19) u77 77),Z1499,Z1499⟩,⟨Z2304,Z7153,Z2304,Z2304⟩,Z3378⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3665,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5304,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1755,(R Z6722 u35 35),Z1755,Z1755⟩,⟨(R u112 Z2483 112),(R (R Z7330 u19 19) u59 59),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z318,Z4016,Z318,Z318⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5814,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1973,Z6910,Z1973,Z1973⟩,⟨(R u113 Z2934 113),(R (R Z7472 u59 59) u77 77),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z507,Z4924,Z507,Z507⟩,⟨Z1363,Z6114,Z1363,Z1363⟩,⟨Z2171,Z7063,Z2171,Z2171⟩,⟨(R Z3184 u58 58),(R Z7698 u35 35),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R Z643 u9 9),Z5143,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1535 32),Z6358,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,(R Z7191 u77 77),Z2338,Z2338⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3713,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1038 u116 116),Z5410,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1848,Z6768,Z1848,Z1848⟩,⟨(R u52 (R u51 Z2635 51) 52),(R (R Z7368 u35 35) u59 59),(R u52 (R u51 Z2635 51) 52),(R u52 (R u51 Z2635 51) 52)⟩⟩,⟨⟨Z353,Z4632,Z353,Z353⟩,⟨(R u96 Z1241 96),Z5887,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,(R Z6939 u77 77),Z2018,Z2018⟩,⟨(R u122 Z2993 122),Z7524,(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨(R Z533 u9 9),Z5007,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1404,(R Z6176 u77 77),Z1404,Z1404⟩,⟨Z2229,Z7088,Z2229,Z2229⟩,⟨Z3260,Z7741,Z3260,Z3260⟩⟩,⟨⟨(R Z719 u77 77),Z5186,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1599 96),(R Z6418 u19 19),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),(R (R Z7218 u19 19) u35 35),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3555,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z775,Z5245,Z775,Z775⟩,⟨(R u96 Z1645 96),Z6550,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),(R Z7270 u59 59),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3830,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1121,Z5658,Z1121,Z1121⟩,⟨Z1906,Z6829,Z1906,Z1906⟩,⟨Z2776,(R (R Z7412 u19 19) u77 77),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z4779,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1302 u81 81),Z6012,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2074 112),(R Z6992 u35 35),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z3082 122),(R (R Z7586 u19 19) u59 59),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z567,Z5067,Z567,Z567⟩,⟨(R u96 Z1452 96),(R Z6258 u35 35),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z7130,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3335,Z7811,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z113 u19 19) u35 35),Z3617,(R (R Z113 u19 19) u35 35),(R (R Z113 u19 19) u35 35)⟩,⟨Z921,Z5271,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6626,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),(R Z7311 u35 35),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z298,Z3875,Z298,Z298⟩,⟨Z1148,Z5752,Z1148,Z1148⟩,⟨Z1951,Z6887,Z1951,Z1951⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7446 u77 77),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z489,Z4871,Z489,Z489⟩,⟨Z1341,Z6070,Z1341,Z1341⟩,⟨Z2136,(R Z7038 u77 77),Z2136,Z2136⟩,⟨Z3150,(R Z7611 u19 19),Z3150,Z3150⟩⟩,⟨⟨Z617,Z5116,Z617,Z617⟩,⟨(R u85 Z1507 85),(R (R Z6314 u35 35) u77 77),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2311,(R Z7172 u59 59),Z2311,Z2311⟩,Z3392⟩⟩,⟨⟨⟨Z181,Z3672,Z181,Z181⟩,⟨(R u52 Z1004 52),Z5309,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1760,(R Z6735 u19 19),Z1760,Z1760⟩,⟨(R u113 Z2508 113),Z7345,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z323,Z4148,Z323,Z323⟩,⟨(R u119 Z1193 119),Z5849,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1977,Z6922,Z1977,Z1977⟩,⟨(R u122 Z2978 122),(R (R Z7492 u19 19) u35 35),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z511,Z4932,Z511,Z511⟩,⟨Z1388,Z6130,Z1388,Z1388⟩,⟨(R u122 Z2179 122),(R Z7072 u77 77),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z3201 122),Z7705,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z677,Z5147,Z677,Z677⟩,⟨(R u96 Z1549 96),Z6374,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2345 u77 77),(R Z7197 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3724,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1070 85),Z5459,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1865 u116 116),(R (R Z6784 u35 35) u77 77),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 Z2646 52),(R Z7375 u59 59),(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z359,Z4732,Z359,Z359⟩,⟨(R u96 Z1247 96),Z5954,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2022 119),(R Z6946 u19 19),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u122 Z2997 122),(R Z7534 u35 35),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z539,Z5017,Z539,Z539⟩,⟨Z1409,(R Z6183 u19 19),Z1409,Z1409⟩,⟨Z2233,(R Z7097 u19 19),Z2233,Z2233⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7752 u59 59),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z724,Z5198,Z724,Z724⟩,⟨(R u96 Z1603 96),(R Z6430 u19 19),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),(R (R Z7225 u19 19) u59 59),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3561,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5256,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z6566,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R Z7293 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z281,Z3858,Z281,Z281⟩,⟨(R u85 Z1126 85),Z5723,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1923 u117 117),(R Z6837 u59 59),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2780,(R (R Z7416 u19 19) u77 77),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z447 65),Z4803,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z6038,Z1307,Z1307⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7001 u35 35),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3108,(R Z7590 u19 19),Z3108,Z3108⟩⟩,⟨⟨Z591,Z5071,Z591,Z591⟩,⟨Z1466,Z6274,Z1466,Z1466⟩,⟨(R u112 Z2275 112),(R Z7138 u35 35),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3341,(R Z7832 u59 59),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z148,Z3632,Z148,Z148⟩,⟨(R Z930 u81 81),Z5278,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6646 u59 59),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2475 112),(R Z7318 u59 59),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z303,Z3879,Z303,Z303⟩,⟨(R u85 Z1177 85),Z5788,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1957,(R Z6892 u35 35),Z1957,Z1957⟩,⟨(R u119 Z2870 119),(R (R Z7454 u35 35) u77 77),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z497,Z4900,Z497,Z497⟩,⟨(R u122 Z1348 122),Z6084,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2154,Z7046,Z2154,Z2154⟩,⟨(R Z3156 u117 117),(R (R Z7625 u19 19) u59 59),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z626,Z5127,Z626,Z626⟩,⟨(R u32 Z1521 32),(R Z6324 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,Z7177,Z2315,Z2315⟩,Z3397⟩⟩,⟨⟨⟨Z186,Z3684,Z186,Z186⟩,⟨Z1017,Z5353,Z1017,Z1017⟩,⟨Z1796,Z6741,Z1796,Z1796⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z7353 u35 35),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z341,Z4236,Z341,Z341⟩,⟨(R u32 Z1215 32),Z5865,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,Z6927,Z2004,Z2004⟩,⟨(R u122 Z2984 122),(R (R Z7499 u19 19) u59 59),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z519,Z4942,Z519,Z519⟩,⟨Z1395,Z6142,Z1395,Z1395⟩,⟨Z2189,(R Z7077 u77 77),Z2189,Z2189⟩,⟨(R (R Z3233 u55 55) u59 59),Z7713,(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨Z693,Z5163,Z693,Z693⟩,⟨(R u32 Z1573 32),Z6400,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z7205,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5505,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1869 u116 116),(R Z6797 u35 35),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2748,Z7382,Z2748,Z2748⟩⟩,⟨⟨Z372,Z4741,Z372,Z372⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5964,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R Z6961 u19 19),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3031,Z7541,Z3031,Z3031⟩⟩,⟨⟨Z545,Z5024,Z545,Z545⟩,⟨(R u32 Z1420 32),(R Z6198 u35 35),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2238,(R Z7102 u19 19),Z2238,Z2238⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7769 u35 35),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z738,Z5213,Z738,Z738⟩,⟨(R u96 Z1607 96),(R Z6446 u19 19),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),Z7241,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3578,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5261,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),(R Z6584 u35 35),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),(R (R Z7298 u35 35) u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z287,Z3863,Z287,Z287⟩,⟨(R u85 Z1130 85),Z5743,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1930,Z6841,Z1930,Z1930⟩,⟨(R Z2785 u117 117),(R (R Z7435 u35 35) u77 77),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z471,Z4839,Z471,Z471⟩,⟨Z1321,Z6046,Z1321,Z1321⟩,⟨Z2110,Z7009,Z2110,Z2110⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7597 u19 19) u35 35),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z599,Z5083,Z599,Z599⟩,⟨Z1485,Z6290,Z1485,Z1485⟩,⟨(R u112 Z2285 112),Z7145,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3359⟩⟩,⟨⟨⟨Z159,Z3639,Z159,Z159⟩,⟨Z967,Z5293,Z967,Z967⟩,⟨Z1749,Z6688,Z1749,Z1749⟩,⟨(R u112 Z2479 112),(R (R Z7323 u19 19) u35 35),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z308,Z3884,Z308,Z308⟩,⟨(R u85 Z1185 85),Z5808,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1969,(R Z6899 u59 59),Z1969,Z1969⟩,⟨(R u122 (R u113 Z2927 113) 122),(R Z7461 u77 77),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z501,Z4911,Z501,Z501⟩,⟨(R u122 Z1352 122),Z6102,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u122 Z2165 122),(R Z7055 u19 19),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R Z3179 u58 58),Z7689,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z633,Z5139,Z633,Z633⟩,⟨(R u32 Z1531 32),(R Z6346 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,Z7183,Z2329,Z2329⟩,Z3420⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3704,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1027,Z5371,Z1027,Z1027⟩,⟨Z1818,Z6756,Z1818,Z1818⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7361,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨(R Z348 u67 67),Z4452,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1232 96),Z5871,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,(R (R Z6933 u19 19) u77 77),Z2014,Z2014⟩,⟨(R u122 Z2988 122),Z7515,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z529,Z4969,Z529,Z529⟩,⟨Z1400,(R Z6164 u59 59),Z1400,Z1400⟩,⟨Z2218,Z7084,Z2218,Z2218⟩,⟨(R u119 Z3248 119),(R Z7733 u35 35),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z714,Z5178,Z714,Z714⟩,⟨(R u32 Z1578 32),(R (R Z6414 u19 19) u35 35),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z7210,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3452⟩⟩,⟨⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1095,Z5537,Z1095,Z1095⟩,⟨Z1880,(R Z6807 u19 19),Z1880,Z1880⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7398 u19 19) u77 77),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z379,Z4759,Z379,Z379⟩,⟨Z1283,(R Z5978 u19 19),Z1283,Z1283⟩,⟨(R u112 Z2058 112),(R Z6966 u19 19),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3041,(R Z7550 u59 59),Z3041,Z3041⟩⟩,⟨⟨Z554,Z5058,Z554,Z554⟩,⟨(R u32 Z1431 32),(R Z6226 u59 59),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),(R Z7119 u35 35),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3321,(R Z7777 u35 35),Z3321,Z3321⟩⟩,⟨⟨Z742,Z5226,Z742,Z742⟩,⟨(R u32 Z1629 32),Z6502,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),Z7249,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35519 ok35519)
