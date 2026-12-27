import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s13062 : Store4 := (node (node (node (node (node (lf 2113540) (lf 12684992669) (lf 139654621479094) (lf 7600869298665473605672)) (node (lf 119309428007061) (lf 121509793849485) (lf 3227941) (lf 91268860657676)) (node (lf 22542605918217) (lf 1810651) (lf 3342703) (lf 22542605918217)) (node (lf 8781505959233624260750) (lf 1621361843598065704) (lf 6715425574329711493144) (lf 8781505959233624260750))) (node (node (lf 1630375) (lf 12819226783) (lf 8389501021) (lf 7822320299542938452008)) (node (lf 119859250970779) (lf 8781587041621250719886) (lf 3506477) (lf 1212436)) (node (lf 1400875) (lf 16980353243) (lf 6198808653873847435288) (lf 1400875)) (node (lf 846777897163456660) (lf 1958123) (lf 7600959361861928157208) (lf 846777897163456660))) (node (node (lf 1171471) (lf 179226167328839) (lf 3260675) (lf 9150512897748741242926)) (node (lf 990895282651873420) (lf 1786070) (lf 3260743) (lf 1359910)) (node (lf 90671650296583557193433100) (lf 14967038111) (lf 8855148807692109463576) (lf 90671650296583557193433100)) (node (lf 12416639129) (lf 69826572574767) (lf 6346436651858344083484) (lf 12416639129))) (node (node (lf 792713258540826760) (lf 1044953874766045320) (lf 3211535) (lf 84671522357256)) (node (lf 125355869667493) (lf 8120901719) (lf 3318163) (lf 129755660517446)) (node (lf 61026049810471) (lf 15705358564) (lf 9297915701458217795608) (lf 61026049810471)) (node (lf 4094124085) (lf 13577312604388730732592) (lf 6715371534432717832222) (lf 4094124085)))) (node (node (node (lf 1409392645) (lf 4228341815) (lf 2039929) (lf 9150395800859894513704)) (node (lf 1269787) (lf 1062970472298815690) (lf 3227943) (lf 90169483231246)) (node (lf 97318121824421) (lf 1794251) (lf 3482023) (lf 97318121824421)) (node (lf 11879702697) (lf 132506789388489) (lf 6863008534118911098904) (lf 11879702697))) (node (node (lf 22541129293829) (lf 516157) (lf 210015244501054) (lf 7822347321140702724136)) (node (lf 10478020865789331144716) (lf 5436448841) (lf 3359035) (lf 111060607123476)) (node (lf 163831125229611) (lf 14832803997) (lf 6198817661073102192664) (lf 163831125229611)) (node (lf 1499191) (lf 1925291) (lf 8855337958876459368472) (lf 1499191))) (node (node (lf 1216014782356914191) (lf 15503794375) (lf 3326211) (lf 8043681235024925491252)) (node (lf 52228882882575) (lf 14832803989) (lf 3195211) (lf 1392682)) (node (lf 103915460059301) (lf 778333) (lf 6346436649659320827928) (lf 103915460059301)) (node (lf 16711622837) (lf 132507192058031) (lf 7379454319987958022172) (lf 16711622837))) (node (node (lf 117110136348821) (lf 181425459019851) (lf 3457297) (lf 111059801817096)) (node (lf 1324087980348211239) (lf 14564384921) (lf 3490145) (lf 130855440597066)) (node (lf 97318524510375) (lf 129757943210148) (lf 7600833261072361553944) (lf 97318524510375)) (node (lf 4094074909) (lf 1085498367919390896) (lf 7822176178857304195102) (lf 4094074909)))) (node (node (node (lf 1237129) (lf 8523341871) (lf 136904768684216) (lf 7896026211044618059816)) (node (lf 1270064574955225115) (lf 61028197556295) (lf 3162411) (lf 108861181181966)) (node (lf 128105521160359) (lf 6241869853) (lf 3187075) (lf 128105521160359)) (node (lf 11879686289) (lf 9150666052579048063144) (lf 7896026202248525037592) (lf 11879686289))) (node (node (lf 1155085) (lf 1564849) (lf 2089151) (lf 7379535393577343860780)) (node (lf 103914386186389) (lf 16174948559) (lf 3375425) (lf 111060741341206)) (node (lf 128654538801323) (lf 1826911) (lf 6715326495137909162008) (lf 128654538801323)) (node (lf 12819292327) (lf 1639371844329504812) (lf 7896134288639582126104) (lf 12819292327))) (node (node (lf 11745353871) (lf 57729796874311) (lf 3482023) (lf 8043681236124437119030)) (node (lf 1351717) (lf 52232641372183) (lf 3342667) (lf 130853293113386)) (node (lf 130303739125901) (lf 1827033) (lf 6862945483724127797272) (lf 130303739125901)) (node (lf 1531963) (lf 140203773255855) (lf 9371702679952213475356) (lf 1531963))) (node (node (lf 116560313417877) (lf 128656686547147) (lf 3195163) (lf 6051198665889813790732)) (node (lf 100617059377319) (lf 16711885001) (lf 3211625) (lf 100617059377319)) (node (lf 131403384971431) (lf 15638257831) (lf 7379481339386699038744) (lf 131403384971431)) (node (lf 8389107741) (lf 696373) (lf 7379508364282998194206) (lf 8389107741)))) (node (node (node (lf 1368207) (lf 17114325179) (lf 139654890078394) (lf 7822257249148155150376)) (node (lf 102265185861787) (lf 131405666967755) (lf 3326251) (lf 130851414065166)) (node (lf 6789194545579406164104) (lf 8389369885) (lf 3359103) (lf 6789194545579406164104)) (node (lf 3557072917) (lf 9150666052578913616040) (lf 7379535382582227583000) (lf 3557072917))) (node (node (lf 94568470151309) (lf 104466222612656) (lf 3195139) (lf 7600959373956556062766)) (node (lf 103914386137229) (lf 8855378520966094717072) (lf 3506497) (lf 108861986488346)) (node (lf 33538124898341) (lf 14967070927) (lf 7600770210677578252312) (lf 33538124898341)) (node (lf 8120639543) (lf 132507057823917) (lf 7896161310237346398232) (lf 8120639543))) (node (node (lf 44531361898505) (lf 972891882211819656) (lf 3178761) (lf 8043681238323460374586)) (node (lf 99517413531813) (lf 1761479) (lf 3424597) (lf 1933420)) (node (lf 8707709976289488486540) (lf 122060556402896) (lf 7895963151853741735960) (lf 8707709976289488486540)) (node (lf 12819325099) (lf 9372022478413690945710) (lf 7379535384781250838556) (lf 12819325099))) (node (node (lf 1252047977422454807) (lf 59929625469003) (lf 3440925) (lf 84671790792716)) (node (lf 12282355879) (lf 51133398212635) (lf 3342701) (lf 12282355879)) (node (lf 7010555477762724118670) (lf 1892551) (lf 8043564126041450856472) (lf 7010555477762724118670)) (node (lf 16980091067) (lf 1675407239156498484) (lf 6641611585233067819048) (lf 16980091067))))) (node (node (node (node (lf 872488965) (lf 16980091053) (lf 136354878636214) (lf 7822230227550390878248)) (node (lf 828746454143238280) (lf 130305886871693) (lf 3309861) (lf 91268860657676)) (node (lf 57727112241189) (lf 14832853147) (lf 3375473) (lf 57727112241189)) (node (lf 3288719377) (lf 132506789404873) (lf 7379508360984463310872) (lf 3288719377))) (node (node (lf 891803995751956616) (lf 17114325167) (lf 1711436585126035516) (lf 7896107275837910876200)) (node (lf 1286173) (lf 8781650092566125297806) (lf 3359023) (lf 108861583835156)) (node (lf 32438747504683) (lf 14832853149) (lf 6420169582758764707864) (lf 32438747504683)) (node (lf 103366442524836) (lf 16040943819) (lf 7822320290746845429784) (lf 103366442524836))) (node (node (lf 25840603766799) (lf 118211393167559) (lf 3285391) (lf 7379517383576880857140)) (node (lf 1302559) (lf 6241820693) (lf 3293511) (lf 111061815083046)) (node (lf 90673421238059478307602444) (lf 17114587343) (lf 9150296712871999160344) (lf 90673421238059478307602444)) (node (lf 16711622839) (lf 1648379043718479918) (lf 6420223628153316507676) (lf 16711622839))) (node (node (lf 936845489248256136) (lf 1663051) (lf 3244303) (lf 91268592222216)) (node (lf 125356406538405) (lf 14564384981) (lf 3375457) (lf 130855172161606)) (node (lf 61026049810447) (lf 15906709733) (lf 9371702677753190219800) (lf 61026049810447)) (node (lf 4094124077) (lf 132507192107217) (lf 6862945487022662680606) (lf 4094124077)))) (node (node (node (lf 2483134469) (lf 8523341883) (lf 1693419987324829752) (lf 9371756729744811786280)) (node (lf 50031738724379) (lf 1062963875027697804) (lf 3260711) (lf 91268994875406)) (node (lf 101716168335525) (lf 1794203) (lf 3178869) (lf 101716168335525)) (node (lf 11879702673) (lf 128108474212521) (lf 7379517368183718068248) (lf 11879702673))) (node (node (lf 40133315338245) (lf 1441185969646010416) (lf 1720444884026638398) (lf 9150512894450206359592)) (node (lf 10478164980977407000588) (lf 7583965201) (lf 3391803) (lf 130851816718356)) (node (lf 102816082665643) (lf 16980353229) (lf 6346391613663047041048) (lf 102816082665643)) (node (lf 31339772698647) (lf 1941613) (lf 9150485864056349065240) (lf 31339772698647))) (node (node (lf 1216014783430656015) (lf 14430101703) (lf 3350935) (lf 7379535399074901999670)) (node (lf 855771350710796430) (lf 120960776315028) (lf 3244363) (lf 108863060230186)) (node (lf 95119232770189) (lf 761945) (lf 6420223625954293252120) (lf 95119232770189)) (node (lf 12416524441) (lf 140203907735759) (lf 7600815248872875294748) (lf 12416524441))) (node (node (lf 98966516727957) (lf 120410416455883) (lf 3522833) (lf 127552476479496)) (node (lf 161631296618535) (lf 14564368585) (lf 3514795) (lf 130855172161606)) (node (lf 131403519221931) (lf 16040927463) (lf 6641611576436974796824) (lf 131403519221931)) (node (lf 8389107765) (lf 1085498367650955440) (lf 9150341752166807830558) (lf 8389107765)))) (node (node (node (lf 1368201) (lf 12819325111) (lf 16980336827) (lf 8043600163634562908200)) (node (lf 1270064576834289691) (lf 43435743043599) (lf 3195179) (lf 111060204470286)) (node (lf 97318121808009) (lf 6241820749) (lf 3219847) (lf 97318121808009)) (node (lf 16174686381) (lf 8855486620552901755048) (lf 9150404799263056248856) (lf 16174686381))) (node (node (lf 9887797121270329483268) (lf 1548473) (lf 17114718399) (lf 7527172396562072010796)) (node (lf 121506572230805) (lf 14027432137) (lf 3408193) (lf 8707773012386257649686)) (node (lf 128655344107691) (lf 6376087639) (lf 6862900447727854010392) (lf 128655344107691)) (node (lf 855785096552431766) (lf 1639378441399271468) (lf 8043708241229526974488) (lf 855785096552431766))) (node (node (lf 1187857) (lf 57729259986953) (lf 3514795) (lf 9150485880549023481910)) (node (lf 24741763391493) (lf 1540282755513507910) (lf 3375437) (lf 1622086)) (node (lf 97318390243469) (lf 1827025) (lf 7379454317788934766616) (lf 97318390243469)) (node (lf 1414164371881812010) (lf 9372026984762366017742) (lf 7379472334386467536924) (lf 1414164371881812010))) (node (node (lf 1237015) (lf 128657491853515) (lf 3277083) (lf 6124985642184786214924)) (node (lf 11745435815) (lf 14564270233) (lf 3309929) (lf 11745435815)) (node (lf 131404458746027) (lf 1958119) (lf 7600842268271616311320) (lf 131404458746027)) (node (lf 12685107381) (lf 8389599285) (lf 7600959365160463040542) (lf 12685107381)))) (node (node (node (lf 1630351) (lf 12819292335) (lf 139654889947322) (lf 7896044225443127574568)) (node (lf 119857371906203) (lf 131405666967751) (lf 3375405) (lf 84672327663636)) (node (lf 8560081976655523119240) (lf 105181121517887267174711324) (lf 3383707) (lf 8560081976655523119240)) (node (lf 11363464596172608667668) (lf 16040960235) (lf 7600896311467144855576) (lf 11363464596172608667668))) (node (node (lf 112160656195725) (lf 1630279) (lf 3219847) (lf 7822320302841473335342)) (node (lf 121506572181645) (lf 14631485652) (lf 3162439) (lf 1343524)) (node (lf 59926403964965) (lf 17114587355) (lf 7822131139562495524888) (lf 59926403964965)) (node (lf 8120639541) (lf 139104127590573) (lf 9150548914451132366872) (lf 8120639541))) (node (node (lf 10035389090457605750792) (lf 1044949476249747592) (lf 3178765) (lf 76974940848136)) (node (lf 125905692598437) (lf 1761431) (lf 3359063) (lf 1949806)) (node (lf 1433647) (lf 1892581) (lf 8043537104443686584344) (lf 1433647)) (node (lf 12550758555) (lf 1974385) (lf 9150485866255372320796) (lf 12550758555))) (node (node (lf 14429708439) (lf 59928551710733) (lf 3473693) (lf 84671790792716)) (node (lf 15503581351) (lf 52232909840411) (lf 3244399) (lf 15503581351)) (node (lf 8781442908838841073806) (lf 1892519) (lf 8855220865286147522584) (lf 8781442908838841073806)) (node (lf 12685058221) (lf 16711868599) (lf 7600842277067709333544) (lf 12685058221))))) (node (node (node (node (lf 1409359877) (lf 16980091037) (lf 1144050660230742198) (lf 7896017203845363302440)) (node (lf 972861642219094152) (lf 130306155323533) (lf 3162407) (lf 1146892)) (node (lf 57727112241161) (lf 14967070923) (lf 3408241) (lf 57727112241161)) (node (lf 7583703057) (lf 128108608430249) (lf 7600869289869380583448) (lf 7583703057))) (node (node (lf 1122313) (lf 17114325151) (lf 139104060407996) (lf 9150485872852442087464)) (node (lf 15944730714125) (lf 8781650092566125265038) (lf 3391797) (lf 127553281785876)) (node (lf 163830319906859) (lf 14832804045) (lf 7379400274593406222360) (lf 163830319906859)) (node (lf 103366442524820) (lf 16040943787) (lf 7896107267041817853976) (lf 103366442524820))) (node (node (lf 43432789811215) (lf 13893181639) (lf 3293443) (lf 7822320306140008218676)) (node (lf 17044242358287) (lf 1531274456747122708) (lf 3342663) (lf 129753513033766)) (node (lf 97318390292645) (lf 14966972575) (lf 9297870665461944008728) (lf 97318390292645)) (node (lf 12416622761) (lf 1648386740299874350) (lf 6641584557038233780252) (lf 12416622761))) (node (node (lf 99516339658901) (lf 181424653697099) (lf 3293455) (lf 93467615510536)) (node (lf 125356406571173) (lf 14564384969) (lf 3408225) (lf 127556905664586)) (node (lf 61026049777679) (lf 15638241445) (lf 6420241640352802766872) (lf 61026049777679)) (node (lf 4094124061) (lf 132506789224625) (lf 7379454321087469649950) (lf 4094124061)))) (node (node (node (lf 2483200005) (lf 4228309039) (lf 16712016089) (lf 7379517376979811090472)) (node (lf 50031738740763) (lf 1062970472097464460) (lf 3309863) (lf 93468018163726)) (node (lf 128104447402149) (lf 6241869909) (lf 3252619) (lf 128104447402149)) (node (lf 16174686383) (lf 132506789159081) (lf 7600878297068635340824) (lf 16174686383))) (node (node (lf 40134926016521) (lf 1564861) (lf 1720444884026638398) (lf 7896161319033439420456)) (node (lf 10478164998020038557708) (lf 14027448525) (lf 3473723) (lf 8781388851895389683734)) (node (lf 129204361732267) (lf 14832738461) (lf 6420178589958019465240) (lf 129204361732267)) (node (lf 34638307581975) (lf 62129722466349) (lf 9371846792941266337816) (lf 34638307581975))) (node (node (lf 1216014783430770703) (lf 1035945575865450695) (lf 3416479) (lf 7822320307239519846454)) (node (lf 999886538786652302) (lf 1761367) (lf 3260747) (lf 111062083518506)) (node (lf 130303739125925) (lf 1585318752055656528) (lf 6641584554839210524696) (lf 130303739125925)) (node (lf 16711622825) (lf 140203773485231) (lf 7895963154052764991516) (lf 16711622825))) (node (node (lf 116558702772373) (lf 129206509478091) (lf 3211543) (lf 130851011411976)) (node (lf 161631833489447) (lf 16711885013) (lf 3539297) (lf 161631833489447)) (node (lf 131403519221927) (lf 1908967) (lf 6715398552731947221016) (lf 131403519221927)) (node (lf 4094009373) (lf 1085497268139327664) (lf 7379472335485979164702) (lf 4094009373)))) (node (node (node (lf 1630345) (lf 12819325103) (lf 17114554555) (lf 9150404808059149271080)) (node (lf 102815008792731) (lf 61028197556239) (lf 3244331) (lf 127552879132686)) (node (lf 101716168319113) (lf 6241820701) (lf 3416479) (lf 101716168319113)) (node (lf 16174686377) (lf 9150634525732254580904) (lf 9297978751853001097240) (lf 16174686377))) (node (node (lf 9887797121271134789636) (lf 1548465) (lf 3162371) (lf 7822320301741961707564)) (node (lf 103914386186381) (lf 14027432081) (lf 3440961) (lf 90170288537626)) (node (lf 128655344124075) (lf 8523604059) (lf 7379409281792660979736) (lf 128655344124075)) (node (lf 1515577) (lf 132507057873069) (lf 9150512885654113337368) (lf 1515577))) (node (node (lf 9346855575561) (lf 128107132035271) (lf 3547567) (lf 7822320309438543102010)) (node (lf 1315075283132653572) (lf 1777879) (lf 3490125) (lf 1654858)) (node (lf 103915460010125) (lf 1810641) (lf 7600815246673852039192) (lf 103915460010125)) (node (lf 1414164371881811994) (lf 9372026984762366017710) (lf 7379481341585722294300) (lf 1414164371881811994))) (node (node (lf 47832447049751) (lf 128657491869899) (lf 3375389) (lf 81373255860236)) (node (lf 12282306727) (lf 16711884953) (lf 3342697) (lf 12282306727)) (node (lf 131403384971407) (lf 16040911047) (lf 7822203197156533583896) (lf 131403384971407)) (node (lf 12685107373) (lf 8120868917) (lf 7822320294045380313118) (lf 12685107373)))) (node (node (node (lf 1368215) (lf 12819292319) (lf 138554170359994) (lf 8043618178033072422952)) (node (lf 981886983952629915) (lf 131406606491847) (lf 3391789) (lf 90169885884436)) (node (lf 8560118009301034123400) (lf 14832853205) (lf 3441023) (lf 8560118009301034123400)) (node (lf 101716973625493) (lf 1941739) (lf 7896044216647034552344) (lf 101716973625493))) (node (node (lf 112161729937549) (lf 179225630408775) (lf 3227907) (lf 9150485876150976970798)) (node (lf 990878240020267148) (lf 1753300) (lf 3211591) (lf 108862657576996)) (node (lf 59926403964941) (lf 14967070879) (lf 7895918115857467949080) (lf 59926403964941)) (node (lf 12416639157) (lf 1957999) (lf 6198817663272125448220) (lf 12416639157))) (node (node (lf 10035389090457605734408) (lf 1044953874296258696) (lf 3244301) (lf 78074452492296)) (node (lf 125906229502117) (lf 1777753) (lf 3359067) (lf 111063962566726)) (node (lf 34637770743847) (lf 1925349) (lf 8855193843688383250456) (lf 34637770743847)) (node (lf 855787295844155546) (lf 62129856946281) (lf 6420223629252828135454) (lf 855787295844155546))) (node (node (lf 13745439023113) (lf 12249124504285802504204) (lf 3490077) (lf 90169349013516)) (node (lf 1035927981531660455) (lf 1558297154291458074) (lf 3285391) (lf 1035927981531660455)) (node (lf 8781505959783715651726) (lf 1908841) (lf 9150368770466037219352) (lf 8781505959783715651726)) (node (lf 12685058205) (lf 139654621610198) (lf 6715425583125804515368) (lf 12685058205))))) (node (node (node (node (lf 2483101701) (lf 1564735) (lf 139653413519542) (lf 8043591156435308150824)) (node (lf 972878684850667656) (lf 130306960629901) (lf 3211559) (lf 130851279847436)) (node (lf 57727112224777) (lf 1827035) (lf 3457393) (lf 57727112224777)) (node (lf 11879702701) (lf 136905372803301) (lf 7896017195049270280216) (lf 11879702701))) (node (node (lf 13745036271621) (lf 9371806279240076607646) (lf 2089087) (lf 9298059825442386935848)) (node (lf 51129237069845) (lf 8781650092016033906830) (lf 3424565) (lf 130851816718356)) (node (lf 163831125213227) (lf 16980353237) (lf 7600761203478323494936) (lf 163831125213227)) (node (lf 846777897163456660) (lf 1925323) (lf 8043681219631762702360) (lf 846777897163456660))) (node (node (lf 43433863553039) (lf 14430052551) (lf 3318163) (lf 7896107282434980642868)) (node (lf 34636696838159) (lf 14564368533) (lf 3162443) (lf 130853024677926)) (node (lf 97318390292621) (lf 17114587295) (lf 9371657641756916432920) (lf 97318390292621)) (node (lf 12416622745) (lf 132507192090799) (lf 6715371533333206204444) (lf 12416622745))) (node (node (lf 117108525703317) (lf 181425459003467) (lf 3408145) (lf 1114120)) (node (lf 1368103) (lf 16711885015) (lf 3473761) (lf 129755928952906)) (node (lf 91277957943850287122169894) (lf 15906676901) (lf 7379472332187444281368) (lf 91277957943850287122169894)) (node (lf 4094074925) (lf 1085498367919587504) (lf 7600815249972386922526) (lf 4094074925)))) (node (node (node (lf 1171593) (lf 8523341879) (lf 16712016057) (lf 7822239234749645635624)) (node (lf 1270046982769180699) (lf 1695823) (lf 3326247) (lf 1163278)) (node (lf 128104984289447) (lf 6241869901) (lf 3424633) (lf 128104984289447)) (node (lf 11879686313) (lf 136904835670185) (lf 7822239225953552613400) (lf 11879686313))) (node (node (lf 9740205152083657170948) (lf 1564857) (lf 2089199) (lf 9150548923247225389096)) (node (lf 86322065875085) (lf 14027448521) (lf 3350935) (lf 1228822)) (node (lf 102266259734699) (lf 16980353181) (lf 6641539518842936737816) (lf 102266259734699)) (node (lf 12416639143) (lf 68726792233005) (lf 7822347312344609701912) (lf 12416639143))) (node (node (lf 11745239183) (lf 1646665) (lf 3449251) (lf 7896107283534492270646)) (node (lf 999903581552427150) (lf 48934106488855) (lf 3293515) (lf 129753781469226)) (node (lf 103915460059277) (lf 1827037) (lf 6715371531134182948888) (lf 103915460059277)) (node (lf 16711622809) (lf 131407411798191) (lf 9150341751067296202780) (lf 16711622809))) (node (node (lf 116560313385109) (lf 129207314800843) (lf 3277079) (lf 111059801817096)) (node (lf 161631833538599) (lf 14564368537) (lf 3178857) (lf 161631833538599)) (node (lf 105015105904807) (lf 15638257863) (lf 6862972505321892069400) (lf 105015105904807)) (node (lf 8389107757) (lf 991285) (lf 7379481342685233922078) (lf 8389107757)))) (node (node (node (lf 1237135) (lf 12819325087) (lf 139654890078426) (lf 7379535391378320605224)) (node (lf 120407194837147) (lf 61028197523471) (lf 3309867) (lf 129751902421006)) (node (lf 128105521160357) (lf 8389369933) (lf 3506557) (lf 128105521160357)) (node (lf 1482805) (lf 9150666052579047833768) (lf 9371765728147973521432) (lf 1482805))) (node (node (lf 112711552966797) (lf 1515697) (lf 3187075) (lf 7379508373079091216430)) (node (lf 121506572230797) (lf 16174948553) (lf 3473729) (lf 1261594)) (node (lf 1417261) (lf 8523604055) (lf 7526983234382605828120) (lf 1417261)) (node (lf 3825655861) (lf 139104396091621) (lf 9371873814539030609944) (lf 3825655861))) (node (node (lf 26939175854089) (lf 128107668906183) (lf 3383707) (lf 7896107285733515526202)) (node (lf 1315079681179164676) (lf 14564384919) (lf 3391829) (lf 1900648)) (node (lf 130303739076749) (lf 1777873) (lf 7822176175558769311768) (lf 130303739076749)) (node (lf 12685107371) (lf 8855513644349823500462) (lf 7379517370382741323804) (lf 12685107371))) (node (node (lf 1252030385236410391) (lf 1679437) (lf 3391773) (lf 81373255860236)) (node (lf 15503532199) (lf 1794139) (lf 3178861) (lf 15503532199)) (node (lf 131404458746023) (lf 16040911015) (lf 7895990173451506008088) (lf 131404458746023)) (node (lf 12685107357) (lf 8389304373) (lf 9150485867354883948574) (lf 12685107357)))) (node (node (node (lf 1630359) (lf 17114325175) (lf 139653681987770) (lf 7527172394363048755240)) (node (lf 119859250954395) (lf 8191291231262545068174) (lf 3457325) (lf 90169885884436)) (node (lf 8560118009301034107016) (lf 14832853197) (lf 5829873772398985314328) (lf 8560118009301034107016)) (node (lf 103915996881045) (lf 15906726059) (lf 7527172385566955733016) (lf 103915996881045))) (node (node (lf 112161730035853) (lf 179226167279687) (lf 3252619) (lf 7822347324439237607470)) (node (lf 990895282651873428) (lf 1786068) (lf 3227975) (lf 130852890460196)) (node (lf 59926403915789) (lf 14967038159) (lf 8043492068447412797464) (lf 59926403915789)) (node (lf 12416639145) (lf 69826572574799) (lf 7379409283991684235292) (lf 12416639145))) (node (node (lf 114908697043081) (lf 8560262142083443769480) (lf 3326221) (lf 81372987424776)) (node (lf 98967590600869) (lf 5973401685) (lf 3178845) (lf 127556637229126)) (node (lf 25841409253391) (lf 1925351) (lf 9150341748868272947224) (lf 25841409253391)) (node (lf 1548349) (lf 13577312605488242360368) (lf 6641584558137745408030) (lf 1548349))) (node (node (lf 48929945346069) (lf 114912724082829) (lf 3178789) (lf 90169349013516)) (node (lf 1384489) (lf 14832853195) (lf 3309935) (lf 1384489)) (node (lf 8781505959783715618958) (lf 1621357445551554600) (lf 9371729699350954491928) (lf 8781505959783715618958)) (node (lf 16980091061) (lf 139654621610166) (lf 7379508369780556333096) (lf 16980091061))))))
set_option maxRecDepth 524288 in
private def p13062 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x94003800300b2015c014802b0112020405185170a5e14d4294851f0bba077c1008205017214ac2a283170a6e0acc26a867f04c20e2c07244d585e20bac2a183af87ea14ea18bc317075e12860a1827d094213ac26a45dd80ae009c0628081004a00a401580890146145c297851f0a6a14a40398239031e06540c4852b0a821c6c02385390422146c06085bf86520cbc29d856187ee151228dc0bb0ac108460f38003000e0cc41a1854704220f042db807708da10ec238808f02460504215851b093516de0db822b085a16ce258851b8a3614622b0c2af06b20bac0374517804a00a4013802b0112031404080a300e6010406580cd043a0884112835106a60d041a285270a2e152c02385548a4f15c402385a08a2f009427b8261070a1012284c1e1036e1292282c57f008e16da13bc56d008e1632074c56b008e1612056c523008e149a051c0730082020c043835105de0bcc17a80cd0bea17dc2df806507ea17c2045c0d90071020607480c5011201cc013802900ae01040028003000e0204045822f0196028c0568529038a01ac338810b0ce502b611b8233038e072c0e085050bc602b406f867e815b19f4071835b06ce0564341812b01f9022e0128007000600140148027005603a40408073011609dc11680a3018a02b42948535088e0694051844700da068c1758683021a008412e40ad814601cc041808705ba0bbc17980710bca17d418a85090bda07b4056450981b219fa13bc0c504ed13de1c7841084ef028c13b8529088e19d427b819f0cf913de3408239021219f2223c06b0ced09de0518073010e09dc16e82ef05e617b42fa81ed062a02b60568479089e1364162414783d213da040c0a3018a0224039802b004e00a402b8053008200140038025010200e401d814b028e08bc0658509039614142f185e502560bcc15985dd008e179c211c24504b1051e05180530072052c0a3808b084614a429a8119023e0e2c07b82808847028c01c8083010e0bbc1798071086e1792140c3a906c109de21180828117022402080cb011209dc0458280886f036421b4081814603140448073004e00a402b8041000a001c0408447045e08cc06581dd03a61414284c529038a01ac34e450583ca06d40e381cb0382177c2f084f784121296252819a888f02040028007088e1a72267c37106c1111e04080a3018a01cc015802900a60094223803888fb0d8c1b0444781120104223822d08fa068c035447d810e0bbc0d18070888f032c211806b086f07ec0d14423810e0bbc17980710bca0d2e0fd818f047102060518053010200e218cc36701c90a0602080cd04420d4419e8345010e15e402385b284ef0104066821704420d441a2808704cf166c023856e83a7178c0e58532810302040abc0050d410206040826302ae028c062808900e600ac0148053008200ec0e9822f033a032c035807103960c942f282b30511074e02980a3007609dc01280410052009c0158073011203140aa871f01160794040815302ae04dc02b8059000a000c38c80d90472081c195828106320d2c0e980ad08ee11f4133844d08a6131c26484cf0a0a145c21b843b088e108c27784f708da125c03b8125076206e40b1838107bd0a062b0850b0c4d074e0f2800500061b3c0e984a904ce115c2638475086e02b427b83190765020600286a10daa014c051803b004a0104014802b00e6022406280e9050209fc36080210a1208bc0ce871d0216032c03583650bca020412f450981d200940208029004e00ac0398089018a028c0aa86c10a12054c0ab871901b2037411c8425074e10641b0822506e2096c2f2471f8a121c7c117819d019601ac0e585e28a130774284822f0e3203642f2850b0a511c8610981dc8e3f1c6406c85510a16185a38ec19d0216038a38cc06b0e3201c238dc5ef0a1614b2195c32b08491c6617780868d0f0ddc07e450b85e6021a284c217019511862308513099112de1bd84b689b7013423784be81d303a4266c0030d0912de1bc802289170e84239c37306c111be2868462888710bc1b98406887f0e841b0440987420f4a1a5c31906950fe61ef822b0a0e142425b40e981d2028c003805307f1024e04984730886133413443f980721aec0a586c885a7052c01c41ad892206ae28884f681d303a4014815f0e0a124c09240e98052009c062815f01d206b40d58057000a000c0f682d3069702b41a4c71908ed0b4e06280270052057c07481a9035606b42378079059a07b400380050006015c252819b026e028c0298315063203ac2428489086e10fc2858463009a0b4c14b83f9081200e4343837308050b4e11584b108ae136c1a5834905a511be0af802908de110c24580ea894b129438cc44d096608aa074c0e900ee122c27ec4fd08dd1c3e387823c8987138426147098e1209a221ec43d0001126623f84848897112c24c4717892e1c560008445888e111237dc6fb0479123e225848e8e27123c120844b09891c4628984608e1f130c270848c899714342654495892a035421f84808e1b0584092470b82ca03ba23fc51108fd116e288845a8e13000426587078a1a10f2382c48701d51c0e134870189c2133a37fc2690dfb090437dc6f509911be606b86f7800211fc28884348deb144c25e46f38a1a1252378c493090f144c24346ef85220902376c1610251) (ReplayFast.packedGroup 6 0xb7e02080cf068e0d141a08351066207cc11c818f0312149c28280ad09ee0b7c0f680a908ea11dc23d8457089a114428c84b3093e050417e82c5858a09da17ec20f085a08ac0b181b90af90b7e2b280470ad108460408037004e00a4002800304210b160d9837b07f908a619e809e842301cc02080cf067a0cc4108854d0a42156c0f480a90622089e23a845709ba0bf2108c041019e0cf40658053034e027a104c0f1036507be2c58583017616620d3c0890347063c0cdc1f50471022601c8446810300dc039802b0052015c02c8041000a000c0038025010206d41178237038e072c0e081cf0196033c198835106a60cf41a08345068e0214044809500ce066c0d180bb0c261844048860e8347186c30e80910c31066e303860301221812044c029006e00ac02b80050006027c04485ff0b9207a40cd80a8811300dc014805700b201040028003000e009404481a3033602a42e885c50b8e083c2db83bd03b605f20cdc005000e11dc23c844d089e12cc253822b0336182c10785fc834708a40d185d10b9a17142e782e103ce1704095817902fa00841de825f085a0df428e840b089e143a0d1c1e90c0e1824302831105c2043e055834d08ee145427240898112043c0b3c1e9015211e422784a70335043e2e580470b8502262fc80470c0102060398083010e0b741a882ef05e60bd417480cd019e081c10b821d04420894044809700ca043c0918167061a020432385090c9d059e32485090ca1048e32285090c99043e32a86570cb2024618680808113081c04486170c4a18342e481e50372023e1a480a8811301c41188207011217542eb85db0bb206e404780d90ba6078c091822b028212cc28a849c811308c404480a908f211ec227845109b2127c04780d901220c5416240918c6a195431d81230281023e08c811f06e21012044c22d03ca07b431880d90345020619982de806f015c0148027005603140408037008201cc044822f0196024429481cd0a86001c00281c50a5e06fc29880bb011e11c421d846d00f20b340e983f30a8a104c16040bb84121422051c12b01e605e2048c073004a071c0e581cf0b7a01de2f285df0bd60bcc042806707ea17a201bc081018a022401580270052015c02c8003000e009405185170a3e14a429a810f045a08c401b8077017e0ca4196832f0a7614dc2a281a701b214ac0f7816680ef00dc0878231045a03140138025000e000c02c8057005200ac04480810146145c28f85350a5201a429d80770a56024429b816703de02ec2a2832f0181059e18983f70a820adc1c683ed0756128205dc05301220094013802b0052022406280810146145c294810f046200dc03b803c812303140138025000e000c02c8057005200ac04480810146145c28f8529021e08c401b80770a5601a429d82070a6a01cc02082b30122084429c824503d6039c07b80f501e61c6c05d81d10246089c0a0834309360a9422b83bd0946059a05dc005004a14cc047821908e2151c21d846d00f20cdc05d826d85660a7c152826d0507096c1c683d4842308c41038535008e1c6c10d822301e614c42a3811d06fa0e341c785410a860efc0dc83f88123009400280590052009c0158089018a020405185170a3e00dc087822d065a0304294823100ee14ac034853b0a6a01cc02081e303de14cc04785450432085423885470e3610ec023846d0a7201e41228337012202ee19c853f061a0b7a048c2b3053e0a0c1954077818a14d4039804101b2046408f838507160084079871b008e14e4157825906a20a7c15283a306c100de087822d018a009c012802b0112020405185170a3e14bc01b85bf017d00de01280070006001402c80570052009c0158089018a020405185170a6a01cc087852f0bba1c6c0238539055e08c4116851f0a5200dc29581e700ee1504108851b01820ca4196853b07ee14da03bc38d023e0c641f64037821e08b40628027004a00ac04480810146145c28f84230a7600dc060832f0ac100de06280270a2e0094003800500b2015c01580890102028c211853b0a6a01cc08785dd0e36011c29c82af0a3e02ec01b85370626138c22981d10972151c11381a900ee11b421d847101220cd416f853d05ca135e19f835885bf0b7c1a682c509ca145426b44b9840e087c2754453840e14cc0478213043211c42988547087606dc236822b00f212e416f833708a613a41a645dd842a177429944e38626043c1038517004a0164013802b0112031404080a303c214cc047821908e2151c21d846d00f20b7c19b834d09c6115c28c84288847043c0628027004a001c0028057005200ac04480810146145c28f85350a5201cc020832905d6108c0e885dd0e36011c29c82af03d60d6407a8343044d1776103821b09d714242984423804a009c0158089018a020405185170a6a0bac08780730a66085438d80470a72077e1578422821f03140138025005200ac04480810146145c28f81df03fa14d42948073008208e40c4871b008e043c29c43f786260eb4250410f855e09140f5810f04b50c5e1a8829e83d7091401141df804a001c001805900ae00a4013802b0112031404080a30a2e14d4294851f0a5e13ac0f581df040208142958545062e135429b832d05960fdc29d41eb817e08e4196832f031e14dc2a2852b03d60c5a275c0c5004e)) (q (ReplayFast.packedGroup 6 0x20401b802b004e00a402b8005000602240da808f013a154c2f285c9038e031c05585fe813b06d40e281cb0b0614d40748524811f022411b822f036a020401b8073004e00a402b8041000a000c0038025013a03dc29485210086031c022854b0aaa023c0f281e903da15442a68549037a0724095817d07a208a207bc1b505e6071c07b80c7008a077c087414186ca038a090c233045e0772087c6010156172a07bc5bd02ce177a04ec089036a020401b802700ae00140018007038a06fc0e5809d01ee19dc0298041021e0b4c34f410f846e08bc0bc810b0d3d03de04a80f70086083428f80ab0a5d03de29685230ad603a606380ab83d2023a023c047008a14b204ec08903960714035409785d60acc35a811704c10226040803700e600ac013802900b2001400180250112025c2a985e50b92021c06482dd05de188418a810e812f0224040803700e6009c014805700a6001400180250a1614a402180450a96155404b8677000a0094039850b0a52155434d82af007602ac2a680e9042a086c04e854f06720c7c03a835905ca1562074c03901b307ec0c382388157148400280070156085410d8551028e153a055c039030e066c04c40a3830e056204bc0730a1601b4045c2eb03bd0226040803700e600ac013805700a601040028003000e022404585350a4a010c06380c9008a15c42d080e901b219c404b81890156028c11c8567029207d40bc80f103dd03660028007007203dc06c80ca81ef149400280070696068c10485830b32051c2c540e98a4a01ac04b80a381560d2c2b3408b80a6001400180a301ee022c33b80d9845a00e406c81a0811703dc0458089010201cc0158027004a03a208fc33906b103a603680410132026c10a80e9015103de05180f700060014029834b023d02a605480b4823f00e433a40f78146022c04480810056009c01280f70132046e0c481f3047104661e7836081ef01cc05480b500da010404d80e986720abc1758245053e097c1378385019b0e2c1b040a9808e011438d40a38112022c0408037004e015c0028003004a0334051806b00a6010404d80a9055e091419c8211053d0336044808b010200140018053034e0262065c215043607ba05ac539008615ca04bc21505bd022e04b80370006001c33c805301161ad204bc089006e001404b40ad87ba0f0a054c231040e02b407481e9015211dc22684b3045606dc0dd827704da0e3c0d8811c815706240f680a908ea11ec22b84510a32127c0a0812102fa0ef41e8842d0b59025e035869a812b14c4021856c8113020401b80730056014c0208003000e0094041808706a20d5c17782f3012e08c404a80710112026c342803900760364135811900420a7a044c0890147085404c40958d6a01cc0298094812f0094039808705de020c0298071069600e426640958e32022c33d40898112011c02285ee811317cc0218638810300dc039802b004e00a402b8041000a000c00380250102025c0da822f0196033c1988341068a0d1c04480950146158c2a8820b015606f42a680b383c210a42d9822a8157153c05d854d03921002051c353046e08bc02081c5037e07bc05180f3004605fc0bc8249074a04cc1e9838d07da053408d40a381d209dc05d8266811301cc020822f019e0cf419880ab00e6010411780cf068e0d1419e80cb036a014c0e281bf0166071411b822f013e028c04440b38a0a02b4074827703d2083c2524097810201cc01580270052010401280b5043a088404b85530a96011c2aa8345055e091415286870045025e11380b5044a088410e82170462081c04080730056009c02b8059008200140018007004a0bf41a280cd012e03dc2d685990ae2162c0f785a7066a02cc08f835904fa16ac0dc84290a32115c258822b03c610dc2b3427d85da0b9c2d180910b49047e19a82b1055a16a42cf83c1061e10ac28c845709a6140c13e83df075a0df42b380d9023d03de1578245053e0a941d181eb01ee0a0a17ec027010202d4110821d044a00ac293802500e60bf417282f108010bf602082c589ee08a625b83fe816702dc0598676844f02d410b8207010200dc0138029000a000c113852104521542113c0b5044a088410b8207010200dc039802b004e015c020800500060b7c1628345044e0332162c221043a085c10382c485bf14942cc822983ca02a423a845709520752113c22705d6014c0028003004a01b412282290ced089e157835900a600140018227013e0c7403642c584ee149c13380ad03ca02a423b844d096608ac0dc826d05e213da136c5b5008e15f2114c2af007609b41c2825a842309ac1084227813e0c7c108c03b0ced051e0db8146816b0204039802b004e00a402b8059008200140018007004a032c067835106a60cf41a08345068e084404a80b503fa08e411385530ac6156c2ac85550122011c2ab854b00d206342ae83bf0d5609641ba8408844f07f411c80730082062429384f7096e0ff205ac0b50a9a15542a880470176152c2a780f9036502d605a8527041207ba05ac227016a0624074826701760b1205ac239016a02c433b4227871e097c1bc8407004206ca108c0730082033c19e8331010200dc0138029000a000c10880ab8a42156c1888227015508460038003000a015c013802b00e600dc040821105be01040658229019d) (q (ReplayFast.packedGroup 6 0x92600386f681630ea405841ab8356131a0ccc00d0331091e054804c848b04a40f1804c808f0a4c02342438296038211fc10301d506660cc80d68457123c27a41e183c20992114c0c50099089e0b280ea82a30e7c0a88130844b1c0c24b40bd817a03040fe806e843b0bac171824c84270c2c15f4083810608f2108c29104c9048e09184d0841f1c5c093411f823e10f2106c36b06c1082618582c0837304dc0dc4207883e106419081ee840309ec34241ff83260fa20f0c1e109a107e6225850083ef107c20b81f9084907be0ff842483db023402641e985920afa0f3c2f7059a0b020f2c301060e0d62059c0050165078e054849683c3112c09241a78202069a0efc1630249074e003871481df057c07741cf82be04920ddc253047d06e607f80e0836f0a4c37e8264836b0ad40314055833e0392019c0550065069e00380d48343080c212419b82b604920cac15b07b60f5a0c7c13d04f60eca0c0c0c90dea08fa0bdc0af013d059e13d8264828f0f6417b808082870a4c12040cb895e032a091c4af08bd048628a84aa823f143422e41198a2613c2066c511019903e628884ee81db13b41a640e989ce0d32066c4df0635000621a80008197112400040c988720002063c2a706a60a8205dc17b0462060205ac39f02a204ca059c441000102c60ed813481531384232409d80f6028204bc10501d9025637a84928123023c25f4089811212fa047c50d09f5022e00084450919022628684fb078902161208083800212f4289843881030a3c1344077801200ca03ac0c500e70134000870708c501a61e182650e0213fa033c25b06ae0972032c1990d4501661b2805786da0d82029c45108d1011e37d8264808b1154235404388a2141a020c39906b60e5a01bc18505560f82015c37307a500a62888458804f00ac013802900ae01640208005000e009401b80810112019403380470a52154c02180450a961554029855701220b9417885590abe01d42a781bd07ea1532029c2af00e60ca41758359067e02a2023c06700e601040df804700a60114034858b01961682034c1cd037e0714034807701060214063858707ea16ea042c2e50231020e0e681c50b0a16d41fa85ae80ef0b3403a80c70b020fd42c94069839a06fc039832905d6020c03482af023201da034c0690b61020e1758329039a06fc16680750b1a0abc03bc35906861002029c1cd037e071429a852f0a62150c05d81d300a60eba034c2470191014e0208237045e014c03480f303b605e2034c329046603040908097025600f2023c1bf00ce011c04a80b500d2010c03a85710aee0b9404e406980ce07340e285350a5e150c1d78047011602d2033c073038e072c0e081cf00d2011403b85ff0c1a189403a862305d2021403383f50c4101de0e781c10396071c03982f3010a019c03b8083013a181431783f50c59020e03a85fd0c1e0fd430a40778c5618041fa862880d3073c0e581c700e601da032c089010200dc01580270052016402080050006001c012808f00ca14a42a98043008a152c2aa808300e601a404882e50153156403a854f01f207aa034c1fd055e0ca4175806906b20cfc2ac80750a9e086c11c818704c21a7c1b280e0810715342a980830aae024417883f50abd02462ab82af023e02742ad80910ab1020e2a982eb0aa60abc1948359067e156403a854f0436020c11c818701be0ca435a82cb015e19fa041c3290402037c16580b10d6901960398083010e142c032806705ea17fc31083f50c49023e044808100e600ac0138057008200140038025011e02a429a8043008a15c42d08189016607f411c821b0b16032e03a85a504960326079802281670624065823903ee03a40f740a9804a001c0028057004e00ac0408089011e01cc05480b2818f163c03a85b8815307f402080a90312033406382e505e208e41118400818f03340c481fd0472088c16240a98152077c17282eb057902ce01280070006001402c8057004e00ac0408089011e01cc0208147018e0324022814301660b9417882eb031e03a409185bb07ea16e2091c0750b260fd42c740b3831206540b384f70232033405985910176048c2ce40b380ea164c0cd8239044608542cb80b30b11047e191811e833708141f9859482cf0624066858d033602ec0b3859a83370854284859a832b161408c818f8b0e01d42c080cd8436033208cc2af067e090c12f82a506da0e2c08c4143808601cc054856b02860bc4175857d07ea15d20a1c2af0086032406384f70afa02742bb8075012a063c0a18358831f0c8c1948579012215d20a1c2e103760d0c2bf80b30ade03dc0c781950aca15ec0f3822b096212cc25a8457089a113c28c849d0a1e10b40a183dd081502ce0dd80b2828f0094003800500ae009c01580810112023c020852f028e06242ee80cd0a620224040802700ae0014003819a819b0624078817902fe04741b583a50199066e05d853302cf07dc11c41478a5e01cc05484d503bd03de0fb80ab842608e204ec2af04860962047c0730106021c285806500ce0bd4174808f0086031c04e8189024602ac074c21b041102ae05580f701d1048e0fb810f842a08e207bc50902460fd432940e98c9601d432b40ab8c8601d4323409d8c7618dc1fa863c811f01cc04382f50106019c032850b0bea17c41fa85f68113) (ReplayFast.packedGroup 6 0x10bc16e428385060d62032c0650d790a9e10a822d03b90a0e20e833b0831036610a80d884430de416c824c83f707ec15e41ed852a07b4157411b85b20b4a05ac367016a046c0a8413f83b208e2050c6f10e1901460ed80b1014201441104033827e09ec019422184420a0a14ec26f066e110c1b183fb05de0a9a067c341019d01e627e8078830b0a740c24315886606c416e42a18e3a0c540cfc19f04710a661bd810b035e03f2048c29701210016002865f000619da002c009000a196a11bc357062d07ce16c8298815707cc0554219828a086411c4231831208dc11883a905410e5e1b284ce85c70bb4171433985da09ba116c22d046a05e210bc373042d0b5e15f82bd05fe0b541ac42cf858e0b5a04ac1df052e0252155c1af0362054a12cc259059e02c2151c09b019e027a05ec3bb083101b605e806c83f707ec0364217885e0e841ea40a38146061c116817c83eb0ce4151415983ea08e40ec8158819f085c067405b8556016a087c1f3021d0e5636b829b84a61b4a0c2c29b06b1016e0c2805a86ab0e841aa4393892a049a1c7c233038a01aa075c71301d507360e682ed08210c461ce8310871b0de41fe438b85b20822178c71702510ade0b882f0829b053415b42a58e2a0a921b5c36b087d0e1e00381010df10d26086837101f9073e0e786f101dd08961128124865f0a5c120432982be03aa0d1c3650282068c07242ef85da0af2174c2e905de0af209ac0fd06be04d215bc36701c106b607183bb084905ce19784248227051408980e0815706f4055406f835a0492035c06b00de0ca4060416b82e605aa021c043095905a6084814502d20d740704169828a05a4098427587420d22041c253010509c60af81650da1069e08081a704ea03aa017c005005d063615b818c84cf0e9c13341bf874609c204cc0af013105ae0b58238836707d40ee4041836606fc0204091815a024411e42f587520bd2171c2e308050c5607180e50216054a152c483091a0a9217dc70501910be6045870a85a3015438e8238859f04dc0ad8314854b040c152405582920152161c161024a06e4075428582960392132c0e305be06920fcc1610dda07e41e1425182060332026c1650099091e0f981a480a7031414a805280eb057c03a4203834a037a0d6c1ad076106d614281b4833704ec092418385b2110a074c163025103360458226814f057c11f407f826e066a034c2030831014e0b2805280bb0a540344053848e02b2017c25300fa04140174049820a03aa022c0c5052609041c384bf09820bec23784fd0092013403c818300ba01fc0224047818a0a4c0db804704ca0b4416782510992131c3888049009a060c02e805301d20be416180a7084203321c4c2930e1103b620382a707f9011602280ec82eb05d436d438785261bfa1c2c3db00550e0e09e803486ab10bc20f431582060c5411f4287850e101a1a9c4db04790d4600686a0869b0a5c0b2807484570f74082837f045603aa1a5c715092e073a196c29701090ad609d81ce854b035413a823e850f109c1e24115822a067406f41fd885e0a9201cc039007a0cb405f41b5850e0d6201fc039036a00fa0fdc1c705d2021a031c1fd03f60ad411a81fd03f6018c01c42cb85c60b2a15ac03f056a00e21a4c42f082d0bce1ae835b07a60edc20b4299857a0a64160403b802600ea14cc31d059509fe0b0823e84af0d741ad825707120d6419d83d284e30a6413f827085af0b5c15e4275826e0bca133c3090323099c0c88274854b0d741ad83d3070e0ffa0a7c14f054909b60c58038831b0634136411b842a046a0aac1bf02a900ce001803280570e840154273829a09ca1a3c13d024909de1b2827684cf0e9c13342c582e20b12152c3a905490d1611882370365086e0c3817881e3062410d80f102f10d0e12f8424867b0db412f4337873611ca19ac2d9058108361cd820c86670ea420e4331874e0d8218dc1630785009e14a826906361324013871100950cae14a816504f90c6e14a870884e70e7c1b382ea83230ab40c882c104e60afa18cc10d072500ae217802a862b126406a420d86c60832189c2930109055611b8233037a038c06f836702b1054e0a9815504710c461bd8360848f091c27f430f829604ca17ec2fd061b0c3414a82970db90c3637482930dc505be0998135029205140b7823885fb1a6434882910d250a361b2828c85eb052c17a428186ca0db414042f5826204cc130811a8433088c10c813485c30f4c1ec818d07d9090e1ee83b08237052c12182e102360392179c15b02610bae099813101c2039417381f305d50bc61d2813085d708540c4823885cf03940e280e085cb045407142e18296090c0e280e484d7067c13542df81c207ec071428d821a0382145c28d06aa0a2a16ec3ff080e0b9c20842d386120b020c9c169032604c2162c3a506ee0f62157c29504d10a9e0e18410854b075c09942a1826a068c09842838682033a13ec26908c2013213bc10d06e20e52139c2e309ad09be1b9842f07f909b6136826f06c20e0c1e483ea84df0ed41e383e884db0ee41c483ec84d702e40354267861209ca130c131042a04ca01dc3550032064401d832306520afa0c8c31f064a0afa01dc03f00760644031425f873a11f204ac0950479097623f80d484b70c2c04d42598752076c099424b834e)))) (q (q (ReplayFast.packedGroup 6 0xe2c0268021066a0104360868f012e0bdc1838099007a09c4357809d004e1b6a04ec66d0cc20314195403d8752052c01e409b82ae199a03ac0750099026616c82bd058e0de40da809a812f025c35d4075899a199a02cc48d092e0b0a026c68f05b20de404c809d009a1b6c1d0805900e902861a581b90325027e0ce8140809b0264005868901320104005837905b2007c02686ad013b032c14a816505f21404143404d87161adc00580c5087a11bc35f829500990106020807585b2023a020c375087e007c04c80e705b2005419a82bd063a01d40f58185081a0b8c1c6821f0796010203ac33505b20af418e8074813709dc14482b3055a093204cc0210d8100de01b82ca811f0b9c15e408b846a062a021c37b008501ee0e5838e80cb0d9412b404b8312043a005c0d10015010e1178314806f0d3c05b83030545002e021800b006e094c0e9810680171b5c0058007006f00dc333400b8016012c1d48715001e0632025c037067a1b64364813b0589010e369801b001500de007800a805702bc185820904b605ec03d80ce801b076c18580430411002e13380650d6e00ac003800d0016039c34786d50cce1a1435080af002a1b4c14980370d920bcc06982f7013e026c0e88244806f076c058817b0132056c17b80c304f900ae03286b7006e012c34a802b04b21a32015c267006e00ac02586930d2e1a5408180a102761a6406a8393090612040e887010de604940ad806987420dcc217814706a9012e03286b70096040c0c982590d91012e01b86d6805700dc13380650d6e01a434a830b0412012c10481030d1a022c16c833700561a42045c2cd02061a640b082d90d220bf4075406980d20e7401b826700ca1adc04582a50116023c364815f047e1224379812903a20c2c1aa408f8116040c07380bb04e208fc242847f01ae0fc41f7838b05fa031c2fd863f039a1902045c209059a0e2c18986de80d300dc13386930dca022c1ce82a4806f019435b833d006e076c185833302e6027a028c3a1085e01a41584037806e0144178868e80a30cf403286b707160a7201bc26700ca1adc1858209059a00dc366804b83b6010e04e8050806f1a4c0af83350dba00dc37382b50276124c0e786f503520904147830d03fa0daa01bc6dd0d260df41d5820d0dd20bf412084bf08de1bcc047829701d2077c18d804b078a082c09c803700860752039c48b0db50196347806500e6025e003866680eb0954110406584ce01d4032409385e219a2032c07300ca039c3338101019a1b4c00f81930d920e1c1258197026e1b6c1d482d904de110c0e1834501ee04ca032c09305e2032424380a703e604040fa8199012e06a40c180650491066638a848303321a920fac0cd02021c5424181990d4d07ce0648487014e01cc07381f30cda0e84335823f054a07da0f9c2510cd5029e05382f10125054611382ff091a0b3438080ef85820bdc157409380e6099c38a84830cde024c35440a78da6099c05382d903e60ce415e40a786de0b6419a81f3057a0d5c0fa821c812704040cc4089874210bc1b982dd042d01ce133822500e6029c0778293040a002c04480110d0a024c1668143097e11bc1d486af0452056c0b281510db60da42394093857a0b0417b86af018a0cac17386da81130a4c13f83a900221abc34280c5029e0db402b825f0686024c17b82c1014a09d416684270db6059404440938656024c36d81d10561081607782f1044903be13386d4814f0d4403ac2f10da901ce112826700e61b5414980750d92057c06982f705820b3436b810301d501d607380110d920bcc3578205067a1b62039c22500ea0a4c03986c880eb099c11280750117022c05340758d9a0044358834d0dd20dac10680c9087a121c37980ef056a06a435982ef00e90bc61498084844b005436940d38526057c112826901a613242438328856310bc1d08355011b10641908424807b0ac401e407382be1c24039808d05e1029e37280a70d9901ce0af8072831b06343334301801e199a177c28f03f90b16125866685630bbc098429d8dc21b2c09d86cb06961a42066c00702020332059c3a9085e05c41628217056202ca10cc2910109079e14886ef034f079c1344107820e120c27981a7043109fe18081e881ef03dc38c402b885e0a7401582cd05aa0a3c075827f02b6085a13fc35d076e0ac40f28416814304ec050827e85ff0a5c0b280ea85cb067417240898dde0a4404442ed851e0652173c373085e09bc17680ec85af0a440b0804984a61c3c02442bb85ae0c1415f4277863e0c9415d424785ce091a122c0c304890656024819504ed0bee18282fe85e71b24347815f0d8109de082837e83ef199432e815f0cc50716084810b0471069e1f7838080570a74217802b05aa0bcc1f181e4810b032c268826903ce02120c6c483091a069a087c1c5021d04461af811106ba103c1c8828d0532063413b419382be0bea059c19307d902961ae81f680fb09ec0528009070501e6062807d00f202ca0f1c1e3009508160cd81e3045105ce10281728493092410c428783520a1a0fdc1fb00e10bfe17f835880bb059402e418b830e062c01c4219820e001c06b4051861601420a4c14904310a6e14d8666835b06b406f425786e20c6212ac25504ad0b460b482d085df02ec0c5826102fd0b7615883d885a7) (ReplayFast.packedGroup 6 0x12c37a8701044607bc203841b059a0bdc19782690dd1000600086bb00160094360400180020096018802300f200d401581af021a0d940d880af0db600cc006828d026e02541278065004a0f940ff403580461b6c01b868f006600a401580150db21b5c01a8013053500de00c8028806b058c0484033801a1b22000c0010d8100c600c868e80430d2403f828c801b0034005800d00021aea006c6c1006200340198021006a042c07181bd026a03ec0968360806700c43608033025600da019c00d006600c412380e48043003401886c101c203cc097401b80321b02006c2670daa1b04019803100320d9c010801d00260034347801b0532056c1b280b30092026c21e808508de1ae411486ae806f0a6401ac6c1003600c2019c0310d8205a401980130296006401f80b9006a067400d40358062052c360828501be0d7413081c480671b040188169006a025c01886c1003a004c01a82d1006e0d941ae835b04e6006400a816904ce003400d8233021601b40d6806b01be0b1c0e080fd02e204ac0198282806f0b240f4832303f500d63608031045e006a019c28b00c2019c029403180f21b0200dc1690752006a017c2df005d00ae014802b062100be00c80e302fa08bc0d2402b86ce01e2014c0090d81005e1858016804f099c361402585be055411c401f86ee00b41cb808d02da007c016810b0149007e1cb8043003e08cc15881dd007610941858274803f10bc04f815301be02ac103401b82de075c09f40178082122a008c3a300650026000800b0d75001614984c509a2069c0a140018002006c350400184ce1b5400a86d300120014000814b016a006c07383a9029e0bd4130813100720d94045804f02fe1a3c14980850136023c020805f0055002600680048003005436986d50002006c013809c80030054369801b004e0ef4178868f001e005c00080290cce1abc01780b0800b099c36486d5000a002400f800f002a00c400d80350da60094008868f0526057c1b2836700361a8436c86d70d6e1abc01e80c5008e1b6c1a982a904f2023c1668044806b004401b401f802a1b4c05b80728013002400d809b0cce0054369836506ba0d6c06482190dea121c08c804d0dad002600d809b00a90016364801f000a0d9c00d8059004e1c52002c01f06ce006c00283370d4d001600f8685000a00241b3848b0142003c34c401f8d921b5400d86a1000a1a1436c801b004e0804012813d0696032c00f800100ea083c27c845b02ba063c1d8803500ee07c402d81d50242119a013c0270d090016333800506ce0d9400a826700ce0a2c36c86850d921b5c1ca86d5027a09ec082863301b6187a002c01b000a1b2402ac71500b201ca019c1bf0065013602686da80a70f9c06382b880930a4c14a86ea8037099c00d402b85aa079200dc01b00470054369401b805601241b2836706ba0d6c36c86d70daa003435b801b029e052c187813100fa1abc011866706020454347816b00a61b6a011c15b0476039c0128253045605d4011401b8056012400686d506ca1b5c1b386d90516080402a8667001e1a3c0db801b059a023c36d40558476039c0128253020a019c30f823100f500ae03780550daa01241b283670db21b2403886db05ae00f4180802b0d6d01c611d835d06b6039c0208093011e0bdc18082cd010100f6148816105ae0f74056830103f213fc34780a90079015636a827f00920d941b3806f0db21a1410086c9027a026402a86da80df01241b286d680ab0104047806f060e0b540ad808906b1012613380150da6039c05d828100e2122c02a86d50db61b5c3478151009203fc333814d010502ee03980150da61b5405b86c880fb0b3c16d807d082a03b2049c093011901c600682f50752003c13982eb00e2051403d80e2816f0164261870103cd02c636b836500e502be0a980e080f701ec08e40838106015408982e50471020e1d481d90862020a052c0f1013f0dcc169406f80de0782049c22d05620a9c10a80af043609b40bc408d885e02241ec8237053e0cfc0764083811a107a025c08306ca0854049804b01b20382040c1bb04a612ec25f84c501f2132c24780810329025e0ce819e80e3067403880e104620472038c3a9028a05240ac820680db08cc03680c1038e01c2043c2e9010d01461d080508127068c041c117013d01e600c802c808b01e40224051885e122c05e805080d3122c184804080bb0d5c11b82e0805b00b435d4041885e010415f402d802600b2020c275064e0292016c097005900ce02e8190805b1a3c13380330162032c38a80930daa0a4c0418041092e134409d802d0336049c36d815b03a201a2020c6d700821b62016c13b03be025405b8491005a097205bc29702c6078c0ef40338d1e099c36480b1016e1b54333829301061b6c36b80410db200cc342838905ee0adc13a803b034102de06584d1065a0b3407786d48067059c091803281630084369406f851e0e1403740a78896077a01bc209006e084a04ec2190db5001e14880070109026612181ab042101f616d82c080830dc412f40038006010203ac0090e2e0d1a026c2530099017617d82c705750136176823c80930a5c0b280488083094c0c0403d8e0207b200dc3dd00b9005600d8014804f0024350401f823e01f200ac11b0daa005403a804d002a026c1318015003e)) (q (ReplayFast.packedGroup 3 0xb4003800106ee03f40b6800b00c606940e483ff00760f3405f847301ba00fa005c001005a00140218007001a037c0d98050801306bc1558202800f00040158016800b0d94086839702220992001c019002a1b4c0008377005a0e841cb842f005601a400280ed059a004c1de80b10d0a000c3334005800200ac00a805c8003002400080d100f2009c00080330012008c01580d100f21b1409d86c7000a1a2c00780230012000406880790d8e001c3314005814e0012000c009003600d4011800d0d760d9402b836d066200cc000802b002a1a3c17e8029021a0d2414680210222061c051802f0926125c05780e304fe) (q (ReplayFast.packedGroup 2 0x4001802d000a0aac004806301bd00060098003000200740168005035e001c015800d010e09ac39082b0800b00b4000801d0006004c002800b021a042c08480430472021c135400b8002000c015802d06ee004c0028011002a003407e817702da0a841ae801e800b000401680050016042c04f400b8006) (ReplayFast.packedGroup 0 0x52006400280f50026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13062 : (runProg 5 (evenMask 217) (s13062,get4 s13062 0) p13062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h5 h9 h25 h34 h50 h57 h67 h89 h98 h122
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u16 := (R (R (R (R Z6493 u25 25) u34 34) u89 89) u98 98)
  have u80 := (R (R (R (R Z6494 u25 25) u34 34) u89 89) u98 98)
  have u64 := (R (R (R (R Z6495 u25 25) u34 34) u89 89) u98 98)
  have u128 := (R (R (R (R Z6496 u25 25) u34 34) u89 89) u98 98)
  have u58 := (R (R (R (R (R Z7694 u25 25) u34 34) u89 89) u98 98) u122 122)
  have u59 := (R u58 (R u57 (R u49 Z2895 49) 57) 58)
  have u61 := (R u58 (R u57 (R u49 Z2898 49) 57) 58)
  have u41 := (R u58 (R u57 (R u49 Z2901 49) 57) 58)
  have u105 := (R (R (R (R (R Z7690 u25 25) u34 34) u41 41) u89 89) u98 98)
  have u123 := (R (R (R (R (R Z7695 u25 25) u34 34) u59 59) u89 89) u98 98)
  have u125 := (R (R (R (R (R Z7696 u25 25) u34 34) u61 61) u89 89) u98 98)
  have good : Claims4 f s13062 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u96 Z1559 96),(R u123 (R Z3048 u121 121) 123),Z5344⟩,⟨Z607,Z1959,Z3491,(R (R Z6960 u25 25) u89 89)⟩,⟨Z992,(R u125 (R u105 Z2327 105) 125),Z3825,Z992⟩,⟨Z1200,(R (R Z2652 u50 50) u51 51),Z4979,Z1200⟩⟩,⟨⟨(R u67 (R u65 Z130 65) 67),(R u96 Z1606 96),(R u58 Z3175 58),Z5375⟩,⟨(R (R Z670 u69 69) u73 73),Z2026,Z3533,(R (R (R (R Z7238 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z1042,(R u112 Z2377 112),Z4905,Z1042⟩,⟨(R Z1354 u89 89),(R u125 (R u113 Z2718 113) 125),Z5013,(R Z1354 u89 89)⟩⟩,⟨⟨Z300,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3323,Z5563⟩,⟨(R Z721 u80 80),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z3647,(R (R (R (R Z7578 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z1116,(R u112 Z2434 112),Z4933,Z1116⟩,⟨(R u96 Z1445 96),Z2796,Z5073,(R u96 Z1445 96)⟩⟩,⟨⟨(R Z400 u80 80),(R Z1870 u98 98),Z3384,(R (R Z6782 u25 25) u89 89)⟩,⟨(R (R Z932 u66 66) u81 81),(R u48 Z2248 48),Z3756,(R (R Z7700 u25 25) u89 89)⟩,⟨Z1161,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z4950,Z1161⟩,⟨(R u32 Z1520 32),(R Z2866 u64 64),Z5196,(R u32 Z1520 32)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u32 Z1573 32),Z3052,Z5349⟩,⟨Z618,(R Z1971 u98 98),Z3501,(R (R Z7084 u25 25) u89 89)⟩,⟨Z1016,(R u125 (R u105 Z2338 105) 125),Z3830,Z1016⟩,⟨(R u96 Z1232 96),Z2666,Z4991,(R u96 Z1232 96)⟩⟩,⟨⟨Z153,(R u32 Z1627 32),(R (R (R Z3234 u59 59) u61 61) u64 64),Z5390⟩,⟨(R Z692 u16 16),(R u48 Z2041 48),Z3589,(R (R Z7249 u34 34) u98 98)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u112 Z2387 112),Z4921,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1360,(R u125 (R u113 Z2725 113) 125),Z5017,Z1360⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R u67 Z1801 67),Z3327,Z5612⟩,⟨Z742,(R u105 Z2169 105),Z3663,(R (R (R (R Z7633 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z1126,(R u48 Z2456 48),Z4937,Z1126⟩,⟨(R u96 Z1452 96),Z2820,Z5078,(R u96 Z1452 96)⟩⟩,⟨⟨Z504,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3395,(R (R Z6831 u25 25) u89 89)⟩,⟨(R (R Z957 u3 3) u17 17),(R u112 Z2275 112),Z3762,(R (R Z7708 u25 25) u89 89)⟩,⟨Z1175,(R (R Z2574 u98 98) u122 122),Z4958,Z1175⟩,⟨(R u32 Z1531 32),(R Z2890 u128 128),Z5201,(R u32 Z1531 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u32 Z1581 32),(R (R Z3104 u122 122) u128 128),Z5357⟩,⟨(R (R Z640 u5 5) u9 9),Z1989,Z3517,(R (R Z7119 u25 25) u89 89)⟩,⟨Z1024,(R u48 Z2352 48),Z3866,Z1024⟩,⟨(R u96 Z1241 96),Z2676,Z4996,(R u96 Z1241 96)⟩⟩,⟨⟨Z247,(R u96 Z1645 96),(R u125 (R u123 Z3250 123) 125),Z5454⟩,⟨Z703,(R u112 Z2064 112),Z3614,(R (R Z7345 u25 25) u89 89)⟩,⟨(R (R Z1091 u69 69) u81 81),Z2401,Z4925,(R (R Z1091 u69 69) u81 81)⟩,⟨(R u123 Z1404 123),(R (R Z2757 u50 50) u53 53),Z5030,(R u123 Z1404 123)⟩⟩,⟨⟨(R u67 Z343 67),Z1824,Z3335,Z5667⟩,⟨Z883,Z2207,Z3670,(R (R Z7639 u25 25) u89 89)⟩,⟨Z1131,(R u112 Z2473 112),Z4941,Z1131⟩,⟨Z1466,Z2833,Z5087,Z1466⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1920 u69 69) u97 97),Z3443,Z6903⟩,⟨Z967,(R u112 Z2285 112),Z3794,Z967⟩,⟨Z1187,(R u113 Z2605 113),Z4969,Z1187⟩,⟨(R u32 Z1535 32),(R u58 (R u57 Z2956 57) 58),Z5237,(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u96 Z1602 96),(R u125 (R Z3153 u121 121) 125),Z5366⟩,⟨(R (R Z665 u69 69) u73 73),Z2006,Z3525,(R (R Z7124 u25 25) u89 89)⟩,⟨Z1036,(R u48 Z2364 48),Z3880,Z1036⟩,⟨(R u58 Z1327 58),Z2680,Z5002,(R u58 Z1327 58)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3319,Z5543⟩,⟨Z714,Z2079,Z3618,(R (R Z7435 u25 25) u89 89)⟩,⟨Z1100,(R u112 Z2429 112),Z4929,Z1100⟩,⟨(R u32 Z1420 32),Z2773,Z5036,(R u32 Z1420 32)⟩⟩,⟨⟨Z360,(R Z1866 u98 98),Z3351,Z5712⟩,⟨Z920,(R u123 (R u105 Z2229 105) 123),Z3710,(R (R (R (R Z7692 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z1145,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4946,Z1145⟩,⟨(R u125 Z1507 125),Z2839,Z5138,(R u125 Z1507 125)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z1932,Z3454,(R (R Z6935 u25 25) u89 89)⟩,⟨(R u67 Z979 67),Z2304,Z3817,(R u67 Z979 67)⟩,⟨Z1195,(R u123 (R u113 Z2615 113) 123),Z4974,Z1195⟩,⟨(R u96 Z1549 96),(R u58 (R Z2972 u50 50) 58),Z5327,(R u96 Z1549 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u96 Z1560 96),(R u123 (R Z3049 u121 121) 123),Z5345⟩,⟨(R Z612 u80 80),Z1960,Z3495,(R (R Z6961 u34 34) u98 98)⟩,⟨Z993,(R u105 Z2328 105),Z3826,Z993⟩,⟨(R u32 Z1209 32),Z2660,Z4981,(R u32 Z1209 32)⟩⟩,⟨⟨(R u67 Z139 67),(R u96 Z1607 96),(R (R Z3182 u61 61) u64 64),Z5376⟩,⟨Z671,Z2027,Z3536,(R (R Z7239 u25 25) u89 89)⟩,⟨Z1044,(R u112 Z2378 112),Z4907,Z1044⟩,⟨(R (R Z1355 u89 89) u122 122),(R u113 Z2719 113),Z5014,(R (R Z1355 u89 89) u122 122)⟩⟩,⟨⟨Z308,Z1796,Z3324,Z5588⟩,⟨Z724,(R u58 Z2155 58),Z3649,(R (R Z7580 u25 25) u89 89)⟩,⟨Z1121,(R u112 Z2435 112),Z4934,Z1121⟩,⟨(R u96 Z1446 96),(R (R Z2810 u51 51) u53 53),Z5074,(R u96 Z1446 96)⟩⟩,⟨⟨(R Z404 u80 80),Z1871,Z3385,(R (R Z6807 u25 25) u89 89)⟩,⟨(R (R Z933 u66 66) u81 81),(R u112 Z2269 112),Z3758,(R (R Z7701 u25 25) u89 89)⟩,⟨Z1164,(R u113 Z2549 113),Z4951,Z1164⟩,⟨(R u32 Z1521 32),Z2869,Z5197,(R u32 Z1521 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u32 Z1576 32),(R (R Z3077 u59 59) u64 64),Z5351⟩,⟨Z628,(R Z1973 u98 98),Z3503,(R (R Z7096 u25 25) u89 89)⟩,⟨Z1017,(R u125 (R u105 Z2340 105) 125),Z3842,Z1017⟩,⟨(R u96 Z1235 96),Z2670,Z4992,(R u96 Z1235 96)⟩⟩,⟨⟨Z154,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z3235 u61 61) u64 64),Z5394⟩,⟨(R Z693 u16 16),(R u48 Z2050 48),Z3591,(R (R Z7253 u34 34) u98 98)⟩,⟨Z1070,(R u112 Z2388 112),Z4922,Z1070⟩,⟨Z1368,Z2734,Z5018,Z1368⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R u67 Z1809 67),Z3328,Z5653⟩,⟨(R Z771 u80 80),(R (R Z2188 u98 98) u122 122),Z3665,(R (R Z7634 u25 25) u89 89)⟩,⟨Z1127,(R u48 Z2461 48),Z4938,Z1127⟩,⟨(R u96 Z1456 96),Z2821,Z5080,(R u96 Z1456 96)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z1899,Z3399,(R (R Z6833 u25 25) u89 89)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2279 112),Z3763,(R (R Z7737 u34 34) u98 98)⟩,⟨Z1178,(R u113 Z2602 113),Z4966,Z1178⟩,⟨(R u32 Z1532 32),(R Z2891 u128 128),Z5205,(R u32 Z1532 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u96 Z1599 96),(R u125 Z3141 125),Z5358⟩,⟨(R (R Z644 u5 5) u9 9),Z1990,Z3519,(R (R Z7120 u25 25) u89 89)⟩,⟨Z1027,(R u48 Z2359 48),Z3868,Z1027⟩,⟨(R u96 Z1242 96),Z2677,Z4999,(R u96 Z1242 96)⟩⟩,⟨⟨(R Z270 u5 5),(R u96 Z1648 96),(R u123 Z3255 123),Z5464⟩,⟨Z704,(R u112 Z2067 112),Z3615,Z7372⟩,⟨(R (R Z1093 u69 69) u81 81),(R u48 Z2402 48),Z4926,(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z1407 u89 89),(R (R Z2759 u50 50) u53 53),Z5031,(R Z1407 u89 89)⟩⟩,⟨⟨Z353,Z1828,Z3337,Z5669⟩,⟨Z895,(R (R Z2210 u41 41) u59 59),Z3671,(R (R (R (R Z7688 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z1133,(R u112 Z2474 112),Z4942,Z1133⟩,⟨(R (R Z1488 u25 25) u61 61),Z2834,Z5092,(R (R Z1488 u25 25) u61 61)⟩⟩,⟨⟨Z512,(R (R Z1922 u69 69) u97 97),Z3446,Z6904⟩,⟨(R u67 Z968 67),(R u112 Z2286 112),Z3799,(R u67 Z968 67)⟩,⟨Z1189,(R u123 (R u113 Z2612 113) 123),Z4971,Z1189⟩,⟨(R u96 Z1546 96),(R u58 Z2959 58),Z5269,(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u96 Z1603 96),(R u125 (R Z3154 u121 121) 125),Z5367⟩,⟨(R (R Z666 u69 69) u73 73),Z2009,Z3527,(R (R Z7192 u34 34) u98 98)⟩,⟨Z1038,Z2373,Z3881,Z1038⟩,⟨(R Z1328 u25 25),(R u113 Z2708 113),Z5004,(R Z1328 u25 25)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1765,Z3320,Z5544⟩,⟨Z715,(R u105 (R (R Z2131 u73 73) u97 97) 105),Z3642,(R (R (R (R Z7512 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z1102,(R u112 Z2430 112),Z4930,Z1102⟩,⟨(R u32 Z1426 32),Z2778,Z5044,(R u32 Z1426 32)⟩⟩,⟨⟨(R Z378 u16 16),(R Z1867 u98 98),Z3372,(R (R Z6721 u34 34) u98 98)⟩,⟨Z922,(R u123 (R u105 Z2231 105) 123),Z3716,(R (R (R (R Z7693 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z1148,(R u113 Z2506 113),Z4947,Z1148⟩,⟨(R u125 Z1512 125),Z2840,Z5154,(R u125 Z1512 125)⟩⟩,⟨⟨(R u67 Z556 67),Z1934,Z3455,(R (R Z6936 u34 34) u98 98)⟩,⟨(R u67 Z981 67),Z2310,Z3821,(R u67 Z981 67)⟩,⟨Z1197,(R u123 (R u113 Z2616 113) 123),Z4975,Z1197⟩,⟨(R u96 Z1556 96),(R u123 Z3035 123),Z5332,(R u96 Z1556 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u96 Z1561 96),(R u123 Z3050 123),Z5346⟩,⟨(R Z613 u80 80),Z1966,Z3498,(R (R (R (R Z6982 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z999,(R u105 Z2332 105),Z3827,Z999⟩,⟨(R u32 Z1221 32),Z2664,Z4983,(R u32 Z1221 32)⟩⟩,⟨⟨Z141,(R u96 Z1608 96),(R (R Z3210 u122 122) u128 128),Z5379⟩,⟨Z676,Z2028,Z3564,(R (R Z7242 u25 25) u89 89)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u112 Z2385 112),Z4911,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1356 u89 89) u122 122),(R u113 Z2720 113),Z5015,(R (R Z1356 u89 89) u122 122)⟩⟩,⟨⟨Z309,(R u67 Z1798 67),Z3325,Z5610⟩,⟨Z735,(R (R Z2158 u34 34) u41 41),Z3651,(R (R Z7583 u25 25) u89 89)⟩,⟨Z1122,(R u112 Z2436 112),Z4935,Z1122⟩,⟨(R u96 Z1450 96),(R (R Z2813 u51 51) u53 53),Z5075,(R u96 Z1450 96)⟩⟩,⟨⟨Z497,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3388,(R (R Z6818 u25 25) u89 89)⟩,⟨(R (R Z934 u66 66) u81 81),(R u112 Z2273 112),Z3759,(R (R Z7706 u25 25) u89 89)⟩,⟨Z1167,(R u113 Z2552 113),Z4952,Z1167⟩,⟨(R u32 Z1522 32),Z2885,Z5198,(R u32 Z1522 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1577 32),(R u123 Z3086 123),Z5353⟩,⟨Z634,(R Z1975 u98 98),Z3505,(R (R Z7107 u25 25) u89 89)⟩,⟨Z1019,(R u48 Z2349 48),Z3854,Z1019⟩,⟨(R u96 Z1236 96),Z2673,Z4994,(R u96 Z1236 96)⟩⟩,⟨⟨Z160,(R u96 Z1643 96),(R (R Z3236 u59 59) u64 64),Z5397⟩,⟨(R Z697 u16 16),(R u112 Z2058 112),Z3594,Z7316⟩,⟨Z1072,(R u112 Z2389 112),Z4923,Z1072⟩,⟨Z1377,Z2750,Z5020,Z1377⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z1812 u97 97),Z3331,Z5665⟩,⟨(R Z772 u80 80),Z2189,Z3666,(R (R Z7635 u25 25) u89 89)⟩,⟨Z1128,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4939,Z1128⟩,⟨(R u96 Z1457 96),Z2828,Z5082,(R u96 Z1457 96)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z1900,Z3424,(R (R Z6835 u25 25) u89 89)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2280 112),Z3764,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1181,(R u123 (R u113 Z2603 113) 123),Z4967,Z1181⟩,⟨(R u32 Z1533 32),(R Z2892 u128 128),Z5212,(R u32 Z1533 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u96 Z1600 96),(R u125 Z3147 125),Z5360⟩,⟨Z647,Z1993,Z3521,(R (R Z7122 u25 25) u89 89)⟩,⟨Z1029,(R u48 Z2361 48),Z3875,Z1029⟩,⟨(R u96 Z1245 96),Z2678,Z5000,(R u96 Z1245 96)⟩⟩,⟨⟨(R Z272 u5 5),(R u96 Z1649 96),Z3317,Z5466⟩,⟨Z705,(R u112 Z2071 112),Z3616,(R (R Z7401 u34 34) u98 98)⟩,⟨(R (R Z1094 u69 69) u81 81),(R u48 Z2404 48),Z4927,(R (R Z1094 u69 69) u81 81)⟩,⟨Z1413,Z2764,Z5033,Z1413⟩⟩,⟨⟨Z354,Z1850,Z3339,Z5710⟩,⟨(R (R Z906 u17 17) u50 50),(R u123 (R u105 Z2218 105) 123),Z3677,(R (R (R (R Z7689 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z1138,(R u112 Z2478 112),Z4944,Z1138⟩,⟨(R (R Z1489 u25 25) u61 61),Z2835,Z5105,(R (R Z1489 u25 25) u61 61)⟩⟩,⟨⟨Z531,(R (R Z1923 u69 69) u97 97),Z3451,(R (R Z6906 u25 25) u89 89)⟩,⟨(R u67 Z970 67),(R u112 Z2287 112),Z3800,(R u67 Z970 67)⟩,⟨Z1190,(R u113 Z2613 113),Z4972,Z1190⟩,⟨(R u96 Z1547 96),(R u58 Z2962 58),Z5270,(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u96 Z1604 96),(R u125 (R Z3156 u121 121) 125),Z5368⟩,⟨(R Z668 u69 69),Z2020,Z3528,(R (R Z7204 u25 25) u89 89)⟩,⟨Z1040,(R u112 Z2375 112),Z3883,Z1040⟩,⟨Z1347,(R u125 (R u113 Z2712 113) 125),Z5006,Z1347⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3321,Z5548⟩,⟨(R Z719 u80 80),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z3644,(R (R Z7513 u25 25) u89 89)⟩,⟨Z1105,(R u112 Z2431 112),Z4931,Z1105⟩,⟨(R u96 Z1440 96),Z2787,Z5057,(R u96 Z1440 96)⟩⟩,⟨⟨(R Z379 u16 16),(R Z1868 u98 98),Z3375,(R (R Z6737 u25 25) u89 89)⟩,⟨Z927,Z2242,Z3733,(R (R Z7697 u25 25) u89 89)⟩,⟨Z1159,(R u113 Z2507 113),Z4948,Z1159⟩,⟨(R Z1513 u89 89),Z2841,Z5194,(R Z1513 u89 89)⟩⟩,⟨⟨Z567,(R Z1950 u34 34),Z3456,(R (R Z6948 u25 25) u89 89)⟩,⟨(R Z984 u81 81),(R (R Z2318 u41 41) u61 61),Z3823,(R Z984 u81 81)⟩,⟨Z1198,Z2628,Z4976,Z1198⟩,⟨(R u96 Z1557 96),(R u123 (R Z3046 u121 121) 123),Z5340,(R u96 Z1557 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1572,(R u123 (R Z3051 u121 121) 123),Z5347⟩,⟨(R Z616 u80 80),Z1970,Z3500,(R (R Z6988 u25 25) u89 89)⟩,⟨Z1005,(R u125 (R u105 Z2333 105) 125),Z3829,Z1005⟩,⟨(R u96 Z1229 96),Z2665,Z4985,(R u96 Z1229 96)⟩⟩,⟨⟨Z152,Z1624,Z3211,Z5380⟩,⟨Z678,Z2029,Z3566,(R (R Z7244 u25 25) u89 89)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u112 Z2386 112),Z4913,(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1359 u122 122),(R u125 (R u113 Z2724 113) 125),Z5016,(R Z1359 u122 122)⟩⟩,⟨⟨Z310,(R u67 Z1800 67),Z3326,Z5611⟩,⟨Z741,(R u105 Z2166 105),Z3661,(R (R Z7584 u25 25) u89 89)⟩,⟨Z1124,(R u112 Z2437 112),Z4936,Z1124⟩,⟨(R u96 Z1451 96),Z2817,Z5076,(R u96 Z1451 96)⟩⟩,⟨⟨Z498,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3393,(R (R (R (R Z6829 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z936,(R u112 Z2274 112),Z3761,(R (R Z7707 u25 25) u89 89)⟩,⟨Z1170,(R u113 Z2555 113),Z4956,Z1170⟩,⟨(R u32 Z1530 32),(R Z2888 u128 128),Z5200,(R u32 Z1530 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u32 Z1579 32),(R u123 Z3087 123),Z5356⟩,⟨(R (R Z639 u5 5) u9 9),Z1977,Z3506,(R (R (R (R Z7118 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z1022,(R u48 Z2350 48),Z3860,Z1022⟩,⟨(R u96 Z1238 96),Z2674,Z4995,(R u96 Z1238 96)⟩⟩,⟨⟨(R Z165 u3 3),(R u96 Z1644 96),(R u125 (R u123 Z3248 123) 125),Z5405⟩,⟨Z702,(R u112 Z2061 112),Z3613,(R (R (R (R Z7343 u25 25) u34 34) u89 89) u98 98)⟩,⟨(R (R Z1089 u69 69) u81 81),(R u112 Z2390 112),Z4924,(R (R Z1089 u69 69) u81 81)⟩,⟨(R u123 Z1395 123),Z2754,Z5029,(R u123 Z1395 123)⟩⟩,⟨⟨(R u67 Z332 67),Z1818,Z3333,Z5666⟩,⟨(R Z775 u80 80),Z2198,Z3668,(R (R Z7638 u25 25) u89 89)⟩,⟨Z1129,(R u112 Z2472 112),Z4940,Z1129⟩,⟨(R u96 Z1458 96),Z2829,Z5085,(R u96 Z1458 96)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1911,Z3427,(R (R Z6840 u34 34) u98 98)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2281 112),Z3793,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1185,(R u113 Z2604 113),Z4968,Z1185⟩,⟨(R u32 Z1534 32),(R u58 (R u57 Z2950 57) 58),Z5225,(R u32 Z1534 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u96 Z1601 96),(R u125 (R Z3152 u121 121) 125),Z5363⟩,⟨Z648,Z1996,Z3524,(R (R Z7123 u25 25) u89 89)⟩,⟨Z1030,(R u48 Z2362 48),Z3878,Z1030⟩,⟨Z1307,Z2679,Z5001,Z1307⟩⟩,⟨⟨Z293,(R u96 Z1652 96),Z3318,Z5511⟩,⟨Z706,(R u112 Z2073 112),Z3617,(R (R (R (R Z7434 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z1095,(R u48 Z2407 48),Z4928,Z1095⟩,⟨(R u32 Z1414 32),Z2771,Z5035,(R u32 Z1414 32)⟩⟩,⟨⟨Z359,Z1852,Z3341,Z5711⟩,⟨(R (R Z907 u17 17) u50 50),(R u105 Z2219 105),Z3708,(R (R (R (R Z7691 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z1140,(R u112 Z2481 112),Z4945,Z1140⟩,⟨(R u125 Z1501 125),Z2836,Z5128,(R u125 Z1501 125)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z1924,Z3452,(R (R Z6907 u34 34) u98 98)⟩,⟨(R u67 Z972 67),Z2295,Z3810,(R u67 Z972 67)⟩,⟨Z1192,(R u113 Z2614 113),Z4973,Z1192⟩,⟨(R u96 Z1548 96),(R u58 Z2965 58),Z5274,(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u96 Z1605 96),(R u125 (R Z3157 u121 121) 125),Z5373⟩,⟨(R (R Z669 u69 69) u73 73),Z2025,Z3531,(R (R Z7205 u34 34) u98 98)⟩,⟨Z1041,(R u112 Z2376 112),Z4904,Z1041⟩,⟨Z1350,(R u113 Z2714 113),Z5012,Z1350⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3322,Z5559⟩,⟨(R Z720 u80 80),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z3645,(R (R Z7518 u25 25) u89 89)⟩,⟨Z1114,(R u112 Z2432 112),Z4932,Z1114⟩,⟨(R u96 Z1444 96),Z2795,Z5063,(R u96 Z1444 96)⟩⟩,⟨⟨Z392,Z1869,Z3380,(R (R Z6754 u34 34) u98 98)⟩,⟨(R (R Z930 u66 66) u81 81),(R u48 Z2243 48),Z3742,(R (R Z7699 u25 25) u89 89)⟩,⟨Z1160,(R u113 Z2511 113),Z4949,Z1160⟩,⟨Z1519,(R Z2865 u64 64),Z5195,Z1519⟩⟩,⟨⟨Z569,Z1954,Z3488,(R (R Z6949 u34 34) u98 98)⟩,⟨Z989,(R u105 Z2326 105),Z3824,Z989⟩,⟨Z1199,(R (R Z2651 u50 50) u51 51),Z4978,Z1199⟩,⟨(R u96 Z1558 96),(R u123 (R Z3047 u121 121) 123),Z5342,(R u96 Z1558 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13062 ok13062)
