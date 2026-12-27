import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s10109 : Store4 := (node (node (node (node (node (lf 57349) (lf 64327135158293) (lf 130853293113386) (lf 57349)) (node (lf 5570224147) (lf 111225898279994892218925104) (lf 5570224147) (lf 5570224147)) (node (lf 1342097980676988938) (lf 3244399) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 12685058221) (lf 111060070252556) (lf 12685058221) (lf 12685058221))) (node (node (lf 2617434119) (lf 14564384921) (lf 852050) (lf 2617434119)) (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 8707709976289488486540) (lf 7896107283534492270646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1468220762355195910) (lf 9530408974) (lf 1468220762355195910) (lf 1468220762355195910))) (node (node (lf 92918464454791) (lf 14832803997) (lf 999542) (lf 92918464454791)) (node (lf 990895282853224588) (lf 3293467) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 11879653521) (lf 9127018504) (lf 11879653521) (lf 11879653521)) (node (lf 113263389532298) (lf 10066542614) (lf 113263389532298) (lf 113263389532298))) (node (node (lf 13624500363) (lf 893033) (lf 13624500363) (lf 13624500363)) (node (lf 1324087980348203014) (lf 3522881) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12282290327) (lf 74773770682376) (lf 12282290327) (lf 12282290327)) (node (lf 131406606491851) (lf 950298) (lf 131406606491851) (lf 131406606491851)))) (node (node (node (lf 1130630) (lf 1761367) (lf 111063962566726) (lf 1130630)) (node (lf 83417800140907063963435012) (lf 1684415537855774774) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 3277175) (lf 1417261) (lf 1417261)) (node (lf 8523341855) (lf 9396191244) (lf 8523341855) (lf 8523341855))) (node (node (lf 10134560903) (lf 1794139) (lf 999506) (lf 10134560903)) (node (lf 6789122479188201341064) (lf 3326211) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 61026049810447) (lf 1319016) (lf 61026049810447) (lf 61026049810447)) (node (lf 117661167575174) (lf 675621309711040532) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 1006739467) (lf 14967070935) (lf 1006739467) (lf 1006739467)) (node (lf 1319071) (lf 3211559) (lf 1319071) (lf 1319071)) (node (lf 12483739828) (lf 765686711228645384) (lf 12483739828) (lf 12483739828)) (node (lf 59928551710733) (lf 10067181590) (lf 59928551710733) (lf 59928551710733))) (node (node (lf 918828891648401546) (lf 958501) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 100067236438150) (lf 3342663) (lf 100067236438150) (lf 100067236438150)) (node (lf 12416639145) (lf 74774978920456) (lf 12416639145) (lf 12416639145)) (node (lf 7583965201) (lf 11006705700) (lf 7583965201) (lf 7583965201)))) (node (node (node (lf 2483134469) (lf 65426780905495) (lf 13288505414) (lf 2483134469)) (node (lf 116560313417877) (lf 2089087) (lf 116560313417877) (lf 116560313417877)) (node (lf 59926403964941) (lf 3244411) (lf 59926403964941) (lf 59926403964941)) (node (lf 12819226783) (lf 765690004797341710) (lf 12819226783) (lf 12819226783))) (node (node (lf 11208351879) (lf 67626072629275) (lf 966760) (lf 11208351879)) (node (lf 85232590831888008332066826) (lf 3293453) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 131403384971431) (lf 1056884) (lf 131403384971431) (lf 131403384971431)) (node (lf 114362699792520) (lf 93468420816916) (lf 114362699792520) (lf 114362699792520))) (node (node (lf 1812062219) (lf 17114587351) (lf 1812062219) (lf 1812062219)) (node (lf 1351717) (lf 3326247) (lf 1351717) (lf 1351717)) (node (lf 12148056213) (lf 9127657480) (lf 12148056213) (lf 12148056213)) (node (lf 130305886871693) (lf 11006148634) (lf 130305886871693) (lf 130305886871693))) (node (node (lf 9346855575561) (lf 138554573168812) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318121824421) (lf 3195219) (lf 97318121824421) (lf 97318121824421)) (node (lf 1531963) (lf 82472767504396) (lf 1531963) (lf 1531963)) (node (lf 14027432137) (lf 11140743206) (lf 14027432137) (lf 14027432137)))) (node (node (node (lf 4764803079) (lf 118761685827734) (lf 130855440597066) (lf 4764803079)) (node (lf 84023517546408279781031942) (lf 1056881) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 130303739125925) (lf 7896107267041817853976) (lf 130303739125925) (lf 130303739125925)) (node (lf 1548473) (lf 108861181181966) (lf 1548473) (lf 1548473))) (node (node (lf 13356032135) (lf 14832853205) (lf 15972860014) (lf 13356032135)) (node (lf 15944730714125) (lf 3277079) (lf 15944730714125) (lf 15944730714125)) (node (lf 11879702701) (lf 7305550239107557474312) (lf 11879702701) (lf 11879702701)) (node (lf 1486237360156401674) (lf 9932963860) (lf 1486237360156401674) (lf 1486237360156401674))) (node (node (lf 5033517067) (lf 1810649) (lf 5033517067) (lf 5033517067)) (node (lf 12081004709) (lf 3309867) (lf 12081004709) (lf 12081004709)) (node (lf 1499191) (lf 9127772168) (lf 1499191) (lf 1499191)) (node (lf 43435743043599) (lf 13556596762) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 1543675923) (lf 1648379043718479918) (lf 1543675923) (lf 1543675923)) (node (lf 101716168319113) (lf 3342675) (lf 101716168319113) (lf 101716168319113)) (node (lf 12819325099) (lf 76972793479180) (lf 12819325099) (lf 12819325099)) (node (lf 16174948497) (lf 11141070886) (lf 16174948497) (lf 16174948497))))) (node (node (node (node (lf 155653) (lf 14765719765) (lf 11409457194) (lf 155653)) (node (lf 5570256915) (lf 1153054011731607728) (lf 5570256915) (lf 5570256915)) (node (lf 1342104577746755594) (lf 3285391) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 12685058205) (lf 9395912716) (lf 12685058205) (lf 12685058205))) (node (node (lf 4764917767) (lf 14564368585) (lf 15838576722) (lf 4764917767)) (node (lf 13745439023113) (lf 3260675) (lf 13745439023113) (lf 13745439023113)) (node (lf 1433647) (lf 7896107285733515526202) (lf 1433647) (lf 1433647)) (node (lf 1468220762757849094) (lf 9530425358) (lf 1468220762757849094) (lf 1468220762757849094))) (node (node (lf 110512261243017) (lf 16980353229) (lf 110512261243017) (lf 110512261243017)) (node (lf 17044242358287) (lf 3326235) (lf 17044242358287) (lf 17044242358287)) (node (lf 16174686377) (lf 74773770223624) (lf 16174686377) (lf 16174686377)) (node (lf 119860459298954) (lf 93468555034646) (lf 119860459298954) (lf 119860459298954))) (node (node (lf 81000833945388945089052676) (lf 958569) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100617059360903) (lf 3547567) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015642742935) (lf 74774575988744) (lf 105015642742935) (lf 105015642742935)) (node (lf 131405532717199) (lf 999450) (lf 131405532717199) (lf 131405532717199)))) (node (node (node (lf 872488965) (lf 65426781003847) (lf 13288226886) (lf 872488965)) (node (lf 98966516727957) (lf 66528440393833) (lf 98966516727957) (lf 98966516727957)) (node (lf 26941055131661) (lf 3342711) (lf 26941055131661) (lf 26941055131661)) (node (lf 12819325111) (lf 9396207628) (lf 12819325111) (lf 12819325111))) (node (node (lf 11208302727) (lf 67626072694859) (lf 15838576744) (lf 11208302727)) (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 61026049777679) (lf 2105448) (lf 61026049777679) (lf 61026049777679)) (node (lf 117661570228358) (lf 82473304375316) (lf 117661570228358) (lf 117661570228358))) (node (node (lf 1812045835) (lf 14967070927) (lf 1812045835) (lf 1812045835)) (node (lf 1319069) (lf 3227943) (lf 1319069) (lf 1319069)) (node (lf 1482805) (lf 108860778528776) (lf 1482805) (lf 1482805)) (node (lf 130306155323595) (lf 10067279894) (lf 130306155323595) (lf 130306155323595))) (node (node (lf 81605370723237347941498886) (lf 1603345246266916900) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1384489) (lf 3244363) (lf 1384489) (lf 1384489)) (node (lf 12416622761) (lf 6272532573176966791180) (lf 12416622761) (lf 12416622761)) (node (lf 14027448521) (lf 11006804004) (lf 14027448521) (lf 14027448521)))) (node (node (node (lf 1006706695) (lf 119311441649815) (lf 13288521798) (lf 1006706695)) (node (lf 1237015) (lf 69827243729007) (lf 1237015) (lf 1237015)) (node (lf 90673421238059478307602444) (lf 3309947) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 96718788214909369626001440) (lf 9529671694) (lf 96718788214909369626001440) (lf 96718788214909369626001440))) (node (node (lf 13355835527) (lf 14899970267) (lf 999528) (lf 13355835527)) (node (lf 85232590957988797898440714) (lf 3244303) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 131404458746027) (lf 2105460) (lf 131404458746027) (lf 131404458746027)) (node (lf 118760746303624) (lf 108861583835156) (lf 118760746303624) (lf 118760746303624))) (node (node (lf 2885804043) (lf 1827037) (lf 2885804043) (lf 2885804043)) (node (lf 99517413531813) (lf 3195179) (lf 99517413531813) (lf 99517413531813)) (node (lf 101716973625493) (lf 129751499767816) (lf 101716973625493) (lf 101716973625493)) (node (lf 1062970472298815628) (lf 11140382746) (lf 1062970472298815628) (lf 1062970472298815628))) (node (node (lf 26939175854089) (lf 131957301805228) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716168335525) (lf 3227987) (lf 101716168335525) (lf 101716168335525)) (node (lf 67624193450027) (lf 765688905285713932) (lf 67624193450027) (lf 67624193450027)) (node (lf 16174948557) (lf 11140923430) (lf 16174948557) (lf 16174948557)))) (node (node (node (lf 1543626759) (lf 122060220711062) (lf 13556940874) (lf 1543626759)) (node (lf 118209782161559) (lf 2105597) (lf 118209782161559) (lf 118209782161559)) (node (lf 130304007577765) (lf 8043735262827291246616) (lf 130304007577765) (lf 130304007577765)) (node (lf 1548465) (lf 9530130446) (lf 1548465) (lf 1548465))) (node (node (lf 1122313) (lf 14832853197) (lf 15972876398) (lf 1122313)) (node (lf 846764701413179532) (lf 3326231) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11879702697) (lf 81372987424776) (lf 11879702697) (lf 11879702697)) (node (lf 1486237360290619402) (lf 130851816718356) (lf 1486237360290619402) (lf 1486237360290619402))) (node (node (lf 9597722763) (lf 1810641) (lf 9597722763) (lf 9597722763)) (node (lf 1368103) (lf 3326251) (lf 1368103) (lf 1368103)) (node (lf 65424633159703) (lf 9127804936) (lf 65424633159703) (lf 65424633159703)) (node (lf 61028197523471) (lf 671770) (lf 61028197523471) (lf 61028197523471))) (node (node (lf 1812111379) (lf 132507191861423) (lf 1812111379) (lf 1812111379)) (node (lf 828759099802173576) (lf 3318163) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 104466222637226) (lf 76973598785548) (lf 104466222637226) (lf 104466222637226)) (node (lf 1522263958689046546) (lf 108863060230186) (lf 1522263958689046546) (lf 1522263958689046546))))) (node (node (node (node (lf 1161938600137375748) (lf 14497259668) (lf 11409473578) (lf 1161938600137375748)) (node (lf 15944596496389) (lf 1153054011597390000) (lf 15944596496389) (lf 15944596496389)) (node (lf 1342104577880973322) (lf 3408241) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16980091061) (lf 9396092940) (lf 16980091061) (lf 16980091061))) (node (node (lf 4765048839) (lf 14564368537) (lf 950354) (lf 4765048839)) (node (lf 84122774184073) (lf 3293443) (lf 84122774184073) (lf 84122774184073)) (node (lf 25841409253391) (lf 8043735281518988918842) (lf 25841409253391) (lf 25841409253391)) (node (lf 117661570236615) (lf 9530458126) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 756688309946753158) (lf 14832738461) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 86441664369572614550798350) (lf 3490079) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16174686353) (lf 74774575529992) (lf 16174686353) (lf 16174686353)) (node (lf 119860593516682) (lf 108861718052886) (lf 119860593516682) (lf 119860593516682))) (node (node (lf 95118293049483) (lf 860197) (lf 95118293049483) (lf 95118293049483)) (node (lf 95668787273862) (lf 3211591) (lf 95668787273862) (lf 95668787273862)) (node (lf 855785096552431766) (lf 1071931485890396168) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 131405532684431) (lf 93469494558756) (lf 131405532684431) (lf 131405532684431)))) (node (node (node (lf 1409359877) (lf 47834326425623) (lf 13288407110) (lf 1409359877)) (node (lf 116558702772373) (lf 1702429936633724986) (lf 116558702772373) (lf 116558702772373)) (node (lf 24741897609229) (lf 3187075) (lf 24741897609229) (lf 24741897609229)) (node (lf 12819325103) (lf 9396240396) (lf 12819325103) (lf 12819325103))) (node (node (lf 13355786375) (lf 50033349713947) (lf 15972810856) (lf 13355786375)) (node (lf 7969822190145161560200) (lf 3178761) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 131403519221927) (lf 950305) (lf 131403519221927) (lf 131403519221927)) (node (lf 1646665) (lf 675621313469136916) (lf 1646665) (lf 1646665))) (node (node (lf 2885787659) (lf 17114587355) (lf 2885787659) (lf 2885787659)) (node (lf 1319065) (lf 3260711) (lf 1319065) (lf 1319065)) (node (lf 12416622757) (lf 111059801817096) (lf 12416622757) (lf 12416622757)) (node (lf 130306960629963) (lf 10067296278) (lf 130306960629963) (lf 130306960629963))) (node (node (lf 113809185431687) (lf 1941613) (lf 113809185431687) (lf 113809185431687)) (node (lf 31338833174537) (lf 3293515) (lf 31338833174537) (lf 31338833174537)) (node (lf 12416622745) (lf 78074720927756) (lf 12416622745) (lf 12416622745)) (node (lf 16174948559) (lf 11006853156) (lf 16174948559) (lf 16174948559)))) (node (node (node (lf 1543577607) (lf 122609976533143) (lf 13556662346) (lf 1543577607)) (node (lf 30238247673875) (lf 115457138711704186097745982) (lf 30238247673875) (lf 30238247673875)) (node (lf 97318390292645) (lf 3416479) (lf 97318390292645) (lf 97318390292645)) (node (lf 1564861) (lf 91268994875406) (lf 1564861) (lf 1564861))) (node (node (lf 11208417415) (lf 14765744330) (lf 15838642284) (lf 11208417415)) (node (lf 85232590957989897410068490) (lf 3277077) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 131404458746023) (lf 76974940848136) (lf 131404458746023) (lf 131404458746023)) (node (lf 118761216090248) (lf 111060607123476) (lf 118761216090248) (lf 118761216090248))) (node (node (lf 2885902347) (lf 1827033) (lf 2885902347) (lf 2885902347)) (node (lf 11544101029) (lf 3244331) (lf 11544101029) (lf 11544101029)) (node (lf 103915996881045) (lf 130851011411976) (lf 103915996881045) (lf 103915996881045)) (node (lf 1695823) (lf 11408850970) (lf 1695823) (lf 1695823))) (node (node (lf 79724190736521) (lf 138554371571884) (lf 79724190736521) (lf 79724190736521)) (node (lf 92919941079177) (lf 3277139) (lf 92919941079177) (lf 92919941079177)) (node (lf 67623924883483) (lf 9395453964) (lf 67623924883483) (lf 67623924883483)) (node (lf 14027432081) (lf 130853024677926) (lf 14027432081) (lf 14027432081)))) (node (node (node (lf 2617368583) (lf 14564384981) (lf 13556957258) (lf 2617368583)) (node (lf 819742003801809030) (lf 2105585) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 130304812884133) (lf 7896107278036934131756) (lf 130304812884133) (lf 130304812884133)) (node (lf 9445588753034933305504) (lf 9530310670) (lf 9445588753034933305504) (lf 9445588753034933305504))) (node (node (lf 79790579942186610048679940) (lf 14832853149) (lf 966772) (lf 79790579942186610048679940)) (node (lf 990879889489035404) (lf 3244315) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16174686383) (lf 82472499068936) (lf 16174686383) (lf 16174686383)) (node (lf 119860593524939) (lf 9933062164) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 13624254603) (lf 1777873) (lf 13624254603) (lf 13624254603)) (node (lf 1324083581899038726) (lf 3391789) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 101717107859607) (lf 891787500795248648) (lf 101717107859607) (lf 101717107859607)) (node (lf 131405532717255) (lf 851994) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 5570207763) (lf 139654084813006) (lf 5570207763) (lf 5570207763)) (node (lf 828759099802157192) (lf 3514795) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 4094124077) (lf 93467883945996) (lf 4094124077) (lf 4094124077)) (node (lf 1522266157712302098) (lf 11409178666) (lf 1522266157712302098) (lf 1522266157712302098))))) (node (node (node (node (lf 1138823) (lf 14765695124) (lf 11409506346) (lf 1138823)) (node (lf 46731190509573) (lf 1684412239320891446) (lf 46731190509573) (lf 46731190509573)) (node (lf 102266259734699) (lf 3252619) (lf 102266259734699) (lf 102266259734699)) (node (lf 12684992669) (lf 130851279847436) (lf 12684992669) (lf 12684992669))) (node (node (lf 9597689991) (lf 14564270233) (lf 966738) (lf 9597689991)) (node (lf 101715094462613) (lf 3318163) (lf 101715094462613) (lf 101715094462613)) (node (lf 61026049810471) (lf 7896161336625625464904) (lf 61026049810471) (lf 61026049810471)) (node (lf 113263121064070) (lf 1062927584633618446) (lf 113263121064070) (lf 113263121064070))) (node (node (lf 1138699) (lf 8523603999) (lf 1138699) (lf 1138699)) (node (lf 270367) (lf 3162407) (lf 270367) (lf 270367)) (node (lf 1532085) (lf 93467615510536) (lf 1532085) (lf 1532085)) (node (lf 1679437) (lf 10067001366) (lf 1679437) (lf 1679437))) (node (node (lf 774704907479523466) (lf 958573) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 100066833784966) (lf 3227975) (lf 100066833784966) (lf 100066833784966)) (node (lf 12416639157) (lf 74774710485000) (lf 12416639157) (lf 12416639157)) (node (lf 8781650092566125265038) (lf 11006525476) (lf 8781650092566125265038) (lf 8781650092566125265038)))) (node (node (node (lf 1409392645) (lf 65426781003799) (lf 130855172161606) (lf 1409392645)) (node (lf 116560313385109) (lf 140754468700348) (lf 116560313385109) (lf 116560313385109)) (node (lf 33538124898317) (lf 3219847) (lf 33538124898317) (lf 33538124898317)) (node (lf 12819292335) (lf 82472901722126) (lf 12819292335) (lf 12819292335))) (node (node (lf 10134610055) (lf 67626072694811) (lf 950376) (lf 10134610055)) (node (lf 85231410240267290920763402) (lf 3293449) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015105904807) (lf 1319028) (lf 105015105904807) (lf 105015105904807)) (node (lf 57729259986953) (lf 9932324884) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 5033271307) (lf 14967038159) (lf 5033271307) (lf 5033271307)) (node (lf 1319057) (lf 3309863) (lf 1319057) (lf 1319057)) (node (lf 12685058213) (lf 9127477256) (lf 12685058213) (lf 12685058213)) (node (lf 121509793849485) (lf 10067329046) (lf 121509793849485) (lf 121509793849485))) (node (node (lf 7600770206283894702214) (lf 132507057627309) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 57727112241161) (lf 3342667) (lf 57727112241161) (lf 57727112241161)) (node (lf 12416524441) (lf 81373255860236) (lf 12416524441) (lf 12416524441)) (node (lf 14027448465) (lf 93469628776486) (lf 14027448465) (lf 14027448465)))) (node (node (node (lf 2617319431) (lf 122060287959190) (lf 13556842570) (lf 2617319431)) (node (lf 84023517438318590189256710) (lf 1056895) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915460059301) (lf 3506559) (lf 103915460059301) (lf 103915460059301)) (node (lf 1564857) (lf 93468018163726) (lf 1564857) (lf 1564857))) (node (node (lf 13355901063) (lf 14899962058) (lf 15838658668) (lf 13355901063)) (node (lf 1286173) (lf 3211543) (lf 1286173) (lf 1286173)) (node (lf 7583703057) (lf 78074452492296) (lf 7583703057) (lf 7583703057)) (node (lf 1663051) (lf 9932783636) (lf 1663051) (lf 1663051))) (node (node (lf 5033385995) (lf 1827025) (lf 5033385995) (lf 5033385995)) (node (lf 12080971941) (lf 3260715) (lf 12080971941) (lf 12080971941)) (node (lf 846777897163456660) (lf 9127755784) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 61028197556295) (lf 13288128538) (lf 61028197556295) (lf 61028197556295))) (node (node (lf 7674638256168252850312) (lf 1957999) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 97318121808009) (lf 3293523) (lf 97318121808009) (lf 97318121808009)) (node (lf 12685107371) (lf 909804095509053452) (lf 12685107371) (lf 12685107371)) (node (lf 16174948553) (lf 11141021734) (lf 16174948553) (lf 16174948553)))) (node (node (node (lf 4764852231) (lf 14564384969) (lf 13556990026) (lf 4764852231)) (node (lf 963870386419851398) (lf 3195139) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 130303739076749) (lf 7896107279136445759534) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834057990151) (lf 130851414065166) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 79791760605864921497911300) (lf 14832804045) (lf 999540) (lf 79791760605864921497911300)) (node (lf 990895282853224596) (lf 3277083) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 11879686313) (lf 7305586267904576503816) (lf 11879686313) (lf 11879686313)) (node (lf 981897982156300426) (lf 9933111316) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 13624270987) (lf 9445732885817342951584) (lf 13624270987) (lf 13624270987)) (node (lf 1324087979945549830) (lf 3350935) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 12819292327) (lf 909801899304763400) (lf 12819292327) (lf 12819292327)) (node (lf 113813078204559) (lf 15972810778) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 1812127763) (lf 139654017433774) (lf 1812127763) (lf 1812127763)) (node (lf 32438747504683) (lf 3539301) (lf 32438747504683) (lf 32438747504683)) (node (lf 12685107373) (lf 108861046964236) (lf 12685107373) (lf 12685107373)) (node (lf 1522266157846519826) (lf 11409358890) (lf 1522266157846519826) (lf 1522266157846519826))))))
set_option maxRecDepth 524288 in
private def p10109 : Prog := (q (q (ReplayFast.packedGroup 6 0x4ae200812b07dd07ae17482f9040d04e60f58138808b007c13c402b8056011212cc1dd034d06ae0ee81aa83bf116c12c80c080df017c0ef803300dd075e0eb827a861b01541864295845a11420a0c15b041e0bf4166829480ef050403b41f7824607da235c46b05b50c2600b83088907046406a44638252041222cc11f08c50b4602c81ba85570aac1774271848603620fbc05505a106fe0ba845880df069c03781aa80eb014c03a413984b6095c0f88233037d0116022813880df01bc0ef827103ed0606093810105be037209cc181091603d40d980e701ae04e40c7816703390cae0ad80de852f059c1954075803a0a5a033c07500cd0a96152848e85df08b417c82ef056a08240d581d508a10dde0268376852f0a9c14b447d825211f20fec20103f9032602b81d902b203220cfc19f05690bfe1c6800f077d0a5e16c82e284f304a40ed8278831b0ae417f4159803e014400240bf82b20262034c021024e11f2033c06700d2091405f418b8412066a07ec1c50382092414b40a783160634242409b806a0294053809b01ce03a409d80fc88ff0634074447783ba071424a81c0840f068c24881fe840b081c12c820484e309c40e2427b80ae09ea067c083019d11a603c8468843705a410d446d80ba12621bcc02501b901be02f806e844f089c24142378232036211ac23704a608d2197c11f01a9041e08c810686530cbc1318328852b0a4c14441c380ba07440e14247848e0a52171c05305c5025e03f80968313009400240cf86f208bc23640c985de06ea037c0cf019200cc0ef806e818b091c0c480c482cf05ac0b380e68893054406b421b82ce035a10cc21b04aa0862111c083089106a6111821d0351092e08e811b033907de02f81df038107b60fb8477050504f609e81ed03ee11fa0f7c03502c603a20f3c1ef0496079a24cc1d1023e01a2142c27d04fe04f4142449788ba0b8424ac1a7035609c6124827084eb046413a430384560c0a249c0d902d6035207cc0f901ad11fe01c81a683ef07dc141418181ea03540c080d6833700e40d54117822e066c06c818508fd117603081c0858308ac0ff427b84160b02138c21f08b905fe09f817f03390336118828c808b033c066802b01ea0112121c27104e60614121828e83db07b413d813d050511fe13a827103e707cc14141cf80ba073c0e0432b865611fa22ec32b08b9097e195825e833b0cac0ce4491845207540e2429583120a52168c17502090846108815b05a10cce01c81a88587015c161432b8656098c199448f8256007406e448b81ea122a246c05d03a20702245c02b01c9060e0268100817b02f40608183011d122602f8008890f061c0904485807203a2241c04302de02b2240c01700420cf219fc01700420cfa16fc10905bd02c61518299016111fe0c08139033911f622f8100860f099c130842e859b0c1c166447b84c2108223cc15b07910bfe040820f02b60bfa162c07d058911de0f681a6858b005c162447582d603ea239c3f1024a0e6a234c015001a0a8a181c1bb08d207f2160c22d058107ee15681fa85ff008404c42fd82b6008407042fb82520402171c125020106860d781a085bf03ac06a42c5801a00120aac15501b104b609680f101c90b0e11681a70352075410482c1837611a415a42bf82fe048215dc0a50119097612e80c6856b08b42214297847608ca14ac29705290ac617e82c4800b0b7c00242af85be0b0a154c2df05750a7e17d82c0853b0bec158429b85f60aba14cc303057d09ae18182b4826f0bfc135400585520012063c29f0009031606380c481970a6409b4077819e01da05ec0cb017902ee06580ba8183032c0604283853a0a0a056c0cd01590a3e14d828e828b033c0a242e180c207120c9c19305c60b82238c1e5006606aa231c05b00ea01a2168c02505a10a8e1518004889308bc0fe4379845e07fa188c22f08850a86016800885170a84002428785160a1a184c0ef01bd0c1e18183088603068c22482d284f3068c13c82e7060e0c0216dc04b05b50a9600282a5059d0c3e146831103fd0b960d1800505ca0c3c14f425d861e0de20d9c0f501a905160fc814500ed06c60d8825d036511760f8823b04bd0b4616880de861b05d408141e980be07a2140c0f501ad0106020800883d300c40044137826e07a414042f5823e118a163c1ff055b001417a8303054500fe01f82c7061a0ab2168c2d108ba0682237c03703550dee11581fc817f032c05f437985ca0682142c29d05090c561bd826306f10b7618a82dc856f0c3c15b446d816a11ae17982bd860e0af2054c0cd0151089605a846b0205054e0a980f301ad02460458225012111ae15f830305ad0896112845a8157033411380aa88b7033405542c988b60b22234c2eb05e5119e005837c85670c1c1594465823e0362188c2f3060e0c42231c15101b1118622a82d285730b3418182b888b3014c092810485b701ec22c42ab85560b6a22fc2d9054f0014152c2a70549117615582e888b70c3c17842eb860e0baa22cc0b9016500a6014800885ef0bec17b445786060bd20dcc1b9000a0bac18382a088ab111406e445380b206e2227c05b089d0bb617d82ec88a3015c0dd444f80660022017c02f0011113602d800888970b640824449861e0b9216ac30705a9111e1698445861e0b22221c08303fd) (ReplayFast.packedGroup 6 0xf3205fc18d048d02f62068263082102de1648246816b099421740b187d2098c1f5407b80f60eda057c20b030d028e00b801d066d028602882a48097012c02a805106d5027600b8338812f0074063409385da0b42027c04f00b20dca046c20f0581005600a828680c3006413e403f807e0b02011c0230921011e02c82ad06f500461498010807f07540c5403d80fa07f2019c01704f1006e09f82be8023049c10a400783ba001c2378209006e063c01e8277036e024c008826304ae018c21f401187fe018c219400780c2001c0ee83c3008e0f54019839700a2006c01e8407018608bc041803f06fa082414681ff058e033c1d882f1002205c415b83e502a202fc0a4406183ba018407e803e800f0774003804780ba07140e7848d03c1001e01e81dd0066011c0e281bd000e069c0d5821f03e208240468081012e073408181b5043a07e4091826f013a11041f183a50866030c07083f9005609941f6409d80c60e4c1ba809d021a0f4410180d5005603ac02183d3018e02f400783ae812f077402381c5000e06ac0de81a703e2074c1298216811b0f3c03183c0808f08a401e81dd006600fc104808d0142024c0238443074a0f3c17880c300360adc04b409383c60f82046c229007a07740198209049208cc11e8239011a07940ff84570146011c1c683bf05fe024a051c39306ea0ebc128809d8782006c1c94093808e02e41d280b1079d01fe15882c680c708bc023403f83ba06ac0d28007005a04e40e281c1047600fc1194047810605d4188830f05e60a4416a81f704fd00fe12a8249036a069201ec03d03ba00fc22e81c1037a001c023805d0452069c0d5821f0492090412d823d047206d41e3842907060ff41ed817505760edc08282da807f00fc23d8422807f00f40ee81cd078e11bc109809c807b077401980af091a0e6c1c18421007a066c0d581a507e200b40d6834f001601c4077803f02b6109a01ec033015e02d41cd801b03ba12341c181cb0126082401e81030552087417081c502460ff400381a707b603cc0da807f005604341f3403d806602bc05a839b03ba12341c18049003610840e3821f04b2069c21383f1005a056c1a78309001601c407782cf05360a7401e8063014602dc07a83b6816b0774019845d038206f4023822907b60e6c21483fd00fe030c0ba80b5020b0a6414f82d706260412081c1cd0396097a057c1dd0066108c112824d05c20714003804700ba069c0d581f104120f6c1cd842907fa074c1c1807f0186006c0ba8245047e044408182d305b20adc14f8097015e028405c808d076d0936112823b03c308cc12681e0844b108c0ee803308ba07040de804700ba08a41ed839b08520ff41c1807f018605d40888224842b056c10a82fc8513056c1238215859a0a220f2c07d03ca02041d441eb8856055e131843481e70f1c1cd842707b60fc4239807f03d502760ab846f042a0272078c0f101e606720f1c26307b906a61e48263079505de0bb819c811f023c04581a903c507be00f81db060207ba13ec00d03f701f4105820103f507ae06180e0824b082c0f540b180fe02c2063c053024a1154063427981de107a12bc41b0872063c20142518092003c151424f85560c32097c12f033904ae09582b9072904ae095812502520fd2086c04d021900fe00b803e81630144058424780420caa0f2c08304f1072602982fa834300640d0413d83ca095a09dc13d027506e60e4804f045606e210ec24f04a209fa07ac21d01e90316062824683f3093c128827c83a307e40e842b9873e049c1cb42a98476092412f42878102123a019c05f006611a2111c22f08d6088a020c05d065e010423642578066069a0f0c25703c10586012828481130494171801d08c101e600680a300f2022209dc03901c9026e0b0813b01360672142c41f088e060a139c3cb078e08041d54241846606f20f0c1e1050907d60a9803502c205440bf417b82f605220f1c24104050266143809905520c2a0e8c1f504e503860ad80e0828b12340e8811f08da078c0a2827285630a5c19d800b06dd0a5e007800d06690a3602482b884f301ec03f83ac84d7016402a837683df014c231418f83ba09aa0c1c1270305038e071818e82cf07bc0b1819104f1055e01b81a6817b02f404640f58442023204ec1f104bd026e0748191032a059c073809d013e088404d815701ea02b204dc151013505fe06c80d7029211fc0bf418f831e0a5a0c3c083058d041614681050522048c13f40c5862e0ac4062410d821a004422f81828177106c11683e080cb02940458065030e02ea15cc07b001e02e405840e18042038415c809882d706640b580c0852f0ca414b4469865211da125c329049505fe194817e84d70ca424b425f8652097a0cec32903390226234826b0111124610682c6891f083c163444b854e112a058c01b018602c201fc03f01bd068e0ed81a286f304941bc448b88be0c3212cc03904b1122609f80fa804f009c244428f81e6053406b413b81ce04ec0744185830a0a3a004c05d001102ee06080ba822b0454243c0f701a9121609f8486842303bc0d7821088a3020c153441f824e037220ac13503dd0306045808f048203021f7c3ef082a08b4117841e882b10a4118841487df0f8c1ed822b07b109e601a809c842f086410b821f034d081e078811501a9)) (q (ReplayFast.packedGroup 6 0x17c0178480803b01bc0b4401b80fa0a9c00381650349001600280db0111005e1aa8439081e018421d40058052052403e800f002e000414b8075006e052c002816b031e017c01781250085005e012833f0382022a007c0b5035a005c00781490052006c00e843f045601f40108022803b007422783a08047016415382c702ca0192010c01b087e08ac03e8059000208140068357005a10bc11a83e102ea0b0c1778157055e0cbc0598227010a021c18d401b8036040c100807d00b208ac01080470376098c179801d00d1006e062800d0042098c17982d505d602740e3803d037e0f7200bc1ad001e0524000801700460ef200bc05b071210fc03e8017005a0f840da82af05dd005e21f822b07120cb41988001006601640688357002e014403f801b00cb082421c847100ea0e8202dc1030042098c17982bd070a06d41ee400f8292003c0d6802900b201f40328411087e0094115805b058e082c21e405b845600341ab8001012e0cbc232811f01d6053c02d816b03b2024c1bc406582f6080403e8065001a0314100807d00b20084181826305e60764034c2eb013a071c01ec097073a11641a8400f829201a4000826b08120e041da841b001e01f40c482f907de00f2034c001021a0164000807d00d21044019843f0712009414582bd036a0f82034c00100fa0804024806584c610342198025008d01560a680f8809f003403a404b833a092c243404984c6066a011c0010045010e1bf83d7078a0d2c03c83b2806f0154026831480670e2400783bc80530004086402384c60ee2010c22b0079006e0268017054e0b641678127030600cc20f844b021e042c09b80ed02e6064a000c00102a2036408c8096802305e40bb400981220302001c28303e6096c0c2827480030544000801b00de000c1fe804b0735000e000801b00de001c0a8801100060022008c0db0256008402583a5071e0e8c008839e804310141e1840702821002004c001003601bc00380370012012405180db0256054422480d901d6042406e82cb05aa04041cb840107aa062c04180a080370544000801b07fa102c025839b00be00bc01383c7069e109c1088420803705440008023004e000c00d8021004a10141e1808102b60192011c00102a2036c04b80d7027201b40704021809605aa00dc3fb00960e62001c15100520362000c00105ea025a000c14902a2035c06c813f01d6036c0d68001071a0e2c00180df06e1000e05b808c800306b405a80030002065c027815101ae036409f810901d6036c02580690456010c01d801b04da008c01081a88047042407582850046029414383c080d30f3c03480be8087036c07d40238106122a000c00b0046054406b80eb000210f41e580cf07c100060a880d701d603640848001050a012c00580db04ce02940b580af00360474075800b015e000414280c10086098c0d2813d081902be0c380cf0681029620983a3086e0d6421d813d023a03da011c15101b2042406d80a50696060401b824f0319000e0d6804f016a00940018023087e10f411580af07c1008e05a81ad0006054402580d90212035c0758161009e065c05f822b0046098c1e4419782a2036406b813f01b6037e05280fa8007054406b80eb01b6000c00580df087e10f41ab822b041602940ff80b70795037e00181510096036408480d701d6058401280db032e029406380bf05820bc422280df04c611e40c740bf879e110406780be832f002c0d340a582a2035c052801a818b098c219409183be0242036c0c500121234036846c82f7098c206406587fe0e5c201840500ca0f52024c04902d3014c026836c81f7038407d40c5818a05a2052c0a501b2119408e80c082d3123423681e7038505260de84208247098c1b1412184c60d9a082c26306b9022e00e808a81ef010c060409d8456114a045c0250139006e07b815101b2048c00d8121011605240ca80a50209022606b813902d2065c0cc817a80a3002c0dc404b81b2035c08480eb0111012602580510091055e130815683770b1417c803c8097012c1c841a3803e068a0cfc08300fa0eba0acc08302b10236040808c80af015c17682f708a2067c14a4143835e105a01fc22b05da0bdc01f81ba8023083c008413b807204ec0a181ec8127024c16741c5803e076c17241c180be00ba034c08100d1030e0ba82228133003c0fd40658186083c04c402980ca00a20dec263084902e6131835e80f302e403c4103820610ca0dac23102ea0b6a033c05900aa0f6202dc05b00cd033614980cc834b069421640498092014c1b941ad882e098c20d410d821a0ee20d5c00d06a1069e1318350834b098c21c419b870a003c1dc40fd81fa0fca0c7c43104c610f20c6c34100160dd20c5c467068d061e1b8800b067906061ad800b071905fe1a28263068505c61a9826706ad05ae1d082630739059616782d9030105161838157074d04e606b848901b1025e18381ea80eb01d416f80968247035c24280d8816b100c13183fe816302c413480b482230cbc232814f01e1043613183bc820b086c0b2410384c610fa07ec26307ed03d608c8237090611d40a1824281e7042413840ef851e05fa050c01d0141008e040802281c305bc0b5404f80ae013a062c0410289026e01a809a817f083c14480c5017d033e107824705920ad2063c20b041a) (q (ReplayFast.packedGroup 5 0x46c08e801f006a00bc01480e9004e06440b38021013d0026008801702d6014c0038149003604740118009003f079408f803b056202f400c8015018e0972004c15300360474011811f00760544004401b81b2054400d401d883600141c4401b80220364003803b0362005c0b58053017a05240128415026a031c10c8147002a0c7418f80ff0645005605e81af002a0ee4030842e802f004400b81e900cd005e0208007017a00640a481e902860e04005801704ba082c20e40178062005c019801c802b02f40d78430802702c4000802b002202c4000800f000e02f40a4834d000a0cd4026828f06b2010c1ab816b003e026419d801d03ea05440ca8008800f00ac003835104c60d5a003c149000e01f4015802d0219001e008802b005a06b4002800700de00fc09d816b00260694079801a801f05240588001001e054c00e8195007205440fa84650011003e00b81b7001e02ec21e83e1077a10fc012801500560d5a00ac01102ea01640068015006e0f2c1898415019a0692012c28f004e053c012400f8022011c0f1811f0366081400b81b707de08d41318433077200f408881750402003c0538324808f0044086826304020f7421980c3070900fe01582b0801f00441168059017a03240b5818f021a018400740378022016402b803f0179004601b80b4801f003c07e804b0022011c08240118096010c00880470171004602580470242003c00880490096011c105804f03ae09ec0ea826306920d940318368809f011c0bf404b86a2011c00783f28093003c024812306c101261f88047805602c2021c1e9000302c400080fc807302c40a88280805b00e4058828f03ea0544016403382a200ca010c22100410106018844c807b06ac1dc4037801e004605880fd0022025a019c15f01dd00be0ae8163033900b6047802d08b5008e01180b0805b02ac11083328053034c07380e301c9007e00f80130695009612580f101a900760a9824b003a0352008c28f004a081c008402781ae036408e80f0804b081c0128107022e04ba012c131020d008601080ac804700d40968415033a057420a80f101cd00860b6816f01ad0076078824b02a9006e029847c802f067c03d83da801f0004058400580820012001c017077500060008097001e046408a805501b2053c121804b000605e40998106801f025c00080db01e90016036846d065e047c227801c800302d4014800f000a0004227805d0542052403e801b08da0cbc08f801d83a201da00dc171009e0512002c00f000201b404b400180520524002800f004e01f4000816b00ea01240194005805200041588149001e001400e801b0146) (ReplayFast.packedGroup 3 0x5880d1012e0004058800f0026001c05e8149000600140fa80c6800b02c4000800f0026002400b816b000e02f40a4800d083210b400281a1070e0ba4005815907bd003600880b10002003c009801702d6014c00380bd003209b409481db03de068c02282e705660b5403581c900e601c40be811305ba007418282630195000e00882050012001c01d81b1002e05ac02980bd0292006c249801f015200940af80150006031c10c832706420c64006809504e5007e0088149000e005c0b5805300360364249814f013500360088053038a0034086401b8076))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10109 : (runProg 5 (evenMask 217) (s10109,get4 s10109 0) p10109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h66 h73 h77 h89 h98 h116 h121
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s10109 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2146,(R (R Z7648 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R u1 Z421 1),Z2866,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z3821,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u96 Z1556 96),(R (R Z6993 u34 34) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩⟩,⟨⟨(R u1 Z102 1),(R u112 Z2275 112),(R (R (R (R Z7748 u34 34) u98 98) u105 105) u116 116),(R u1 Z102 1)⟩,⟨Z565,Z3321,Z565,Z565⟩,⟨Z1145,Z5666,Z1145,Z1145⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R (R Z7134 u34 34) u98 98) u122 122),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩⟩,⟨⟨Z173,(R u112 Z2387 112),(R (R (R (R Z7768 u34 34) u98 98) u123 123) u125 125),Z173⟩,⟨(R Z721 u77 77),Z3447,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1244 96),(R (R (R Z6783 u34 34) u77 77) u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R (R Z7297 u34 34) u77 77) u98 98),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩⟩,⟨⟨(R u65 Z239 65),(R u50 (R u49 Z2523 49) 50),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z962 u17 17) u51 51),Z3619,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u89 Z1400 89),(R (R Z6863 u105 105) u116 116),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2017,(R (R (R (R Z7450 u34 34) u77 77) u98 98) u122 122),Z2017,Z2017⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z2189,(R (R Z7733 u34 34) u98 98),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z480,(R (R Z3025 u51 51) u57 57),Z480,Z480⟩,⟨Z1095,Z3855,Z1095,Z1095⟩,⟨(R u32 Z1582 32),(R (R (R Z6998 u34 34) u98 98) u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩⟩,⟨⟨(R u65 Z116 65),Z2295,(R (R (R (R Z7753 u34 34) u98 98) u105 105) u125 125),(R u65 Z116 65)⟩,⟨Z612,Z3327,Z612,Z612⟩,⟨Z1164,(R (R (R Z6546 u34 34) u98 98) u116 116),Z1164,Z1164⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z7173 u77 77),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩⟩,⟨⟨(R u1 Z195 1),(R u112 Z2428 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z3500,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6826 u122 122),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z1934,(R (R (R Z7356 u34 34) u98 98) u116 116),Z1934,Z1934⟩⟩,⟨⟨(R Z296 u66 66),(R u50 (R u49 Z2531 49) 50),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z988 u81 81) u115 115),Z3651,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1444 96),(R (R Z6882 u122 122) u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2050 48),(R (R (R Z7525 u34 34) u98 98) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2209,(R (R (R Z7738 u34 34) u98 98) u122 122),(R u1 Z41 1)⟩,⟨(R (R Z510 u66 66) u73 73),Z3211,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1105,Z3869,Z1105,Z1105⟩,⟨(R u96 Z1606 96),(R Z7070 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩,⟨⟨(R u65 Z126 65),Z2315,(R (R (R (R Z7757 u34 34) u98 98) u116 116) u123 123),(R u65 Z126 65)⟩,⟨Z640,Z3378,Z640,Z640⟩,⟨Z1187,(R (R (R Z6559 u34 34) u98 98) u122 122),Z1187,Z1187⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z7228 u34 34) u98 98),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩⟩,⟨⟨(R u1 Z205 1),(R u112 Z2433 112),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z883,Z3506,Z883,Z883⟩,⟨(R u89 Z1341 89),(R (R (R Z6842 u34 34) u98 98) u116 116),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z1960,(R (R (R Z7401 u34 34) u77 77) u98 98),Z1960,Z1960⟩⟩,⟨⟨Z354,(R (R Z2782 u114 114) u117 117),Z354,Z354⟩,⟨Z1016,Z3699,Z1016,Z1016⟩,⟨Z1466,(R (R Z6922 u34 34) u98 98),Z1466,Z1466⟩,⟨(R u112 Z2067 112),(R (R (R Z7590 u34 34) u98 98) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z2239 u105 105) u123 123),(R (R Z7744 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z538,(R u48 (R u32 Z3284 32) 48),Z538,Z538⟩,⟨Z1128,Z5015,Z1128,Z1128⟩,⟨(R u96 Z1648 96),(R (R Z7128 u34 34) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u112 Z2375 112),(R (R (R Z7763 u34 34) u98 98) u122 122),(R u65 Z130 65)⟩,⟨Z676,Z3427,Z676,Z676⟩,⟨(R u96 Z1229 96),Z6739,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z7251 u34 34) u98 98) u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩⟩,⟨⟨(R u1 Z213 1),(R u112 Z2477 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z3524,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1360,(R (R (R Z6846 u34 34) u98 98) u123 123),Z1360,Z1360⟩,⟨Z1990,(R (R (R Z7445 u34 34) u77 77) u98 98),Z1990,Z1990⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2810 u51 51) u53 53),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1029,Z3706,Z1029,Z1029⟩,⟨(R u89 Z1503 89),(R (R Z6940 u77 77) u116 116),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2076 112),(R (R (R Z7596 u34 34) u98 98) u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z2183 u98 98) u105 105) u122 122),(R (R (R Z7649 u34 34) u98 98) u122 122),(R u1 Z5 1)⟩,⟨(R u1 Z424 1),(R Z2891 u116 116),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z3823,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u96 Z1557 96),(R (R (R Z6994 u34 34) u98 98) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩⟩,⟨⟨(R u1 Z103 1),(R u112 Z2279 112),(R (R (R Z7749 u34 34) u98 98) u105 105),(R u1 Z103 1)⟩,⟨Z567,Z3323,Z567,Z567⟩,⟨Z1148,Z5711,Z1148,Z1148⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R (R Z7135 u34 34) u98 98) u123 123),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩⟩,⟨⟨Z187,(R u112 Z2388 112),Z187,Z187⟩,⟨Z735,Z3449,Z735,Z735⟩,⟨(R u96 Z1245 96),(R (R Z6787 u77 77) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7333 u34 34) u98 98),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩⟩,⟨⟨Z269,(R u50 (R u49 Z2524 49) 50),Z269,Z269⟩,⟨Z979,Z3620,Z979,Z979⟩,⟨Z1403,(R (R Z6866 u105 105) u122 122),Z1403,Z1403⟩,⟨Z2019,(R (R (R (R Z7452 u34 34) u77 77) u98 98) u125 125),Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2203,(R (R (R Z7734 u34 34) u98 98) u105 105),(R u1 Z36 1)⟩,⟨(R (R Z506 u66 66) u73 73),Z3054,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1098,Z3857,Z1098,Z1098⟩,⟨(R u96 Z1599 96),(R (R (R Z6999 u34 34) u98 98) u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩,⟨⟨(R u65 Z117 65),Z2312,(R (R (R Z7754 u34 34) u98 98) u116 116),(R u65 Z117 65)⟩,⟨Z616,Z3328,Z616,Z616⟩,⟨Z1167,(R (R (R Z6548 u34 34) u98 98) u116 116),Z1167,Z1167⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7178 u34 34) u98 98),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩⟩,⟨⟨(R u1 Z199 1),(R u112 Z2429 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z3501,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1307,(R (R Z6839 u34 34) u98 98),Z1307,Z1307⟩,⟨Z1953,(R (R (R Z7359 u34 34) u98 98) u122 122),Z1953,Z1953⟩⟩,⟨⟨Z323,(R u50 (R Z2548 u34 34) 50),Z323,Z323⟩,⟨Z989,Z3665,Z989,Z989⟩,⟨(R u96 Z1450 96),Z6889,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2061 112),(R (R (R Z7528 u34 34) u98 98) u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2224,(R (R (R Z7739 u34 34) u98 98) u123 123),(R u1 Z89 1)⟩,⟨Z512,Z3222,Z512,Z512⟩,⟨Z1121,Z3871,Z1121,Z1121⟩,⟨(R u32 Z1642 32),(R (R (R Z7072 u34 34) u77 77) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z2344 u77 77) u105 105) u125 125),(R (R (R (R Z7758 u34 34) u98 98) u116 116) u125 125),(R u65 Z127 65)⟩,⟨Z643,Z3385,Z643,Z643⟩,⟨Z1189,(R (R (R Z6560 u34 34) u98 98) u122 122),Z1189,Z1189⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z7248 u34 34) u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩⟩,⟨⟨(R u1 Z206 1),(R u112 Z2472 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z920,Z3519,Z920,Z920⟩,⟨Z1347,(R (R Z6843 u34 34) u98 98),Z1347,Z1347⟩,⟨(R Z1976 u98 98),(R (R (R Z7413 u34 34) u77 77) u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩⟩,⟨⟨Z359,(R (R Z2783 u114 114) u117 117),Z359,Z359⟩,⟨Z1017,Z3701,Z1017,Z1017⟩,⟨Z1481,(R Z6934 u77 77),Z1481,Z1481⟩,⟨(R u112 Z2070 112),(R (R (R Z7591 u34 34) u98 98) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z2241 u105 105) u123 123),(R (R (R Z7745 u34 34) u98 98) u122 122),(R u1 Z99 1)⟩,⟨Z548,(R u112 (R u96 Z3306 96) 112),Z548,Z548⟩,⟨Z1134,Z5037,Z1134,Z1134⟩,⟨(R u96 Z1649 96),(R (R (R Z7130 u34 34) u98 98) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨Z141,(R u112 Z2376 112),(R (R (R Z7764 u34 34) u98 98) u123 123),Z141⟩,⟨(R Z718 u77 77),Z3430,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u96 Z1232 96),(R (R Z6754 u34 34) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7253 u34 34) u98 98),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩⟩,⟨⟨(R u65 Z221 65),(R u112 Z2478 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z936,Z3525,Z936,Z936⟩,⟨Z1380,(R (R (R Z6847 u34 34) u98 98) u125 125),Z1380,Z1380⟩,⟨Z1996,(R (R (R (R Z7446 u34 34) u77 77) u98 98) u105 105),Z1996,Z1996⟩⟩,⟨⟨(R u1 Z411 1),Z2823,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1040 u116 116),Z3756,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1516 u77 77) u125 125),(R (R Z6943 u77 77) u122 122),(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z7643 u34 34) u98 98),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R Z2186 u98 98) u105 105) u122 122),(R (R (R Z7650 u34 34) u98 98) u123 123),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z470,(R Z2892 u116 116),Z470,Z470⟩,⟨(R (R Z1068 u17 17) u53 53),Z3827,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u96 Z1558 96),(R (R (R Z6995 u34 34) u98 98) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩⟩,⟨⟨(R u1 Z104 1),(R u112 Z2281 112),(R (R (R (R Z7751 u34 34) u98 98) u105 105) u122 122),(R u1 Z104 1)⟩,⟨Z593,Z3325,Z593,Z593⟩,⟨Z1160,Z5733,Z1160,Z1160⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z7136 u34 34) u98 98) u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩⟩,⟨⟨(R Z188 u66 66),(R u112 Z2389 112),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z748,Z3465,Z748,Z748⟩,⟨(R u96 Z1247 96),(R (R Z6790 u77 77) u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7353 u34 34) u98 98),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩⟩,⟨⟨Z281,(R u50 (R u49 Z2526 49) 50),Z281,Z281⟩,⟨(R (R Z985 u81 81) u115 115),Z3644,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R Z1411 u123 123),(R Z6878 u122 122),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2022,(R (R Z7502 u34 34) u98 98),Z2022,Z2022⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2204,(R (R (R Z7735 u34 34) u98 98) u116 116),(R u1 Z37 1)⟩,⟨(R (R Z507 u66 66) u73 73),(R (R Z3131 u53 53) u57 57),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1101,Z3866,Z1101,Z1101⟩,⟨(R u96 Z1600 96),(R (R (R Z7000 u34 34) u98 98) u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩,⟨⟨(R u65 Z118 65),Z2313,(R (R (R Z7755 u34 34) u98 98) u116 116),(R u65 Z118 65)⟩,⟨Z617,Z3351,Z617,Z617⟩,⟨Z1181,(R (R (R Z6557 u34 34) u98 98) u122 122),Z1181,Z1181⟩,⟨Z1818,(R Z7181 u105 105),Z1818,Z1818⟩⟩,⟨⟨(R u1 Z200 1),(R u112 Z2430 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z3503,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u89 Z1335 89),(R (R Z6840 u34 34) u98 98),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z1958,(R (R (R Z7360 u34 34) u98 98) u123 123),Z1958,Z1958⟩⟩,⟨⟨Z333,Z2734,Z333,Z333⟩,⟨Z997,Z3668,Z997,Z997⟩,⟨(R u96 Z1451 96),(R (R Z6891 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2064 112),(R (R (R Z7530 u34 34) u98 98) u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2233,(R (R (R Z7741 u34 34) u98 98) u105 105),(R u1 Z90 1)⟩,⟨Z515,Z3235,Z515,Z515⟩,⟨Z1122,Z3875,Z1122,Z1122⟩,⟨(R u96 Z1643 96),(R (R Z7097 u34 34) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z2346 u77 77) u105 105) u125 125),(R (R (R Z7760 u34 34) u98 98) u122 122),(R u65 Z128 65)⟩,⟨Z644,Z3417,Z644,Z644⟩,⟨Z1192,(R (R Z6721 u34 34) u98 98),Z1192,Z1192⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z7249 u34 34) u98 98),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩⟩,⟨⟨(R u1 Z211 1),(R u112 Z2473 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z3521,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1350,(R (R Z6844 u34 34) u98 98),Z1350,Z1350⟩,⟨Z1977,(R (R (R Z7424 u34 34) u77 77) u98 98),Z1977,Z1977⟩⟩,⟨⟨Z380,(R (R Z2785 u114 114) u117 117),Z380,Z380⟩,⟨Z1018,Z3703,Z1018,Z1018⟩,⟨Z1486,(R (R (R Z6936 u34 34) u77 77) u98 98),Z1486,Z1486⟩,⟨(R u112 Z2071 112),(R (R Z7593 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u112 Z2269 112),(R (R (R Z7746 u34 34) u98 98) u123 123),(R u1 Z100 1)⟩,⟨(R Z559 u73 73),(R u112 (R u96 Z3310 96) 112),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1139,Z5467,Z1139,Z1139⟩,⟨(R u96 Z1658 96),(R (R (R Z7131 u34 34) u98 98) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩⟩,⟨⟨Z162,(R u112 Z2378 112),(R (R (R (R Z7766 u34 34) u98 98) u122 122) u123 123),Z162⟩,⟨(R Z719 u77 77),Z3445,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1236 96),(R (R Z6769 u34 34) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R (R Z7254 u34 34) u98 98) u122 122),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩⟩,⟨⟨(R u65 Z227 65),(R u112 Z2481 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z959 u17 17) u51 51),Z3528,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1394,(R Z6853 u122 122),Z1394,Z1394⟩,⟨Z2015,(R (R (R (R Z7447 u34 34) u77 77) u98 98) u116 116),Z2015,Z2015⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z2834 u115 115) u117 117),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1041 u116 116),Z3763,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u32 Z1521 32),(R (R Z6972 u34 34) u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R (R Z7645 u34 34) u98 98) u105 105),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z2187 u98 98) u105 105) u122 122),(R (R (R Z7651 u34 34) u98 98) u125 125),(R u65 Z24 65)⟩,⟨Z477,(R (R Z3023 u51 51) u57 57),Z477,Z477⟩,⟨(R (R Z1090 u81 81) u117 117),Z3854,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u96 Z1559 96),(R (R Z6997 u34 34) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩⟩,⟨⟨(R u65 Z115 65),(R u112 Z2286 112),(R (R (R (R Z7752 u34 34) u98 98) u105 105) u123 123),(R u65 Z115 65)⟩,⟨Z594,Z3326,Z594,Z594⟩,⟨Z1161,Z5768,Z1161,Z1161⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z7158 u116 116),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩⟩,⟨⟨Z194,(R u48 Z2411 48),Z194,Z194⟩,⟨(R u48 (R u32 Z787 32) 48),Z3498,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u121 (R u89 Z1287 89) 121),(R (R Z6819 u34 34) u98 98),(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨Z1924,(R (R (R Z7355 u34 34) u98 98) u105 105),Z1924,Z1924⟩⟩,⟨⟨(R Z294 u66 66),(R u50 (R u49 Z2527 49) 50),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z986 u81 81) u115 115),Z3645,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1440 96),(R (R Z6881 u122 122) u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2028,(R (R (R Z7524 u34 34) u98 98) u105 105),Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2205,(R (R Z7737 u34 34) u98 98),(R u1 Z40 1)⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z3207 u122 122) u125 125),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1103,Z3868,Z1103,Z1103⟩,⟨(R u96 Z1603 96),(R (R Z7058 u34 34) u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩,⟨⟨(R u65 Z125 65),Z2314,(R (R (R (R Z7756 u34 34) u98 98) u116 116) u122 122),(R u65 Z125 65)⟩,⟨Z639,Z3357,Z639,Z639⟩,⟨Z1185,(R (R (R Z6558 u34 34) u98 98) u122 122),Z1185,Z1185⟩,⟨Z1828,(R (R (R Z7192 u34 34) u77 77) u98 98),Z1828,Z1828⟩⟩,⟨⟨(R u1 Z201 1),(R u112 Z2432 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z3505,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u89 Z1338 89),(R (R (R Z6841 u34 34) u98 98) u105 105),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z1959,(R (R (R Z7361 u34 34) u98 98) u125 125),Z1959,Z1959⟩⟩,⟨⟨Z348,Z2776,Z348,Z348⟩,⟨Z999,Z3670,Z999,Z999⟩,⟨(R u96 Z1456 96),(R (R Z6907 u34 34) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2065 112),(R (R Z7568 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z2238 u105 105) u123 123),(R (R (R Z7742 u34 34) u98 98) u116 116),(R u1 Z91 1)⟩,⟨Z534,(R u48 (R u32 Z3274 32) 48),Z534,Z534⟩,⟨Z1126,Z3885,Z1126,Z1126⟩,⟨(R u96 Z1644 96),(R (R Z7108 u34 34) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z2347 u77 77) u105 105) u125 125),(R (R (R Z7761 u34 34) u98 98) u123 123),(R u65 Z129 65)⟩,⟨Z671,Z3424,Z671,Z671⟩,⟨(R u32 Z1221 32),(R (R Z6738 u34 34) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1871,(R (R (R Z7250 u34 34) u98 98) u105 105),Z1871,Z1871⟩⟩,⟨⟨(R u1 Z212 1),(R u112 Z2474 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z3522,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1359 u122 122),(R (R (R Z6845 u34 34) u98 98) u122 122),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z1989,(R (R (R Z7444 u34 34) u77 77) u98 98),Z1989,Z1989⟩⟩,⟨⟨Z404,Z2787,Z404,Z404⟩,⟨Z1027,Z3704,Z1027,Z1027⟩,⟨(R u89 Z1497 89),(R Z6938 u77 77),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2073 112),(R (R (R Z7594 u34 34) u98 98) u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u112 Z2273 112),(R (R (R Z7747 u34 34) u98 98) u125 125),(R u1 Z101 1)⟩,⟨(R Z564 u73 73),Z3319,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1140,Z5545,Z1140,Z1140⟩,⟨Z1783,(R (R Z7133 u34 34) u98 98),Z1783,Z1783⟩⟩,⟨⟨Z164,(R u112 Z2385 112),(R (R (R (R Z7767 u34 34) u98 98) u122 122) u125 125),Z164⟩,⟨(R Z720 u77 77),Z3446,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1238 96),Z6770,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1919 u97 97),(R (R (R Z7256 u34 34) u98 98) u125 125),(R Z1919 u97 97),(R Z1919 u97 97)⟩⟩,⟨⟨(R u65 Z233 65),(R u112 Z2487 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z960 u17 17) u51 51),Z3613,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u89 Z1397 89),(R Z6860 u122 122),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2016,(R (R (R Z7449 u34 34) u77 77) u98 98),Z2016,Z2016⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2839 u115 115) u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1044,Z3783,Z1044,Z1044⟩,⟨(R u96 Z1547 96),(R (R Z6992 u34 34) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R (R Z7646 u34 34) u98 98) u116 116),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10109 ok10109)
