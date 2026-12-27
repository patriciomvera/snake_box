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
private def s42638 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3383707) (lf 1044912087149379596) (lf 2113540)) (node (lf 22542605918217) (lf 6862900447727854010392) (lf 22542605918217) (lf 22542605918217)) (node (lf 179225630408775) (lf 8855364991469339918380) (lf 179225630408775) (lf 179225630408775)) (node (lf 761937) (lf 1125988427461771284) (lf 761937) (lf 761937))) (node (node (lf 43433863667727) (lf 3457325) (lf 9224416953340374351892) (lf 43433863667727)) (node (lf 8707709976289488486540) (lf 6862963500321660567580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 7896107283534492270646) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052579048063144) (lf 765703206922960934) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10671562903) (lf 3309933) (lf 130852890460196) (lf 10671562903)) (node (lf 846777897163456660) (lf 6715425577628246376478) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1744981) (lf 1080981566769725526) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991730552880) (lf 1157554859894734918) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 8117414157133615939724) (lf 6715326490739862650896) (lf 135253487173706) (lf 8117414157133615939724)) (node (lf 8389107741) (lf 9150404808059149271080) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 1157533965281181708) (lf 67626072694811) (lf 67626072694811)) (node (lf 8523833435) (lf 6051198663690790535176) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1630375) (lf 3522833) (lf 115458251046926) (lf 1630375)) (node (lf 6789194545579406164104) (lf 7895981166252251250712) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259986953) (lf 7600869301964008489006) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105561) (lf 1157552657650221078) (lf 2105561) (lf 2105561))) (node (node (lf 26939175854093) (lf 3506497) (lf 130851950936086) (lf 26939175854093)) (node (lf 97318524510375) (lf 7379535384781250838556) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858267791) (lf 9150666024534118629430) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 141298385190950) (lf 1941613) (lf 1941613))) (node (node (lf 84626873552489231146975240) (lf 3252619) (lf 11141021734) (lf 84626873552489231146975240)) (node (lf 1107989974220062870) (lf 7822257243650597011486) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426781003847) (lf 141303753916449) (lf 65426781003847) (lf 65426781003847)) (node (lf 1007699) (lf 141300801110090) (lf 1007699) (lf 1007699))) (node (node (lf 86441664369572614550765582) (lf 6715389541134645952528) (lf 137454792163436) (lf 86441664369572614550765582)) (node (lf 4228309023) (lf 8855392010868080934952) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 725162012908371982) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727731888189) (lf 7748380183268449107976) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 11342651529) (lf 3375389) (lf 1107963581578510350) (lf 11342651529)) (node (lf 1053944579064430763) (lf 7896125281440327368728) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 50033081294923) (lf 9150485876150976970798) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 10805788698) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697043081) (lf 3293515) (lf 8781388854094412939290) (lf 114908697043081)) (node (lf 8781505959233624260750) (lf 8043744272225569259548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 981886981804605498) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091597) (lf 1157555957527330858) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 50031738724379) (lf 3359103) (lf 129753781469226) (lf 50031738724379)) (node (lf 16711622837) (lf 9150512888952648220702) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 1157533965012746248) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800631) (lf 1071984265468428392) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319071) (lf 7379517363785671557136) (lf 1126010965705261130) (lf 1319071)) (node (lf 466993) (lf 783720901618548780) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 909815644944941070) (lf 8389369885) (lf 8389369885)) (node (lf 69827243663455) (lf 8707809033486695284744) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 9887797112474236461060) (lf 3326245) (lf 8560054943508725055508) (lf 9887797112474236461060)) (node (lf 97318390292621) (lf 6862900449926877265948) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249052440094493458444) (lf 9150666020136072118318) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621361844068098088) (lf 747687708901818404) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 117110136316053) (lf 3539291) (lf 8781596019677272358938) (lf 117110136316053)) (node (lf 16174686381) (lf 6862963501421172195358) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 9298086866831360507980) (lf 14027432137) (lf 14027432137)) (node (lf 1648386740299874350) (lf 17248878696) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 33537051025429) (lf 6198808649475800924176) (lf 1071950177588068394) (lf 33537051025429)) (node (lf 138001260044443) (lf 7379472340983537303592) (lf 138001260044443) (lf 138001260044443)) (node (lf 5973286937) (lf 725157614727577612) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445145505848) (lf 1157560360137310318) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 125356406571173) (lf 9150512881256066826256) (lf 125356406571173) (lf 125356406571173)) (node (lf 1450145) (lf 7527109346167288709164) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 1157507577538592788) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 7305658327697637818380) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1409392645) (lf 3326217) (lf 8781316789903305113614) (lf 1409392645)) (node (lf 89464347826477860678582280) (lf 8043492068447412797464) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127007486189767) (lf 9298113870836938735660) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056849) (lf 1157516373765963798) (lf 1056849) (lf 1056849))) (node (node (lf 11745239183) (lf 3391797) (lf 8707601875600417259542) (lf 11745239183)) (node (lf 26941189349391) (lf 9297933718055750565916) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104534087) (lf 918834387998048310) (lf 52232104534087) (lf 52232104534087)) (node (lf 9150666052578913616040) (lf 891803996489564198) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429659287) (lf 3285391) (lf 9076707901557701165092) (lf 14429659287)) (node (lf 34638307581975) (lf 8043591150937750011934) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262711230484) (lf 9298239996915272777818) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 132507192074449) (lf 141300532674630) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 34636696870935) (lf 7600770206279531741200) (lf 130855977467986) (lf 34636696870935)) (node (lf 16980091067) (lf 8855274917277769089064) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 1157540562351046668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067163867) (lf 8559955857719852957704) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 22541129293829) (lf 3277079) (lf 9530408974) (lf 22541129293829)) (node (lf 8560118009301034123400) (lf 6715425574329711493144) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12101532535098593320968) (lf 9150404811357684154414) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 9445732885817342951584) (lf 1157555956185153558) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 26939175837705) (lf 3211591) (lf 8560199059796312801302) (lf 26939175837705)) (node (lf 105015105904807) (lf 8855274910680699322396) (lf 105015105904807) (lf 105015105904807)) (node (lf 113813078204559) (lf 8043681238323460374586) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792233005) (lf 11409825834) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84628054252200188107194376) (lf 3449251) (lf 8781541983078813581350) (lf 84628054252200188107194376)) (node (lf 3825639465) (lf 9297996769550045495326) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 1157503178686709768) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566517) (lf 1157562556744679498) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014032031887) (lf 7600833256674315042832) (lf 16509747316) (lf 105014032031887)) (node (lf 12819325111) (lf 9150566937645734903848) (lf 12819325111) (lf 12819325111)) (node (lf 8191345281055680184474) (lf 738678859104550926) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 9224137723566407106568) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 110511187435657) (lf 3490077) (lf 84672327663636) (lf 110511187435657)) (node (lf 1417261) (lf 8043744270026546003992) (lf 1417261) (lf 1417261)) (node (lf 181425459019851) (lf 7896134300734210031662) (lf 181425459019851) (lf 181425459019851)) (node (lf 16040911047) (lf 909815645750247450) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638256168252833928) (lf 3490125) (lf 108861986488346) (lf 7674638256168252833928)) (node (lf 3288703017) (lf 981870489130188828) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 1116994970625966138) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 1157560355573907498) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1270064576834273307) (lf 3473791) (lf 137450362978346) (lf 1270064576834273307)) (node (lf 9150418326558640242840) (lf 8855401012569777553438) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8191327264458147414166) (lf 1157540562082611208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775308983) (lf 1157560359734657128) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351717) (lf 819734305474789392) (lf 1062964968565866578) (lf 1351717)) (node (lf 1564861) (lf 7527082324569524437036) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 1157552657113350158) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186634616894) (lf 78074720927756) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 112710479126669) (lf 3260711) (lf 115458653700116) (lf 112710479126669)) (node (lf 103915460059277) (lf 7822131141761518780444) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323595) (lf 1135002772065714222) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404873) (lf 17248321572) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 116560313385109) (lf 3440993) (lf 1125984577426194458) (lf 116560313385109)) (node (lf 1482805) (lf 8043555122140730982430) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 9150548944137946316878) (lf 14027399313) (lf 14027399313)) (node (lf 132507191861423) (lf 17248927854) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 85835946946058649289785356) (lf 6715317483540607893520) (lf 115462009143366) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 7379481348182792060968) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885015) (lf 725162012774154252) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315186392) (lf 141303753916532) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 161631833489447) (lf 1134986279391297552) (lf 161631833489447) (lf 161631833489447)) (node (lf 14295867593) (lf 8855274919476792344620) (lf 14295867593) (lf 14295867593)) (node (lf 6375989279) (lf 747686058761961492) (lf 6375989279) (lf 6375989279)) (node (lf 3252619) (lf 7748398199865981878284) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1237129) (lf 3211535) (lf 90169483231246) (lf 1237129)) (node (lf 128104447402149) (lf 6715371531134182948888) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503794375) (lf 963864886713696300) (lf 15503794375) (lf 15503794375)) (node (lf 1827025) (lf 17248206870) (lf 1827025) (lf 1827025))) (node (node (lf 113811198713999) (lf 3473723) (lf 93468555034646) (lf 113811198713999)) (node (lf 25841409253391) (lf 7600842270470639566876) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 927841587252805686) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726059) (lf 1157540564095877158) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782210711) (lf 3408241) (lf 8707628905994274553894) (lf 118209782210711)) (node (lf 135802102669479) (lf 7896026205547059920926) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785941) (lf 1117024657439916144) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445818464107209818288) (lf 1157562556476244038) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 52231030431771) (lf 6346436645261274316816) (lf 129757942218856) (lf 52231030431771)) (node (lf 12684992669) (lf 7896107275837910876200) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 1157555955514064908) (lf 138003542139083) (lf 138003542139083)) (node (lf 138555311341754) (lf 84671522357256) (lf 138555311341754) (lf 138555311341754)))) (node (node (node (lf 40133852274697) (lf 3408153) (lf 909805197839646734) (lf 40133852274697)) (node (lf 163830319906859) (lf 7600878297068635340824) (lf 163830319906859) (lf 163830319906859)) (node (lf 13490512009) (lf 7600896323561772761134) (lf 13490512009) (lf 13490512009)) (node (lf 15705358564) (lf 1157560354231730198) (lf 15705358564) (lf 15705358564))) (node (node (lf 82209907356971112272592904) (lf 3408201) (lf 9076743922658138800150) (lf 82209907356971112272592904)) (node (lf 131404458746027) (lf 7527172387765978988572) (lf 131404458746027) (lf 131404458746027)) (node (lf 131406606491847) (lf 8855355991966666555450) (lf 131406606491847) (lf 131406606491847)) (node (lf 1639378441399271468) (lf 1157533967294447658) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 945847188998209574) (lf 6789122479188201341064)) (node (lf 8120639529) (lf 8043681222930297585694) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 1157507576733286408) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305913909) (lf 1157555960211685458) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8191210140627843104918) (lf 9150359758868735950864) (lf 1062958371496099910) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 9298275998224501112872) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 765700456868823054) (lf 6241869909) (lf 6241869909)) (node (lf 139104127525053) (lf 127552476479496) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1155085) (lf 3440927) (lf 8781388850795878055956) (lf 1155085)) (node (lf 59926403964941) (lf 981868290106933272) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053962173398221003) (lf 9298086850338686091310) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15503777959) (lf 1157554856941944858) (lf 15503777959) (lf 15503777959))) (node (node (lf 29138736029701) (lf 3342675) (lf 129752707727386) (lf 29138736029701)) (node (lf 7583703081) (lf 6715371534432717832222) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 8855401035659521736776) (lf 5436448785) (lf 5436448785)) (node (lf 9298226494919463764140) (lf 17248600134) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 120409073901723) (lf 5829855753602429288464) (lf 8560235099588448108586) (lf 120409073901723)) (node (lf 11585104751533025091626) (lf 9150566932148176764958) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 5973401685) (lf 1071945231127920648) (lf 5973401685) (lf 5973401685)) (node (lf 136356019486902) (lf 1157555961956515948) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1315079681179164676) (lf 8043681215233716191248) (lf 1108013059601760360) (lf 1315079681179164676)) (node (lf 2105535) (lf 8043591158634331406380) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 1157555955648282638) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 9224038646573628030988) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112160656195725) (lf 3506473) (lf 9933062164) (lf 112160656195725)) (node (lf 130304007577741) (lf 9150296715071022415900) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980237) (lf 8855364995867386429492) (lf 13758980237) (lf 13758980237)) (node (lf 132506789388457) (lf 1157552658589745188) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 30238650343447) (lf 3539297) (lf 93469494558756) (lf 30238650343447)) (node (lf 93091568025198314593222676) (lf 6862972508620426952734) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107619411) (lf 9150666037728258162766) (lf 6107619411) (lf 6107619411)) (node (lf 8855513644349823500462) (lf 17248993398) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86322065875085) (lf 7600761199080276983824) (lf 13288505414) (lf 86322065875085)) (node (lf 4094124077) (lf 9150368779262130241576) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 1157515273583230988) (lf 14564368537) (lf 14564368537)) (node (lf 1153058409375531192) (lf 1157562559697469558) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12282306727) (lf 6862891440528599253016) (lf 12282306727) (lf 12282306727)) (node (lf 125358554317000) (lf 7527172396562072010796) (lf 125358554317000) (lf 125358554317000)) (node (lf 14967070879) (lf 891801246838079508) (lf 14967070879) (lf 14967070879)) (node (lf 3318163) (lf 127552744914956) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1368207) (lf 3408145) (lf 8781415869095107444750) (lf 1368207)) (node (lf 128104984289445) (lf 8855193843688383250456) (lf 128104984289445) (lf 128104984289445)) (node (lf 1035945575865450695) (lf 1080958477025542188) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1810641) (lf 945844442500841494) (lf 1810641) (lf 1810641))) (node (node (lf 113811198828687) (lf 3375425) (lf 108861718052886) (lf 113811198828687)) (node (lf 61026049810447) (lf 6863008536317934354460) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 9150548930943806783542) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250187) (lf 1157554857747251238) (lf 16846250187) (lf 16846250187))) (node (node (lf 13745439023113) (lf 3506545) (lf 115459861659686) (lf 13745439023113)) (node (lf 1107989974287311014) (lf 819742002056183838) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 990910679573217428) (lf 88520753422358) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1007733) (lf 1157552661139882058) (lf 1007733) (lf 1007733))) (node (node (lf 86440483642843358226989070) (lf 7600815242275805528080) (lf 137454523727976) (lf 86440483642843358226989070)) (node (lf 4228341807) (lf 7896134297435675148328) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 1125988426924900364) (lf 122610245066907) (lf 122610245066907)) (node (lf 138004414546106) (lf 7748371176069194350600) (lf 138004414546106) (lf 138004414546106)))) (node (node (node (lf 9740205152083657170948) (lf 3522841) (lf 945833994858676238) (lf 9740205152083657170948)) (node (lf 129204361732267) (lf 819738703521300504) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564270217) (lf 9297996778346138517550) (lf 14564270217) (lf 14564270217)) (node (lf 1941733) (lf 1157515274522755098) (lf 1941733) (lf 1941733))) (node (node (lf 79724190736521) (lf 3539273) (lf 90170288537626) (lf 79724190736521)) (node (lf 8781505959783715651750) (lf 8043699236229295472668) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191291231262545068174) (lf 8043735281518988918842) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639725) (lf 1044928582843695146) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7969822190145161560200) (lf 3416479) (lf 108863060230186) (lf 7969822190145161560200)) (node (lf 12416639129) (lf 8043699237328807100446) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 1157516372826439688) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827109511255) (lf 1157560358258262098) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270367) (lf 7527055287578597376016) (lf 1044946172009840714) (lf 270367)) (node (lf 516153) (lf 7527055302971760164908) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 9530515470) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 135249057988616) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 42334217707533) (lf 3178789) (lf 7305658332095684329492) (lf 42334217707533)) (node (lf 90671650296583557193433100) (lf 6346391615862070296604) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128657491869899) (lf 963865986225324078) (lf 128657491869899) (lf 128657491869899)) (node (lf 66528037642281) (lf 141297579884570) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10182981059645284720644) (lf 3424599) (lf 137449289236506) (lf 10182981059645284720644)) (node (lf 11879702673) (lf 7895963155152276619294) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 1080973870188331080) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574767) (lf 17248632906) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119859250954395) (lf 7600743184681767469072) (lf 9076743933653255077930) (lf 119859250954395)) (node (lf 138001394393243) (lf 1080950780444147742) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385289) (lf 1107974028146950152) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 1126029660020228204) (lf 2039929) (lf 2039929))) (node (node (lf 98967590600869) (lf 9150503874056812068880) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105533) (lf 810742499382820908) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 1157560353694859278) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 84671790792716) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1171471) (lf 3244331) (lf 945837293393559572) (lf 1171471)) (node (lf 130304812884109) (lf 6862945485923151052828) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432077) (lf 8043618185729653817398) (lf 14027432077) (lf 14027432077)) (node (lf 136905372803241) (lf 1107975679092113444) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1252030385236410391) (lf 3309929) (lf 111061680865316) (lf 1252030385236410391)) (node (lf 103366442524836) (lf 8043564129339985739806) (lf 103366442524836) (lf 103366442524836)) (node (lf 119861130461395) (lf 1135020364251758670) (lf 119861130461395) (lf 119861130461395)) (node (lf 1974385) (lf 1157536168196784198) (lf 1974385) (lf 1974385))) (node (node (lf 103914386137229) (lf 702640715162943504) (lf 127556905664586) (lf 103914386137229)) (node (lf 4094074909) (lf 7379517376979811090472) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 1157518572118163468) (lf 1794139) (lf 1794139)) (node (lf 69827377979451) (lf 7453124191697502322696) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1035927981531660455) (lf 8855139800492854706200) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15302557900) (lf 9150485875051465343020) (lf 15302557900) (lf 15302557900)) (node (lf 778333) (lf 1071945231933227028) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 135249326424076) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 872488965) (lf 3178761) (lf 1107962482066882572) (lf 872488965)) (node (lf 57727112241189) (lf 7379409281792660979736) (lf 57727112241189) (lf 57727112241189)) (node (lf 179226167279687) (lf 9298086849239174463532) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056861) (lf 738678859641421846) (lf 1056861) (lf 1056861))) (node (node (lf 1216014783430656015) (lf 3506477) (lf 8707556839604143472662) (lf 1216014783430656015)) (node (lf 8707709974640019669132) (lf 7379472334386467536924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 8855337975369133785142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 1157518573862993958) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 100615985504407) (lf 3342701) (lf 11006804004) (lf 100615985504407)) (node (lf 1499191) (lf 6862999530218191224862) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 9298276023513268551766) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279994892218925104) (lf 1071965573770756166) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 8117414157133615890572) (lf 6862900443329807499280) (lf 137452510462026) (lf 8117414157133615890572)) (node (lf 12685107381) (lf 819747499614322728) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 909815644810723340) (lf 67626072629275) (lf 67626072629275)) (node (lf 8523833403) (lf 6124985639985762959368) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 891803995751956616) (lf 3178773) (lf 127552879132686) (lf 891803995751956616)) (node (lf 8560118009301034123428) (lf 7600842268271616311320) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12101532535098593321030) (lf 6863008546213539004462) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1777825) (lf 1062938032812687382) (lf 1777825) (lf 1777825))) (node (node (lf 44531361898509) (lf 3522881) (lf 10067279894) (lf 44531361898509)) (node (lf 97318524510351) (lf 7527109337371195686940) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 1080963974583681078) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930637) (lf 1157560355305472038) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84628054144109948558278664) (lf 3375481) (lf 135251071254566) (lf 84628054144109948558278664)) (node (lf 3825655849) (lf 8043618172535514284062) (lf 3825655849) (lf 3825655849)) (node (lf 47834326425623) (lf 725156514947497992) (lf 47834326425623) (lf 47834326425623)) (node (lf 1666398940256174162) (lf 1107996569813041226) (lf 1666398940256174162) (lf 1666398940256174162))) (node (node (lf 87421577519247) (lf 6862963493724590800912) (lf 15972860014) (lf 87421577519247)) (node (lf 4228243487) (lf 8855401018067335692328) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855771) (lf 1157507577135939598) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 93467615510536) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13490135177) (lf 3391773) (lf 82473304375316) (lf 13490135177)) (node (lf 128654538801323) (lf 7896134288639582126104) (lf 128654538801323) (lf 128654538801323)) (node (lf 1486237360290627659) (lf 900815591442022446) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15638257863) (lf 17248239642) (lf 15638257863) (lf 15638257863))) (node (node (lf 6493974569610265067656) (lf 3342667) (lf 91269800181786) (lf 6493974569610265067656)) (node (lf 3288719401) (lf 8855419025868775440412) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 9150666026733141884986) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 93469293838378) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50031738740763) (lf 3383707) (lf 130853293113386) (lf 50031738740763)) (node (lf 12416524441) (lf 927828393113272350) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068439) (lf 909815644542287880) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 1157555961688080488) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319069) (lf 7527091316375616405520) (lf 9224480033421971603530) (lf 1319069)) (node (lf 1056825) (lf 6715425585324827770924) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 1157536164438687758) (lf 14832853205) (lf 14832853205)) (node (lf 69827243663423) (lf 945830696323792904) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 9887797121270329483268) (lf 3162407) (lf 9224137730163476873236) (lf 9887797121270329483268)) (node (lf 103915460059301) (lf 7379409283991684235292) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 9298239972726016966702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621357445551554600) (lf 1157516374705487908) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 117110136348821) (lf 3318163) (lf 945840591928442906) (lf 117110136348821)) (node (lf 11879653521) (lf 7527046288075924013086) (lf 11879653521) (lf 11879653521)) (node (lf 16174948557) (lf 1117004866230616140) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090831) (lf 15839010924) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 51129237069845) (lf 6346382602065745772560) (lf 9224443987032766529578) (lf 51129237069845)) (node (lf 855787295844155546) (lf 9150359772062875484200) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120901657) (lf 1157503178955145228) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955257345633878072) (lf 1126030759531855982) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1368103) (lf 927820696531877904) (lf 1368103) (lf 1368103)) (node (lf 2105521) (lf 7600896322462261133356) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 725164212334313492) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 747674511742386188) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 2483134469) (lf 3178765) (lf 82472901722126) (lf 2483134469)) (node (lf 89464347826477860678565896) (lf 8855148807692109463576) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13893181639) (lf 8855401020266358947884) (lf 13893181639) (lf 13893181639)) (node (lf 106390194915959185433296928) (lf 765700457405693974) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 13892722831) (lf 3424565) (lf 8781388851895389683734) (lf 13892722831)) (node (lf 61026184060971) (lf 774704906270769180) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028197556295) (lf 7896134305132256542774) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 1157533967026012198) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782161559) (lf 3309935) (lf 945846089486581796) (lf 118209782161559)) (node (lf 65425170161687) (lf 6863008537417445982238) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564368595) (lf 1080983765792981082) (lf 14564368595) (lf 14564368595)) (node (lf 132507191877809) (lf 1107994370789785670) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52228882915351) (lf 7895918111459421437968) (lf 14093811794) (lf 52228882915351)) (node (lf 12685058221) (lf 9150422822457658785832) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 1157552656979132428) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067032763) (lf 82472499068936) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 40133315338245) (lf 3293463) (lf 135249460641806) (lf 40133315338245)) (node (lf 8560118009301034107016) (lf 7600869289869380583448) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027399367) (lf 819750798149206062) (lf 14027399367) (lf 14027399367)) (node (lf 1892581) (lf 88520753315862) (lf 1892581) (lf 1892581))) (node (node (lf 44531361882121) (lf 3227975) (lf 8707773012386257649686) (lf 44531361882121)) (node (lf 96218744414351) (lf 9150422815860589019164) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491851) (lf 8855337977568157040698) (lf 131406606491851) (lf 131406606491851)) (node (lf 1639378441600868428) (lf 11409563690) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 84122774184073) (lf 3473785) (lf 9076689888258703278118) (lf 84122774184073)) (node (lf 3825639449) (lf 837756400565698590) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151174) (lf 725160912994074632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 1157552661676752978) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218076303) (lf 7895981161854204739600) (lf 16778215540) (lf 122606218076303)) (node (lf 12819325103) (lf 9150666016837537234984) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 1157515273717448718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 108860778528776) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 110512261177481) (lf 3522845) (lf 6125057704176870785044) (lf 110512261177481)) (node (lf 33538124898341) (lf 8855401009271242670104) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416455883) (lf 8043708253324154880046) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 1157536165243994138) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 3539277) (lf 111061009776666) (lf 1220629)) (node (lf 3288702993) (lf 1080949680932519964) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 8855365006862502707272) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167084) (lf 1125993376136511530) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1270064576834289691) (lf 3506559) (lf 8781541985277836836906) (lf 1270064576834289691)) (node (lf 1531963) (lf 9150548917749667250206) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1044923633363648520) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805189939383) (lf 1126027460996972648) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 24741763391493) (lf 8043618164838932889616) (lf 9076861049233799479378) (lf 24741763391493)) (node (lf 1564857) (lf 7600869300864496861228) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 1062938032275816462) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186097745982) (lf 7453124193896525578252) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 112711552868493) (lf 3309863) (lf 127553281785876) (lf 112711552868493)) (node (lf 130303739125901) (lf 7895918118056491204636) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 7896026217641687826484) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608430249) (lf 1157533966891794468) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 116560313417877) (lf 3473761) (lf 91270471270436) (lf 116560313417877)) (node (lf 33538661720085) (lf 9297933719155262193694) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948497) (lf 9298122896727891165262) (lf 16174948497) (lf 16174948497)) (node (lf 131407143362735) (lf 1319028) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 85837127663781805736280084) (lf 6862891436130552741904) (lf 127556637229126) (lf 85837127663781805736280084)) (node (lf 1126003273486385306) (lf 7600842277067709333544) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14564384921) (lf 1157507577001721868) (lf 14564384921) (lf 14564384921)) (node (lf 1153058410315186360) (lf 137449758998644) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 161631833538599) (lf 5829873772398985314328) (lf 161631833538599) (lf 161631833538599)) (node (lf 15369609417) (lf 9150422824656682041388) (lf 15369609417) (lf 15369609417)) (node (lf 8523603999) (lf 1157516373631746068) (lf 8523603999) (lf 8523603999)) (node (lf 3260675) (lf 108861046964236) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1368201) (lf 3244303) (lf 91268994875406) (lf 1368201)) (node (lf 128105521160359) (lf 7379454317788934766616) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023109831) (lf 8855419034664868462636) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105567) (lf 1157533965952270358) (lf 2105567) (lf 2105567))) (node (node (lf 11745353871) (lf 3506491) (lf 7748398205363540017174) (lf 11745353871)) (node (lf 61026049810471) (lf 8043564128240474112028) (lf 61026049810471) (lf 61026049810471)) (node (lf 61029271330887) (lf 954863185017077814) (lf 61029271330887) (lf 61029271330887)) (node (lf 16846282987) (lf 1044926383820439590) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429905047) (lf 3441009) (lf 8781415882289246978086) (lf 14429905047)) (node (lf 135802505322663) (lf 8043600158137004769310) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916693) (lf 1135039055949430896) (lf 14295916693) (lf 14295916693)) (node (lf 9445818464106941382832) (lf 945866983227408458) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 34636696838159) (lf 6715371526736136437776) (lf 130857453863016) (lf 34636696838159)) (node (lf 16980091053) (lf 8043681228427855724584) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139035) (lf 88520082227212) (lf 138003542139035) (lf 138003542139035)) (node (lf 138555311210682) (lf 7748326140072920563720) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 40134926016521) (lf 3424537) (lf 9076707889463073259534) (lf 40134926016521)) (node (lf 163831125213227) (lf 7896026202248525037592) (lf 163831125213227) (lf 163831125213227)) (node (lf 15638077641) (lf 8043618181331607306286) (lf 15638077641) (lf 15638077641)) (node (lf 15906709733) (lf 1125988427595989014) (lf 15906709733) (lf 15906709733))) (node (node (lf 82209907429036952849072140) (lf 3424585) (lf 1062931983217033238) (lf 82209907429036952849072140)) (node (lf 131403384971407) (lf 7600959364060951412764) (lf 131403384971407) (lf 131403384971407)) (node (lf 122609439662223) (lf 8043708259921224646714) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091627) (lf 909820594022334506) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7969714099905612644488) (lf 3219847) (lf 9076743931454231822374) (lf 7969714099905612644488)) (node (lf 8120639513) (lf 9150485867354883948574) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415315) (lf 738678858701897736) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 115459526393938) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191210140627843104910) (lf 774698309201002512) (lf 945866980207509578) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 1116985075021316136) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 1157518572252381198) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606910172) (lf 129751499767816) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 15944059559941) (lf 3473695) (lf 9224110708565712601108) (lf 15944059559941)) (node (lf 59926672416805) (lf 1080947481909264408) (lf 59926672416805) (lf 59926672416805)) (node (lf 119860593524939) (lf 927837189206294574) (lf 119860593524939) (lf 119860593524939)) (node (lf 9076870068535266164902) (lf 1071945232335880218) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 3391829) (lf 130852219371546) (lf 46732801155093)) (node (lf 7583703057) (lf 6862945487022662680606) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 9150548940839411433544) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007367613317292) (lf 13556596769) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 102265185861787) (lf 6346364587667236257808) (lf 8707809052178392956970) (lf 102265185861787)) (node (lf 11585104751533025091610) (lf 9298140884738121613342) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401673) (lf 1157555955245629448) (lf 5973401673) (lf 5973401673)) (node (lf 1117028512710705334) (lf 141303082811500) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1315079681447600132) (lf 9150485859658302554128) (lf 1108015258625015916) (lf 1315079681447600132)) (node (lf 1548473) (lf 8855247897879028072492) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 88520216444942) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 82472767504396) (lf 1056893) (lf 1056893)))) (node (node (node (lf 112161729937549) (lf 3522857) (lf 135249863294996) (lf 112161729937549)) (node (lf 103915460010125) (lf 9297870667660967264284) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 1080962875072053300) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835899561) (lf 1157554857613033508) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 47830836387863) (lf 3178857) (lf 7748398213060121411620) (lf 47830836387863)) (node (lf 101716973625493) (lf 7379481342685233922078) (lf 101716973625493) (lf 101716973625493)) (node (lf 1522266157846528083) (lf 9298239990318203011150) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1080995317913600174) (lf 16778535034) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 121506572230805) (lf 7895909104260166680592) (lf 135253218738246) (lf 121506572230805)) (node (lf 4094124061) (lf 783718702595293224) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 747686058225090572) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 76974940848136) (lf 2056315) (lf 2056315))) (node (node (lf 15503532199) (lf 7526974227183351070744) (lf 15503532199) (lf 15503532199)) (node (lf 14228750536) (lf 7896107278036934131756) (lf 14228750536) (lf 14228750536)) (node (lf 14967038159) (lf 1157533965818052628) (lf 14967038159) (lf 14967038159)) (node (lf 3326211) (lf 129751768203276) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1630351) (lf 3440913) (lf 9224137726864941989902) (lf 1630351)) (node (lf 101716168319113) (lf 6641602569237720039448) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 9298276000423524368428) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 945838393777602582) (lf 2105565) (lf 2105565))) (node (node (lf 927837191354318991) (lf 3408193) (lf 111060741341206) (lf 927837191354318991)) (node (lf 34637770711055) (lf 7896026204447548293148) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 9298122883533751631926) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250155) (lf 1071947981584711718) (lf 16846250155) (lf 16846250155))) (node (node (lf 31337759301653) (lf 3539313) (lf 127554489745446) (lf 31337759301653)) (node (lf 1107989974287310998) (lf 7379535385880762466334) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1761367) (lf 91270270689318) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 1071967772794011722) (lf 958547) (lf 958547))) (node (node (lf 86441664234464075638292494) (lf 7895963147455695224848) (lf 130857722298476) (lf 86441664234464075638292494)) (node (lf 4228341791) (lf 8855364989270316662824) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356811) (lf 1157562552583929868) (lf 138003676356811) (lf 138003676356811)) (node (lf 2072701) (lf 6272640657369000624136) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10268844169) (lf 3195163) (lf 9076743918260092289038) (lf 10268844169)) (node (lf 129205167038635) (lf 8043618169236979400728) (lf 129205167038635) (lf 129205167038635)) (node (lf 15638012041) (lf 837765196658720814) (lf 15638012041) (lf 15638012041)) (node (lf 15906676901) (lf 747686059164614682) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316511015053) (lf 3162443) (lf 7305649328194964455450) (lf 97316511015053)) (node (lf 8781442908838841073806) (lf 8043708243428550230044) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 8855419042361449857082) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 130307900154029) (lf 1157552658992398378) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269787) (lf 3441021) (lf 111062083518506) (lf 1269787)) (node (lf 16711622839) (lf 7896134291938117009438) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 765700456466169864) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827109511223) (lf 1126015366369067090) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270365) (lf 7600842263873569800208) (lf 9076861044835752968266) (lf 270365)) (node (lf 516145) (lf 7600842279266732589100) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 17248141326) (lf 6241820701) (lf 6241820701)) (node (lf 1153060608667254972) (lf 137448081276936) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 42333143932933) (lf 3195173) (lf 8560036929110215540756) (lf 42333143932933)) (node (lf 90673421238059478307651596) (lf 6420178592157042720796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 8855419035764380090414) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 1107974029354909722) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10182981059645553156100) (lf 3359067) (lf 7748524308352129875994) (lf 10182981059645553156100)) (node (lf 16174686383) (lf 8043537107742221467678) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 1117002667207360584) (lf 14027448521) (lf 14027448521)) (node (lf 62129856700463) (lf 14094180434) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119859250970779) (lf 7895891089861657165840) (lf 9224317886243199926314) (lf 119859250970779)) (node (lf 105015911211163) (lf 1134993975972691998) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 1157560353292206088) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 1157562559026380908) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1026919682631073957) (lf 918813497277120528) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1515697) (lf 7896026213243641315372) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 1125988427059118094) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 90169349013516) (lf 2105593) (lf 2105593)))) (node (node (node (lf 25840603766799) (lf 3309867) (lf 9076743921558627172372) (lf 25840603766799)) (node (lf 6936768500368374268044) (lf 7379454319987958022172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 8855274924974350483510) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789159081) (lf 1157560355171254308) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1252047977422454807) (lf 3342697) (lf 115459727441956) (lf 1252047977422454807)) (node (lf 103366442524820) (lf 8855220868584682405918) (lf 103366442524820) (lf 103366442524820)) (node (lf 14363033811) (lf 1080980467258097748) (lf 14363033811) (lf 14363033811)) (node (lf 62129856946281) (lf 945864784204152902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121506572181645) (lf 6198817656675055681552) (lf 129755928952906) (lf 121506572181645)) (node (lf 8389107765) (lf 7600878305864728363048) (lf 8389107765) (lf 8389107765)) (node (lf 51133398212635) (lf 10805673996) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 7748272096877392019464) (lf 8389615707) (lf 8389615707))) (node (node (lf 1384489) (lf 6198817661073102192664) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 7600977387255553949740) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 141297177231380) (lf 778329) (lf 778329)) (node (lf 3482023) (lf 137448349712396) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1409359877) (lf 3211529) (lf 81373390077966) (lf 1409359877)) (node (lf 57727112241161) (lf 7600770210677578252312) (lf 57727112241161) (lf 57727112241161)) (node (lf 179226167328839) (lf 927836089694666796) (lf 179226167328839) (lf 179226167328839)) (node (lf 729169) (lf 1157515274254319638) (lf 729169) (lf 729169))) (node (node (lf 1216014783430770703) (lf 3359023) (lf 90170020102166) (lf 1216014783430770703)) (node (lf 8707709976289488437388) (lf 7600833263271384809500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 9150485880549023481910) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 11141390374) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 118208171548823) (lf 3211631) (lf 135250937036836) (lf 118208171548823)) (node (lf 31339772698647) (lf 7600869293167915466782) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200349672429731860) (lf 1135024762298269782) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507192107241) (lf 1157555959406379078) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 7379409277394614468624) (lf 127557442535506) (lf 1302559)) (node (lf 12685107373) (lf 7379535391378320605224) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961290) (lf 1157536164304470028) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69827243499579) (lf 81372987424776) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 1122313) (lf 3277077) (lf 129751902421006) (lf 1122313)) (node (lf 8560081976655523119240) (lf 7895990173451506008088) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12101460473106039095304) (lf 7600878309163263246382) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105553) (lf 1157554856673509398) (lf 2105553) (lf 2105553))) (node (node (lf 26939175854089) (lf 3547567) (lf 135249997512726) (lf 26939175854089)) (node (lf 131403519221931) (lf 7600896313666168111132) (lf 131403519221931) (lf 131403519221931)) (node (lf 122609439695047) (lf 1116992771602710582) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727060930605) (lf 1125991177113255974) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84628054252200188107210772) (lf 3408249) (lf 137450094542886) (lf 84628054252200188107210772)) (node (lf 3825655833) (lf 8855274911780210950174) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 1157502079175065608) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389599349) (lf 1157560357721391178) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014032031895) (lf 7379472327789397770256) (lf 135255903092846) (lf 105014032031895)) (node (lf 8523341871) (lf 9150548923247225389096) (lf 8523341871) (lf 8523341871)) (node (lf 138003407790235) (lf 725164211931660302) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 7748398197666958622728) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13490266249) (lf 3440925) (lf 7748308132271480815636) (lf 13490266249)) (node (lf 128655344107691) (lf 8043708241229526974488) (lf 128655344107691) (lf 128655344107691)) (node (lf 181424653697099) (lf 7600977388355065577518) (lf 181424653697099) (lf 181424653697099)) (node (lf 15638257831) (lf 891801247240732698) (lf 15638257831) (lf 15638257831))) (node (node (lf 7674638256168252850316) (lf 3391821) (lf 93468823470106) (lf 7674638256168252850316)) (node (lf 3288719377) (lf 9150566931048665137180) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 9298239979323086733370) (lf 5436465229) (lf 5436465229)) (node (lf 132507057627309) (lf 141298653626410) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1270046982769180699) (lf 3408255) (lf 11409457194) (lf 1270046982769180699)) (node (lf 16711622825) (lf 8043735266125826129950) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 1157536164036034568) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 141302814376040) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319065) (lf 7896026197850478526480) (lf 8707908153360427843666) (lf 1319065)) (node (lf 1056817) (lf 6862999537914772619308) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 945844441963970574) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634747998) (lf 9076743914961557405704) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 9887797121271134789636) (lf 3211559) (lf 108861583835156) (lf 9887797121271134789636)) (node (lf 95119232770189) (lf 7526983236581629083676) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285802504204) (lf 1080959576537169966) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1621361843598065704) (lf 1157518573728776228) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 98966516727957) (lf 3375457) (lf 9076743924857162055706) (lf 98966516727957)) (node (lf 16174686377) (lf 7600833264370896437278) (lf 16174686377) (lf 16174686377)) (node (lf 14027432081) (lf 1135019264740130892) (lf 14027432081) (lf 14027432081)) (node (lf 132507192090799) (lf 17248911468) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 33537051025421) (lf 6420169578360718196752) (lf 1107978974741299242) (lf 33537051025421)) (node (lf 1126004373065261226) (lf 9297933724652820332584) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564384981) (lf 725160913262510092) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456473) (lf 1157562559160598638) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 30239724216359) (lf 9150548910053085855760) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105505) (lf 7896044227642150830124) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 693635715132768276) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 9076545758776975998988) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 2483200005) (lf 3244301) (lf 7748308128972945932302) (lf 2483200005)) (node (lf 97318121824421) (lf 711652312464211992) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023060679) (lf 9150548925446248644652) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827037) (lf 1157518572789252118) (lf 1827037) (lf 1827037))) (node (node (lf 96217938927759) (lf 3359031) (lf 91269531746326) (lf 96217938927759)) (node (lf 61026184060967) (lf 6862972507520915324956) (lf 61026184060967) (lf 61026184060967)) (node (lf 43435743043599) (lf 8855364996966898057270) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 909818394999078950) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282224791) (lf 3342703) (lf 9076743930354720194596) (lf 12282224791)) (node (lf 65424633159703) (lf 7379517371482252951582) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530389) (lf 9298276025712291807322) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445818464107210014928) (lf 1157560357452955718) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 34636696870927) (lf 8043492064049366286352) (lf 135254024044626) (lf 34636696870927)) (node (lf 12685058205) (lf 837761898123837480) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 1157554856002420748) (lf 138003542139091) (lf 138003542139091)) (node (lf 138004481663163) (lf 7748308125674411048968) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 40133852209157) (lf 3326231) (lf 137448483930126) (lf 40133852209157)) (node (lf 1400875) (lf 7896017195049270280216) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 7379535394676855488558) (lf 14564270279) (lf 14564270279)) (node (lf 1925349) (lf 141297311449110) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398537) (lf 3293511) (lf 8560235088593331830806) (lf 44533509398537)) (node (lf 131403384971431) (lf 9297996768450533867548) (lf 131403384971431) (lf 131403384971431)) (node (lf 122609439694991) (lf 9150485882748046737466) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639378441600868396) (lf 17248370730) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 119307280507029) (lf 3506553) (lf 8781559997477323096102) (lf 119307280507029)) (node (lf 8120639541) (lf 7600959365160463040542) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 666607520298729480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867093) (lf 1062964971585765458) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7010483411371519295630) (lf 8043555114444149587984) (lf 137455463252086) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 9298239969427482083368) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 747686058359308302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180221) (lf 111059801817096) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 110512261243017) (lf 3359007) (lf 90169885884436) (lf 110512261243017)) (node (lf 24741897609229) (lf 963853891597418520) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314784459) (lf 8855364992568851546158) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 945844442769276954) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004497941) (lf 3359055) (lf 115459056353306) (lf 29139004497941)) (node (lf 7583703085) (lf 9298275991627431346204) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 9150512912042392404040) (lf 5436448841) (lf 5436448841)) (node (lf 8855504637150434525356) (lf 1157562554597195818) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 102815008792731) (lf 3539327) (lf 891806192492920874) (lf 102815008792731)) (node (lf 34638576050203) (lf 963857190132301854) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061472918) (lf 1157552656710696968) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136356019618006) (lf 1157562558757945448) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1315079681447624741) (lf 7527172381168909221904) (lf 1071972167820623954) (lf 1315079681447624741)) (node (lf 1564849) (lf 7822230229749414133804) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 1157554856136638478) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711701987074490430) (lf 8781289767206029213708) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 112711552966797) (lf 3326247) (lf 129752305074196) (lf 112711552966797)) (node (lf 97318390243469) (lf 8043492070646436053020) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738507) (lf 819754096684089396) (lf 14832738507) (lf 14832738507)) (node (lf 136905372803301) (lf 1157536165915082788) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 954862087519273109) (lf 3490145) (lf 7305658340891777351716) (lf 954862087519273109)) (node (lf 64325524299813) (lf 774706005782396958) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 963883578411368526) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796814) (lf 2105460) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 85837127663781805736280076) (lf 7379400270195359711248) (lf 129755660517446) (lf 85837127663781805736280076)) (node (lf 1126004372998013082) (lf 7895990182247599030312) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368585) (lf 1157509776025010188) (lf 14564368585) (lf 14564368585)) (node (lf 1153058410315055288) (lf 141304022384756) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 100617059377319) (lf 6346382606463792283672) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369674953) (lf 9297996777246626889772) (lf 15369674953) (lf 15369674953)) (node (lf 14967070935) (lf 765700457271476244) (lf 14967070935) (lf 14967070935)) (node (lf 3285391) (lf 111060070252556) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1630345) (lf 3293455) (lf 93468018163726) (lf 1630345)) (node (lf 128104447402121) (lf 7895963151853741735960) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430101703) (lf 9150666019036560490540) (lf 14430101703) (lf 14430101703)) (node (lf 1826977) (lf 909815645481811990) (lf 1826977) (lf 1826977))) (node (node (lf 13892837519) (lf 3522875) (lf 765694407810039830) (lf 13892837519)) (node (lf 34637770743823) (lf 6862999529118679597084) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028197523471) (lf 8043744286519220420662) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 1157552658723962918) (lf 16040943819) (lf 16040943819))) (node (node (lf 963870386419859607) (lf 3457393) (lf 108862791794726) (lf 963870386419859607)) (node (lf 135801968320663) (lf 8855256897381701435422) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368533) (lf 1135043453995942008) (lf 14564368533) (lf 14564368533)) (node (lf 9445818463007429755056) (lf 1157540566511796298) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 52228882882575) (lf 7379454313390888255504) (lf 15570206824) (lf 52228882882575)) (node (lf 16980091037) (lf 8855337967672552390696) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066955) (lf 141296640360460) (lf 122610245066955) (lf 122610245066955)) (node (lf 1135045110511911098) (lf 9076491713382424199176) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 40134926082057) (lf 3473689) (lf 8560235084195285319694) (lf 40134926082057)) (node (lf 163831125229611) (lf 8855256894083166552088) (lf 163831125229611) (lf 163831125229611)) (node (lf 14027399305) (lf 8855274920576303972398) (lf 14027399305) (lf 14027399305)) (node (lf 1908965) (lf 1157562553255018518) (lf 1908965) (lf 1908965))) (node (node (lf 82209907429036952849072136) (lf 3457353) (lf 1107967979625021462) (lf 82209907429036952849072136)) (node (lf 131403384938639) (lf 8043681221830785957916) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491791) (lf 8855364999165921312826) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057873069) (lf 1157536166317735978) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7969822190145161576596) (lf 3375485) (lf 1107976775718043686) (lf 7969822190145161576596)) (node (lf 12416639157) (lf 7600977379558972555294) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 1157515273314795528) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 141301337981010) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843072142) (lf 6715398548333900709904) (lf 9224317903835385970762) (lf 8191210140627843072142)) (node (lf 860289795624386718) (lf 1134999473530830888) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8389369947) (lf 9529729038) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606910140) (lf 130851011411976) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 24740957921293) (lf 3490079) (lf 6272640663966070390804) (lf 24740957921293)) (node (lf 59927477723173) (lf 1134990677437808664) (lf 59927477723173) (lf 59927477723173)) (node (lf 128656686547147) (lf 8855401021365870575662) (lf 128656686547147) (lf 128656686547147)) (node (lf 1908841) (lf 1157555956453589018) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 3424597) (lf 10335715354) (lf 46732801187861)) (node (lf 11879702701) (lf 7379454321087469649950) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 8855419050058031251528) (lf 5436416017) (lf 5436416017)) (node (lf 1957999) (lf 13557309514) (lf 1957999) (lf 1957999))) (node (node (lf 119857371906203) (lf 6420151563962208682000) (lf 8781596028473365381162) (lf 119857371906203)) (node (lf 103916399583387) (lf 981871588641816606) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901719) (lf 88519813791752) (lf 8120901719) (lf 8120901719)) (node (lf 1117028512710705334) (lf 1108015261510713452) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 99517413531813) (lf 7600977371862391160848) (lf 1108016358136643694) (lf 99517413531813)) (node (lf 1548465) (lf 9150395803058917769260) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 141296774578190) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 7748308127873434304524) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112161730035853) (lf 3162411) (lf 137448886583316) (lf 112161730035853)) (node (lf 130304812884133) (lf 711654511487467548) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 1135006070600597556) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108474212521) (lf 1157555957124677668) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 47832447000599) (lf 3211625) (lf 8707628904894762926116) (lf 47832447000599)) (node (lf 103915996881045) (lf 7600842271570151194654) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410953392339) (lf 1080977168723214414) (lf 120410953392339) (lf 120410953392339)) (node (lf 1080995317645164718) (lf 17249026170) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 103914386186381) (lf 8043483056850111528976) (lf 137452242026566) (lf 103914386186381)) (node (lf 8389107771) (lf 7822230227550390878248) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 1157516373094875148) (lf 14564270233) (lf 14564270233)) (node (lf 8523849851) (lf 9076428662987640897544) (lf 8523849851) (lf 8523849851))) (node (node (lf 12282355879) (lf 7895909108658213191704) (lf 12282355879) (lf 12282355879)) (node (lf 15302492360) (lf 8043681230626878980140) (lf 15302492360) (lf 15302492360)) (node (lf 14967038111) (lf 909815645347594260) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 130851279847436) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1368215) (lf 3457297) (lf 108861181181966) (lf 1368215)) (node (lf 128105521160357) (lf 7527046284777389129752) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 1116987274044571692) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810593) (lf 1157540563022135318) (lf 1810593) (lf 1810593))) (node (node (lf 1187857) (lf 3440961) (lf 115458787917846) (lf 1187857)) (node (lf 61026049777679) (lf 8043600157037493141532) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967755) (lf 963870384271835190) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 1157555957258895398) (lf 15772246187) (lf 15772246187))) (node (node (lf 48929945346069) (lf 3391859) (lf 129753513033766) (lf 48929945346069)) (node (lf 1107986675685179542) (lf 7527109338470707314718) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65426915254355) (lf 141302814277665) (lf 65426915254355) (lf 65426915254355)) (node (lf 1007735) (lf 1157555959674814538) (lf 1007735) (lf 1007735))) (node (node (lf 86441664369572614550798358) (lf 6420241635954756255760) (lf 15838642284) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 9150512894450206359592) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 725160913396727822) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727732084845) (lf 91268592222216) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 11342585993) (lf 3244315) (lf 1071934784425279502) (lf 11342585993)) (node (lf 129205167055019) (lf 7896107267041817853976) (lf 129205167055019) (lf 129205167055019)) (node (lf 8560262142083443769480) (lf 7600959373956556062766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876133) (lf 1157516374034399258) (lf 1876133) (lf 1876133))) (node (node (lf 114908697059469) (lf 3195211) (lf 7748371185964799000602) (lf 114908697059469)) (node (lf 8781505959783715651726) (lf 927827293601644572) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297806) (lf 9150566947541339553850) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 1157554858015686698) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 32437673631771) (lf 3506557) (lf 115460130095146) (lf 32437673631771)) (node (lf 12416622761) (lf 8043708244528061857822) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 1157518571849728008) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440148023) (lf 1157562557281550418) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270361) (lf 8855220860888101011472) (lf 1071967769774112842) (lf 270361)) (node (lf 499769) (lf 8855220876281263800364) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 891801246435426318) (lf 8389369933) (lf 8389369933)) (node (lf 69827243729007) (lf 8560199052099731406856) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 42334217805837) (lf 3227941) (lf 93468420816916) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 6641539521041959993372) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59929625469003) (lf 9298140893534214635566) (lf 59929625469003) (lf 59929625469003)) (node (lf 66527500509225) (lf 1125988427864424474) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516339658901) (lf 3391835) (lf 8560235090792355086362) (lf 99516339658901)) (node (lf 11879686313) (lf 6420241643651337650206) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 1135017065716875336) (lf 16174948559) (lf 16174948559)) (node (lf 69826438094895) (lf 17248698450) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1286173) (lf 8043465042451602014224) (lf 1044928579823796266) (lf 1286173)) (node (lf 138001528610987) (lf 6420241649148895789096) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385241) (lf 1125988426656464904) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077753) (lf 141303217029230) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125355869667493) (lf 8043708236831480463376) (lf 125355869667493) (lf 125355869667493)) (node (lf 1515681) (lf 819749698637578284) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 1157562552718147598) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 9224110704167666089996) (lf 2105585) (lf 2105585)))) (node (node (node (lf 43432789811215) (lf 3326251) (lf 8781695095570539806740) (lf 43432789811215)) (node (lf 8707709976289488486564) (lf 8043537106642709839900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832738445) (lf 9150422830154240180278) (lf 14832738445) (lf 14832738445)) (node (lf 136904835670185) (lf 1125990077601628196) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1252047979033067543) (lf 3178861) (lf 127554355527716) (lf 1252047979033067543)) (node (lf 101167217803412) (lf 9297942726354516951070) (lf 101167217803412) (lf 101167217803412)) (node (lf 14631469267) (lf 1135023662786642004) (lf 14631469267) (lf 14631469267)) (node (lf 111225898279995991999184976) (lf 1157540566243360838) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 8117288054694580748428) (lf 6346391609265000529936) (lf 130855440597066) (lf 8117288054694580748428)) (node (lf 4094009373) (lf 7896026211044618059816) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 17248124940) (lf 52232909840411) (lf 52232909840411)) (node (lf 8389615675) (lf 8781289765007005958152) (lf 8389615675) (lf 8389615675))) (node (node (lf 26940786663461) (lf 6420178589958019465240) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834058006599) (lf 7896134299634698403884) (lf 47834058006599) (lf 47834058006599)) (node (lf 778321) (lf 1107974028952256532) (lf 778321) (lf 778321)) (node (lf 3514795) (lf 8560235083095773691916) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 2483101701) (lf 3293449) (lf 7748299121773691174926) (lf 2483101701)) (node (lf 57727112224777) (lf 7895918115857467949080) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211393167559) (lf 9150539918246993887276) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 747686058896179222) (lf 1056857) (lf 1056857))) (node (node (lf 10671497359) (lf 3457327) (lf 7748371183765775745046) (lf 10671497359)) (node (lf 1433647) (lf 8043555121041219354652) (lf 1433647) (lf 1433647)) (node (lf 44535523139599) (lf 900819989488533558) (lf 44535523139599) (lf 44535523139599)) (node (lf 9150666052579047833768) (lf 17248337958) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12282175639) (lf 3244399) (lf 137449960325156) (lf 12282175639)) (node (lf 65424767508503) (lf 7896017198347805163550) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400632852) (lf 9150666044325327929434) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 108862456627270) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 17044242358287) (lf 7526983229984559317008) (lf 129756465823826) (lf 17044242358287)) (node (lf 12685107357) (lf 8043618178033072422952) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 945844441829752844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 7748299118475156291592) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13745036271621) (lf 3211543) (lf 130851414065166) (lf 13745036271621)) (node (lf 8560118005452542083208) (lf 8043564126041450856472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877768) (lf 7896026214343152943150) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 1071945232067444758) (lf 1712289) (lf 1712289))) (node (node (lf 44531361898505) (lf 3162439) (lf 137449020801046) (lf 44531361898505)) (node (lf 131403519221927) (lf 8043618171436002656284) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717255) (lf 1135007170112225334) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722466349) (lf 1157562554328760358) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84628054252200188107210760) (lf 3424633) (lf 7453376409769309945894) (lf 84628054252200188107210760)) (node (lf 8120639543) (lf 9150422816960100646942) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907527) (lf 725157614459142152) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121131061) (lf 1126010968322555978) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076311) (lf 7527046280379342618640) (lf 137454926381166) (lf 122606218076311)) (node (lf 8523341855) (lf 8855419032465845207080) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 1157509776159227918) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 8560054936911655288840) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92919001391241) (lf 3473693) (lf 675621315750838292) (lf 92919001391241)) (node (lf 128655344124075) (lf 927825094578389016) (lf 128655344124075) (lf 128655344124075)) (node (lf 181425459003467) (lf 7822347324439237607470) (lf 181425459003467) (lf 181425459003467)) (node (lf 16577847527) (lf 1157533966220705818) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674638256168252850312) (lf 3457357) (lf 7748398207562563272730) (lf 7674638256168252850312)) (node (lf 7583703087) (lf 9298140883638609985564) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 1080966173606936634) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 1107978977626996778) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1270064574955225115) (lf 3441023) (lf 135251339690026) (lf 1270064574955225115)) (node (lf 16711622809) (lf 8043744273325080887326) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 945844441561317384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775440055) (lf 1108013062487457896) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1319057) (lf 9150404794865009737744) (lf 9076843034835289964626) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 7379508371979579588652) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 1044923633766301710) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186634747966) (lf 1044909888126124040) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 95118293082253) (lf 3227943) (lf 111060607123476) (lf 95118293082253)) (node (lf 130303739125925) (lf 7600770212876601507868) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432139) (lf 1116988373556199470) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803303) (lf 11007172644) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 116558702772373) (lf 3408225) (lf 1107970178648277018) (lf 116558702772373)) (node (lf 16174686353) (lf 7895981169550786134046) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 8855401038958056620110) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058031) (lf 15973228654) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51129237069837) (lf 6641530507245635469328) (lf 111063962566726) (lf 51129237069837)) (node (lf 1126004373065261210) (lf 6862972514117985091624) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384969) (lf 1157506477490077708) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456441) (lf 135250735710324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 161631296618535) (lf 1080943083862753296) (lf 161631296618535) (lf 161631296618535)) (node (lf 9445588753034933305504) (lf 8043618180232095678508) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 738678859507204116) (lf 8523604047) (lf 8523604047)) (node (lf 3227907) (lf 93467883945996) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1171593) (lf 3326221) (lf 84671925010446) (lf 1171593)) (node (lf 101716168335525) (lf 6641584554839210524696) (lf 101716168335525) (lf 101716168335525)) (node (lf 14430052551) (lf 9298122878036193493036) (lf 14430052551) (lf 14430052551)) (node (lf 1827033) (lf 10805755926) (lf 1827033) (lf 1827033))) (node (node (lf 113810124972175) (lf 3359035) (lf 7305658333195195957270) (lf 113810124972175)) (node (lf 34637770743847) (lf 7527055294175667142684) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104534031) (lf 9150512902146787754038) (lf 52232104534031) (lf 52232104534031)) (node (lf 15906726091) (lf 1157536166049300518) (lf 15906726091) (lf 15906726091))) (node (node (lf 14429708439) (lf 3375473) (lf 93469628776486) (lf 14429708439)) (node (lf 11437512784544570728470) (lf 7600878300367170224158) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14832804051) (lf 9298276037806919712880) (lf 14832804051) (lf 14832804051)) (node (lf 9445818464107210014896) (lf 1126008769299300422) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 52228882915343) (lf 8855148803294062952464) (lf 137453047332946) (lf 52228882915343)) (node (lf 16980091061) (lf 7600959370658021179432) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 1071945231396356108) (lf 121510733439131) (lf 121510733439131)) (node (lf 138555311341786) (lf 8559964864919107715080) (lf 138555311341786) (lf 138555311341786)))) (node (node (node (lf 22541666230281) (lf 3375385) (lf 891790799330131982) (lf 22541666230281)) (node (lf 1342104577880981547) (lf 7379517368183718068248) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 15638012103) (lf 7527109347266800336942) (lf 15638012103) (lf 15638012103)) (node (lf 1925351) (lf 1107974029086474262) (lf 1925351) (lf 1925351))) (node (node (lf 82208726765350394861289480) (lf 3342663) (lf 8707809041183276679190) (lf 82208726765350394861289480)) (node (lf 105015105904783) (lf 837755301054070812) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717199) (lf 8043699252721969889338) (lf 131405532717199) (lf 131405532717199)) (node (lf 1639371844329504812) (lf 891806195512819754) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 119307280490633) (lf 3539321) (lf 8707809049979369701414) (lf 119307280490633)) (node (lf 3825541145) (lf 7896107270340352737310) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 1157506477221642248) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867061) (lf 1157554860700041298) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8191075032088930599054) (lf 8855211853688846254096) (lf 8781713137456840015942) (lf 8191075032088930599054)) (node (lf 12819292335) (lf 1080956278002286632) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 1157516373229092878) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 115457848393736) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 900812294652559497) (lf 3408159) (lf 8560027921910960783380) (lf 900812294652559497)) (node (lf 59926403964965) (lf 8855419023669752184856) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314800843) (lf 9150512897748741242926) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 1157552657918656538) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190542357) (lf 3277139) (lf 127553684439066) (lf 46731190542357)) (node (lf 3288670225) (lf 6346436652957855711262) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 927851482857455688) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368015970476) (lf 13288874054) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 120409073885339) (lf 5756068777307456864272) (lf 8707773023381373927466) (lf 120409073885339)) (node (lf 67623924883483) (lf 8855419026968287068190) (lf 67623924883483) (lf 67623924883483)) (node (lf 1777753) (lf 1157554855733985288) (lf 1777753) (lf 1777753)) (node (lf 136356019617974) (lf 1071986464491683948) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1315075283132653572) (lf 7600959357463881646096) (lf 9076870056433054236754) (lf 1315075283132653572)) (node (lf 1564833) (lf 7896017206044386557996) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 1071945231530573838) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 81373255860236) (lf 2105473) (lf 2105473)))) (node (node (node (lf 94568470151309) (lf 3424553) (lf 130851816718356) (lf 94568470151309)) (node (lf 130304007577765) (lf 8855148809891132719132) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480331) (lf 8043618184630142189620) (lf 15906480331) (lf 15906480331)) (node (lf 132506789388489) (lf 1044925284308811812) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1237015) (lf 3514795) (lf 7748380198661611896868) (lf 1237015)) (node (lf 64324987297813) (lf 6715398556030482104350) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 981897976920883278) (lf 50033618231379) (lf 50033618231379)) (node (lf 1080995317913796782) (lf 16510099574) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 85837127663781805736230924) (lf 7526974222785304559632) (lf 130855172161606) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 8855220874082240544808) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 738678858970333196) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302006923448) (lf 1126035157578367094) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11745435815) (lf 6715317487938654404632) (lf 11745435815) (lf 11745435815)) (node (lf 15369674957) (lf 837764097147093036) (lf 15369674957) (lf 15369674957)) (node (lf 14967070927) (lf 10805739540) (lf 14967070927) (lf 14967070927)) (node (lf 3293443) (lf 115458116829196) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1237135) (lf 3375377) (lf 7748398200965493506062) (lf 1237135)) (node (lf 97318121808009) (lf 8043537104443686584344) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503843527) (lf 9298239971626505338924) (lf 15503843527) (lf 15503843527)) (node (lf 1810649) (lf 1157536164975558678) (lf 1810649) (lf 1810649))) (node (node (lf 13892968591) (lf 3350935) (lf 9224137731262988501014) (lf 13892968591)) (node (lf 61027123585067) (lf 8043591149838238384156) (lf 61027123585067) (lf 61027123585067)) (node (lf 61029271330831) (lf 8855401025763917086774) (lf 61029271330831) (lf 61029271330831)) (node (lf 16040943787) (lf 1062940782329954342) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253401) (lf 3482023) (lf 111061815083046) (lf 1253401)) (node (lf 855785096552431766) (lf 9150404802561591132190) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832803989) (lf 88520082333708) (lf 14832803989) (lf 14832803989)) (node (lf 974965) (lf 1044946175029739594) (lf 974965) (lf 974965))) (node (node (lf 52231030431767) (lf 7527028265980833103888) (lf 135255500439656) (lf 52231030431767)) (node (lf 4228341815) (lf 900812292907139112) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 1107974028415385612) (lf 138003676356819) (lf 138003676356819)) (node (lf 1135045110511911098) (lf 90169080578056) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 9740205152083120300036) (lf 3490073) (lf 8707809036785230168078) (lf 9740205152083120300036)) (node (lf 102816082665643) (lf 9150404799263056248856) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638143177) (lf 9150422825756193669166) (lf 15638143177) (lf 15638143177)) (node (lf 15638241445) (lf 738678859909857306) (lf 15638241445) (lf 15638241445))) (node (node (lf 82209907429036952849055752) (lf 3490121) (lf 6272631660065350516762) (lf 82209907429036952849055752)) (node (lf 7010555477762724118670) (lf 7600977378459460927516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125297862) (lf 927843786276061242) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639757) (lf 945849391041364010) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7969822190145161576584) (lf 3391869) (lf 1125991174495961126) (lf 7969822190145161576584)) (node (lf 12416639145) (lf 7896125284738862252062) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 747686057956655112) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817079) (lf 1108000967859552338) (lf 8523817079) (lf 8523817079))) (node (node (lf 1318945) (lf 7379481334988652527632) (lf 8707908148962381332554) (lf 1318945)) (node (lf 516157) (lf 6641611587432091074604) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 10805690382) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606779068) (lf 9127755784) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 42333143965709) (lf 3522847) (lf 91269397528596) (lf 42333143965709)) (node (lf 59926403915789) (lf 6198817663272125448220) (lf 59926403915789) (lf 59926403915789)) (node (lf 128657491853515) (lf 9150548926545760272430) (lf 128657491853515) (lf 128657491853515)) (node (lf 66528037642313) (lf 88521021751322) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981046451145187332) (lf 3359063) (lf 135250265948186) (lf 10182981046451145187332)) (node (lf 11879702697) (lf 7600815249972386922526) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 9298239987019668127816) (lf 7583965201) (lf 7583965201)) (node (lf 69826572574799) (lf 13557047370) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 981886983952629915) (lf 7526956208386795044880) (lf 945849388021465130) (lf 981886983952629915)) (node (lf 138001394393259) (lf 9298239963929923944478) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973401625) (lf 141296371925000) (lf 5973401625) (lf 5973401625)) (node (lf 135805122822326) (lf 1157560360003092588) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 125906229502117) (lf 7896125277042280857616) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548449) (lf 9297969755648862617644) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 1107974028549603342) (lf 1826911) (lf 1826911)) (node (lf 1056881) (lf 8707538819708075819020) (lf 1056881) (lf 1056881)))) (node (node (node (lf 918828892453732493) (lf 3195179) (lf 8707809040083765051412) (lf 918828892453732493)) (node (lf 130303739076749) (lf 6641584557038233780252) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513101) (lf 7896044233139708969014) (lf 15906513101) (lf 15906513101)) (node (lf 136905372803273) (lf 141298250973220) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 47832447049751) (lf 3228009) (lf 108862657576996) (lf 47832447049751)) (node (lf 846777897163456660) (lf 7895990176750040891422) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119861130461395) (lf 1117005965742243918) (lf 119861130461395) (lf 119861130461395)) (node (lf 1076488969238724782) (lf 909835987185123398) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 121506572230797) (lf 9150287701274697891856) (lf 115462277578826) (lf 121506572230797)) (node (lf 4094074925) (lf 6863008542915004121128) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 765700456734605324) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979483) (lf 78074452492296) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15503581351) (lf 8043483061248158040088) (lf 15503581351) (lf 15503581351)) (node (lf 15302557896) (lf 8855337969871575646252) (lf 15302557896) (lf 15302557896)) (node (lf 14966972575) (lf 1157552657516003348) (lf 14966972575) (lf 14966972575)) (node (lf 3416479) (lf 9396191244) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1630359) (lf 3490065) (lf 111060204470286) (lf 1630359)) (node (lf 128104447385737) (lf 7822194189957278826520) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 1135001672554086444) (lf 44535120453641) (lf 44535120453641)) (node (lf 1777873) (lf 1044923634303172630) (lf 1777873) (lf 1777873))) (node (node (lf 9346855575561) (lf 3473729) (lf 127553416003606) (lf 9346855575561)) (node (lf 91277957943850287122137102) (lf 819740902544556060) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 981884782781349942) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023324234301610) (lf 91270270582822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48932092846101) (lf 3473779) (lf 130853024677926) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 7600896314765679738910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 10805583988) (lf 65426915254295) (lf 65426915254295)) (node (lf 974931) (lf 111061479882826) (lf 974931) (lf 974931))) (node (node (lf 86441664369572614550798350) (lf 6641602564839673528336) (lf 135255768875116) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 927833890671411240) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 1157506477624295438) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019261) (lf 7305658325498614562824) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13490069641) (lf 3277083) (lf 9076870019049658892302) (lf 13490069641)) (node (lf 102266259734699) (lf 8043681219631762702360) (lf 102266259734699) (lf 102266259734699)) (node (lf 1663051) (lf 8855337970971087274030) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1157518573057687578) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316510998665) (lf 3244363) (lf 8707601877799440515098) (lf 97316510998665)) (node (lf 8781505959783715618958) (lf 8043735265026314502172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125265038) (lf 9298140900131284402234) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823917) (lf 1071950180607967274) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 50029859676187) (lf 3539325) (lf 127554758180906) (lf 50029859676187)) (node (lf 12416622745) (lf 8855364983772758523934) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 10805641224) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 1157554862176436328) (lf 8523800663) (lf 8523800663))) (node (node (lf 270353) (lf 9297969740255699828752) (lf 1107996566927343690) (lf 270353)) (node (lf 499761) (lf 9297942734051098345516) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 1157533965415399438) (lf 6241755165) (lf 6241755165)) (node (lf 69827243728991) (lf 8560235080896750436360) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 9887652997286160605188) (lf 3309861) (lf 7748398204264028389396) (lf 9887652997286160605188)) (node (lf 97318390292645) (lf 6715326497336932417564) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 981880384734838830) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361844068098120) (lf 1157562553523453978) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 117108525703317) (lf 3490139) (lf 8707809043382299934746) (lf 117108525703317)) (node (lf 11879686289) (lf 6641602572536254922782) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 8855365009061525962828) (lf 14027448465) (lf 14027448465)) (node (lf 1648379043718479918) (lf 15570575464) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 15944730714125) (lf 5829873768000938803216) (lf 9224434979833511772202) (lf 15944730714125)) (node (lf 138001528610971) (lf 6641602578033813061672) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 1157562552315494408) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950812216) (lf 1108016361022341230) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 125356406538405) (lf 8855364976076177129488) (lf 125356406538405) (lf 125356406538405)) (node (lf 2105529) (lf 7379535393577343860780) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 725162013311025172) (lf 6376087583) (lf 6376087583)) (node (lf 3162371) (lf 91268860657676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 43433863553039) (lf 3391789) (lf 9076843000750429503508) (lf 43433863553039)) (node (lf 8707655931444491223180) (lf 6641602571436743295004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906480269) (lf 7600959378354602573878) (lf 15906480269) (lf 15906480269)) (node (lf 9150666052579048063176) (lf 1157562554194542628) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1252047979033116695) (lf 3244397) (lf 129753378816036) (lf 1252047979033116695)) (node (lf 103366241058964) (lf 783713205037154334) (lf 103366241058964) (lf 103366241058964)) (node (lf 14631485651) (lf 9150666042126304673878) (lf 14631485651) (lf 14631485651)) (node (lf 111225898279995991998988336) (lf 1157552660871446598) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 8117414157133615939732) (lf 6420178585559972954128) (lf 13556940874) (lf 8117414157133615939732)) (node (lf 8389107757) (lf 8855256902879259574312) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 891801246301208588) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727731871803) (lf 9076437670186895654920) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 31338833174565) (lf 6641539518842936737816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1468220762757857351) (lf 8043708252224643252268) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761945) (lf 1157560354097512468) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 945832895347048460) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p42638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec61e52fba5f60f1a98dc1d504554ad695a874ea63310b425c5317897212fc34a86eea62b1a4424153138ffe23c2988c1ed062d4c3e3fc8926a61b182c421893911cd4c2e49c887ea6131a5431853078386174c0368180a60b24e446948ed8ffa23b4305530386fe2322980c60f09714bfe2058022919316f4354825d08ca220c47788c8a5fb0f1c94b92fb913225064a18940a5f320ec413c933104d4bde11492f5804210f2979c5730edd20f6490883ca5e318d41fb52ef8ca218c2976c69b06ba091a975c67d0ee14ba634686cca5cf18f40f052e59ae235bc1f34e7f85ba0e2c0ea827a9cfb39f473f83e6a5c7071495c862107cd4b8623f827ca5bf05bc17888451252222a96ec69b0c614b6e0ea92d4a5b3191431852d78c6618c296ac38b05f104c60e28130a5a71a3431852d1891a1002967c849078e1ff44504deb9bd237ac1f352cd838207144fd52cb9d5a3aa41f352c99d023a0c1f352c787520d8a962c2f3041e077a95fc0e5257e03aa957c693255d4b0e3ec85d10f754b061f58630a57f15c495c48c1888a230411952bd8d26192c31852bb838a15d409b52b9838a04da0d6c1c1075a06b2408c811126622f295ac64f25694ade95288aaa56b193401152b38d264aa2958d1e111794abe3248630a55b1a5c318529587024a52955c6972553191c31852a7810a219c952c92110254a8e31e8630a5431a7422c529f8c8e1d5a94ec51309f5223e4a1888ea5371a4c3185299888211823e6c7d10bce1f3294bc7d10f994a563e985c1078e05bc44d92939272210a948c7d70e024a3e1e38915122e227a946c51309f94a2e49c8910a51310bc20c528784ca01ba46bc94311ad4a164a188cca50721d447ec93111f94a064608446a4ff0a4493ed21d10ee08c293dc64d0ea521a64348829921220a293cc7dd0fb233e436c8cf2a4ef0a4c14e8db2971318941f283e300d603125c2c7dd0fb62e2c5c286571711494e9298400a4eb238c4565273a44611223f3c7e7000149c61488234a4df079c0e8926da456218a935c0090292000443ed221107921e63ee87db10f11fd63fa887ca4d321ec3f8c0010fdf1fc43f75267889248d646082348fc31f8434987d90f1e078c3ee87db0c36184c91a8647245a1bb4377874d0e9e16a424282870a360c0c25381eb24be3b42932c44924c7483c20052618fea21b292fc86d080a49763fa88aea4b7061c0a58085107649664998810a4af1894309859f003e12e292ac7dd0fb619fc340841b03f610040f39253915a238c4354ca188360fd245fc7dd0fb6196c32e8ca090f3196c32e8cfe8fcb248445f47e18fb21f943f0878e8fd321e40e787e910b949269248f3090c31fd443052518fba1f6491e524f88e20fe2926c24f03a6492e9158874a4931c6c7ae47e18fc24762923c15f00120192920c7dd0fb249028fcc00123f2074a411c931104505260af8148a48b1b7436c8c8ca4870044114524184ce1b2a91fc293046148f623786c8a477146c3a65233853a07aa3f0c7e1246548de7b0848b1e1948ce0f19235245b1f6c1ef83d10e9a1d3c2a083168fc31f943ec87910b3e47cc2bc87dd0c563ba476c922d1dca1b24365845b0492099c13584471cd235f445d800b1dda1f8442c81cf04061c5c77086411de148b60f19233245a3bb491b92398e2e3bc291bce691db2078c3ee86250c260f8c1ef864d0c8212dc7688ee10446122c37d8203173548ce91992359de21c5c77640db82be002406d52339db235f422f86a10c36189424187dd0c26193432084b71da23b8424586fb19bd48c638b8dd4a45f0114114522d8c560f8c1ef83d907a209940f081dd04860afc17d862b0c4a188428983f7008a006c335843ca45724c442c522981120afa405c9311015489e28980eaa44b111c911c001117e488649087e6a43f00fc063521da3c2079a90dc6411ec148663a28c66a42f1cf467b52078e4a33ca902c7ed0891392e3ee87d91c96481a460c87b0fdb238c46047e58fb21a3434c869b240a1e4c77287ed0c36184c2d485790c5e1f6c3f28ec11d8a1c5c764874d2406146c75892158916484e2249211880a483e8f788bc8fcb1fb40f183d107c60ae43f28ee8a4171c5c7ae52038fb614f43a65201801e354a3f2c5790c5e18b43ed829324061f9443288a9120a482c3a7920123d21f743ed848b03d6079c37086df080a07ec37d87450d023d22900c01f0fb61d3c2bc829324061f9443287dd0fb607ac0f381fb0d024804906c717061a38b2905c29324061f94432830303d548266df800f1a81480e43b88bd0462111c725c7dd0fb21a9c3548c628fdb186c30985a90c5e1f6c7258eb51e3a0a4c901874d0e9e150429e851b0606385c77c81eb10ca21a443587e50fda1fc43f18829115a000407e80ff0806061c0168dc3001e3512903cbbf0d462ef2902c69b23e5480e79287171e4148063ee87db0fb23d5c7b48f490df631843928c62a3db47b47ae51e9a3d23c228ffc30d03d147f60e891fb800247e642c89310fbd47de0af8064a3eb00340e951f387b20f441b151f183d6478c11a51ef926622a28f6c7171ec147ae4908878a3d31c5c78651e78fb61f646108c4f0e5e31428f2c1eb23c721dc8f0c93310c9477e2458404a3bb38a41498e0ca3b71f7415686eea3b33b7438d8eeca3af134c168865b0e01) (ReplayFast.packedGroup 6 0x32943e783e50ec6249449387f70ff2210c40d88e902da02cc305813b031e01e49a58b18993f1f7465187d9194e1a945ee8c9f084600943ed8ca50f9e188430d83e507be0f641f48c930e5a156c2dc92ef0caa1d8c49287f711a6142406581391472033c9c152ef88460094312862107c60f7c97b4e73804208a2211c0dd0fb632943ee8ca30fb2329c1f183df0846195432c8b831ce6353c11586a517ba0754636872f1aad39ce3ee8ca30fb632942118659008a2e0a0cbc0ef0fb2329c3e7861307ca0f442e083810c1605b41e38197027606c458c4423884639ca64fc7dd19461f6465386a517ba1f6c652862107be0cc4199832d193e2e0c51c8c6d26a2007495c4e738fb6329464987d9194e1cb46ab87db194a324c3ec8ca70e5a10ec7a2428d80a201ac4e481bf0519327e19883331706013451c442381ba1f7465187d9194e0fa464486a31a9e10ec79f428d89ae02da06ec7db194a1f6465383df07b24bbc06e863b0c6639cc7a240dda6e21f6c65287dd0fb21b249be828d0fba1f649b886c925de1a843ed8ca5194e1f3c30d861326fe032c06e872d0e5e324c63680e101c611bc1f48a39153e321c0de85c10702108c3fb8843126e05ac3d4813b0b52327c2c085831e29108e3ee8ca309a61f6c6528333037a1f3c3108613106222c4492812508461d8407785290e6a152c64e40dda6fe032c97786a10fb632943ee8ca30fb2329c3e7862507ca0f8c06e8a9f037617041c093730f560f041988333126e24f45c18a390fee1ff448888490e0605bc26984d700a2321c4e4804d019103769bf80cb0fba1f649b886c90d964bbc35087db194a328c3e793810ec62494493892d0fee1fe43fe8937122620dc06e8a39037a04a4012937b13924e1e16984d70e0503763ec8ca70f9e037c06e8c9318da16e49c2c37b0f554e06199832d14720374636537f851a1f743ec93710d921b2c30d83e507b24dfc9c09383953e01b40c15381a5de1a843ed8ca50fba328c3ec8ca70f9e18841f283df0b820e043d59373126e0f0419883330fee2e0c51c891102721c0c02684d3190d4dfe3ed8ca50fb2329c310861b0e5a14646495373870217043b187ab260b2494914c939126d0a363ee87d926e21b2436592ef0d421f6c6528ca3194e1f3c30d83e507b20a345c1833105a248a4065930526fe1d8c49289270fee1fe449b89130e06180426b87ab13920e040359372a6ff1f743ec93710d921f6c652937d8ab6157c9be8c92a60b1f643ed8ca50e4a329a914c7db194a0a345c1833109da1f649778ca70f9e4c14914537b8c4a0f941f1937aa6fb0fa4643537b80d60322982c72d0ab616e43b18507260a2492914c28d0fba1f649b886c925de324c91485131bed48a664987db0fba0fa4344428da6fa1f743ec93710d960f7c9bd87db194a321c2af87dd1946134c3ec92ef0d42329c3e783e307a21cbc1968f450ec619fc322863f124e3a847ae87f912261c0c14682d3185648a44e4537da6e24df43358630a6fb4dc43ee87d90d964bbc3ed8ca5194e0f7c7a2872f26f74b6c63652ef8fba328c3ed8ca50cae321c32c8b830caa4dc4312862107c60f7c31c937b04524bbc21e537b8fb632943ee8ca30cb22e0c32b8045190d4dd63ff8838a6e7060c54f5371a6e64dc49ba4dff9bfe1d6c6fb5371a6f64dc29bbc3d907be0bea9b8d3730fb632943ec8ca718da1cbc9bb9370a6e718b435087db194a1f6465387cf01964dcc0e4937b18da0784397837b065a1aec1788c89111616f43fc893b0f554dee9b9862f0c5a1f6c65287dd19461f646538eed0e5a324c9bd83e90da607545c186810cb23b829bdc7db194a1f746518c870cfe195c77053738fb64dca9bcc3df07b20be29bbd377019618b402886a10fb632943ee8ca30fb2329c0e4827717ba0784166837f04ba22043fd88471dda1cb464980e101c628e454f81bd0b8205ba9bbc62d0fba1f649ba827708fe1b4a9bac7db194a1f6465383df07b20c04636872f1dd94dce317868d0e9e4dcc7b4871d1ed94dce3ed8ca50fb2329c1ef83d91ce71cbc17c8c6c8deb3af46c6824d1ce51bce37a862f0de54dc61ec861b07ca060c54f8dfb07be4dbc51c80cd05f631b29b7c62107ca0f7c09a801102714db61ec83d10fc20d9a9b5cebd1ea20a4c74c53699e22122c7b2536786ca056a467c001119e24243f553658c8e1bb29b1c7db26c3191c3a648039262200a9afc7d90f1e168c3f0535d90da497692e8402a6b70f8c1e8802100360ada9acc3e307a2007400b82b6a3eb0bbc8fa53578fba1f6434886c8a6ab19e43b853538b6e17649a6535185ba07541104a89a6a20dd41b88a88a6a32a041bf8aaca69f0f1c3b0930f11394d36986816ea62f184c98b534b87a2184c0d953498c6a0fe29a3c7d10b621e149a1c60b26861f229a2c60b252e4d0e4a088e4a6832224178533fa5f61f32975c7db25d54c460e1838707520f9a1d7c3af26214cf627d85a8a67718f40ef53398c6e077a99bc3e901d54cd603f807d13f94cce16a8280a663075417b531989b617bc99493190c52112c997c56d07f14cb60f78220a65719ac33a86308e2b1f7438a53298b8617141fc5327889612e2992ca0500f6288a991c89b078d4c8637d86dea63f09cc0f0531989b64c64314531d8896120a579d31d00fe01f4579531d965a)) (q (ReplayFast.packedGroup 6 0xc403e8d28a74f032c3ed87dd1a2202b452983330ac606f402887d91a2638b4092872d0e5e20c467d8c730fee038c421938d1595118606587db0fba34440568a530666158c0de80510fb2344c3e786250c260f940778011002e007c092883110661fdc3fc8843118a23a49c68acb02e24d2c5ac939f0c16177c2f48d0b19ea12e4225843f08c227229cfc7dd0c4a0f8c1f280c713ce347630984cb09a233d44e48471097102b602887d90fba344c3ed8d110f9e18941f283e31a3a4dbc9be8011020e042400b939f01962d6406e87511a02031c56581b9064e0e842aa85e50e7a279c2e08381252a4d340568d5aa74b1f643ee8d130fb63444396872f19f6038463953a385323a72446c94311194e8639782fb18e54e7e3ec87dd1a261f6c688936f01be33ec396939e9a3b0f8c1ef83d907a23474971539f8fb61f746888107021203743a88d010e7a3da268ec0510fba1f6468987db1a2218841f283df026a032c020804326fa00ec0078baf0846476c5ac89e7066234747108dc9059e064c0c392951c9e05c4565530d837604fc2ef930d02d94e767848e2d0fba18843098f350a924e6e2918d00a73323bc41b5397858e1c0a9cace8b1d620a4c7825393803237227a9c65b1ea54e4677f8f1909163d0a9c7c01905714e361c0816ea70b1cbc9c2528b8cfe011434051db8fba476c32b928aa3b71f748ed8cd8a6370f8c1ef931aa7174dc447253898c4a0f941f1808b01894e0e3059381906624a4474537f8ff620729bec6210c260f941ef83d102024ae400781b4a6f721340cf5371928621329a0c04302024ae297bc5a90f1d498e9318444a5bf18e41fc4ca582521b3c0b745458fb615143a64c1f8fba1f646528c1f1a254a2e32e8baea3b719645cb4f53806635326a7c7db0fb2345439e8d04983f1a9c60f4ca58fba3292672c3e307be0f641e88013003a4b8a671c7dd0fb6108c6888a53175e336432e80351a99329635186a91831328e3b1888912722492649c43b07e908563ee87db0c8a08543404c91801e0312410c7ff104132261f183df190f08ac009822298db0b34352837f04ba1c0c945887e97bb06ec96f4b838d2e476a54fc6250c420f8c1ef804525ed27263ed8ce30fb233943928eec92271f647728e870f3a3bd43c883610fc1244631b87dd0fb6191410886808da71c947a246cf908624e441846898ff62452343c6d30c5a1b3a211c6890c561a1a146c9171169065e1f183df001e08a206ec7dd0fb61f643e78ca7194632942118c8709a6157c32b828d17ba0b34352870312261fe4459842901ba01446498a390846321c31283e507c6009401880c9139103763ee8ca30846321c26987db194a195c3ec8ca7051a2f7435287cf059a1c0c48a87fb11d6227c48987f9106624443fb887f108603747a9872f18da0dfc6498a39066606f4648855f07be0f6412e81c90602032c0718125032e2a7a146cc93147232443ee8ca30fb632942118c870cae03743ec8ca70c4a0f941f183df07b24d043978c6d051a32243518f3f26e20c0414280e31a9e01c40128035018e2e0c00c9350a6e31f743ed81d703aa1a226a7c0dd0fba328c3ec8ca70d46353c3ed8ca50846321c32b8f3f0b7a134c3e783e307a201449b887030dfa0b1c16882d30daa30ac5c189c9042a02e415f537192224bbe3fb88c508c90a363ed8ca5192628e419981bd0846321c2af87dd1946134c977937100a201b40358a9f13920b4c1468819103620743fb87f90ff6210c419889f11d6065c0935371a5de1f6c65287d9194e4d043978c6d192628e419987dd1946108c64386570abe134c06e83e307b20a140e481d508522e0c45c82d1041621ce3ff8872a6831f6c6528c9314720ccc3ee8ca30846321c32b855f09a603743ec8ca70f9e3d4c3b186a3125632243fd88b508524bbe6498a390846321c012803126f62722649cc910fba328c3ed8ca50846321c32b855f01ba1f6465387cf07c60f64977937126de032c07080df18da2a7c1bd832d0ec6324c49282850fee07249a0537199221f6c65287d9194e0f7c1ec872f18da038417d52ef99221f7465187db194a108c643865701ba1f64653862107ca0f7c1ec8bdd0d4a3cfc7a9872f18da03841808139193f18d410f81dc992701443ee8ca30fb632942118c870cae157c3ec8ca70f9e4dcc97786a3139201ac6444c918fba328c3ed8ca50846321c32b87d9194e324c39684cfa5e23d12211c0dd0fb632943ee8ca30fb2329c64f8c890d46108c649872d1ea5108e3ee8ca3193e322426787d9194e1a8c2de8423004a03743ed8ca50f9e1894310861b07ca0f649b8843d0caa32444e482d30e0624443fb88c508ca014402b8a9f0306038c636872f1ea532463ee8ca30fb2329c64f8c890d46108c01280dd0c4a0f941f180c70112022c6158c910de61b6c7a853718fba328c3ec8ca7193e32243518423004a037430983e507c60f7c1ec83d10036007c20781b525c6389464e8b1901e628e264fc3e90fba328c3ed8ca5193e2e0c32c8331084600943ec8ca70f9e18841f283df19261cb42ad85b90ec624943fb88d326e21a945ee937b139200bc51c8139019614229b8c7d9194e1f6c6528c930e5a03747a94c9f81ba327c7a987db194a1f64653872d07d2324a977c7d9194e0e042e087dd1946135c16981bf0fb6) (q (ReplayFast.packedGroup 6 0x476c00e822897bb19543ed87dd1a220cb43ec8d130e5e0e042e080ad07c60f7c6b38d6b17ba04ac0e48d250456081c5d74927865a06ec2b180cd024922760de85c1019a4e3243fcdff1bf521360de8ca4906f1f6c3a74833878e049c44e8461925220ca12cc89d078d02be1b38cc6815b1f740568a53015e096400d8017003202240458c6519ea1bcc2308e131c1238a48ee848b1c2e1a74121806b08a911863ee80af015a294c12c808716b2006400b83df07a24eca12cc7db0fba3444312861307ca0f8c1ef83d1018e0044009803f007a06d48ed842316b24ecc71040af8fba1f6c1f183d113ce328c0578025001e004400a8013008a336426a82590caa118463282bf0c7e124e31a867e88c31f7430983d107ca06d45ac87db1a2202b452983330ac606f402887cf058a01ec05b8da310364eb43fc8735124e1d8212cc7dd13ce328c057804519b21354309800f07a20f9400881b516b2004c00a8025015a294c1f183df0446096415b8c6500f611846d78da324ee4eb43238dd088c31f74057801307c60f4400789e7004a328c0228cd909aa0f7c1118259056e0054312849284b307243ee80ad14a606f402887d91a2608b41328c1906fe0b2c12c80b710fe24e440c439f8fba189498b86f2815f328c3ee89e7015a294c31283e307be37840578cd9006213541cf84610ff608a40f781f309274c5c24947fb8fba1f6c1f183df0c7e19fc3168637265a1bba230cd291a821f743128613097e354c24a8cf4873f1f743ed83e307be005c00c81971a6208849d686370c8219fa057cca3106e1f744f384610fb634440568a530666158c0de87d91a261f3c30d83e507be0f6454f8655273e01e400b8019015e33d4265839f18ca024c5ac85e90ff60eec1658c1926a231cc39780cd0ec62b2c491817f100204ec9bd47fb8fb61f7468880ad14a60ccc2b181bd00a21f3c1ef83d10166206c3fd87f9074221321cfc7db0fba34440568a530666158c0de80510f9e0f7c1e882c50166206c3fd87f9073e213649380dd0ec21cd418f40afa73e006403c8ca3153e19543ee80ad14a6279c41b87db1a220ccc2b181bd00a21f6468987cf012a025c5ac8c6507460b143fd80b3015e17f42688119139206841f4884d19f6200439689230ec51fee3ed87dd1a220ccc2b181bd0fb2344c3e783df103620743fc87fb124e227c3b183c70e5e0dfc639935118314e7e3ee80ad14a6279c6518de10c4a2a7c335861307c60f7c1e8939f092612e498b847103de0adc03982650441124e65187dd13ce1f6c68880ad14a6158c0de80510fb2344c3e78cf527523194379807f058a37446df80b30926122c40e8dc30ff611c447589c90b7a182a9d4c7dd07c60f440f782b7057e4e9e34b86ec9bc31f743ed861307ca0f8c1ef83d1003e006c01081b5045208845ac86430c6e4ea433f8d01081603cc67a807d1b45328e3ee89e7015a294c0de8051175e00bc1678ca319c634743fc881b016e02bc265807919ea102c9cf4d1d859e00bc3ed87dd1a220ccc2b181bd0f9e1894310883310de249c09380ef1a3a10f432a82090ec2078c39a93ac9a3b1f7430983e507a2102c00d8cf51a5206d403e8b5899471f744f38baf059e02b4529802f0fb634441998563037a014430983e507be0f440078011002a004c0da8b59194602dc40d87f910664ecc0934ca38fba189468e48378fba279c41b93ab09a213544e48cd90fba11843ec8d130fb64e9c688483788c21f6c3ee8d11015a294c1998563037a1f3c1f183df07a20b1416782cb18ca2ebc60c81ef194604a46978837001e004400a87fd056e37844968265275a088c39a86550ec14eae3ee89e708c21f6c68880ad14a60ccc2b180510fb2344c9db803119b2328c03993a79bf61cb46cfc3e919f5328e01283df07c61f740178baf1b3e08840e4803119b22a7c32a87db1a220ccc2b187d91a261f3c9d3935118e61cbc65182f09b3f1f7430983e507a2006400e81ef1b3e06d4632807b16b14e9e3ec87dd1a26186c1f283df07b20e041bd8375159631cc663817f26a2053400c81ef16b2367c03d8c6488c31f6c3ee8d11015a294c199856300a21f6468983d9019611841df838106f60dfc5658c73183205c4071930700ce27244f384d1276e00c40178cd9175e4d2454f446181961f6c3ee8d11015a294c199856300a21f6468987cf07ca118430085c10b7216f45658cfb139205c4071806d00d231cc60c89e70e5e0b2c9d3934b16b24eac3b18655276e00c40178cd9153e2eba9dbc1bd025202dc9dac8331252206a9d5c1bd124e24b43fc87fd1036227441b80b3078e064c09253a78fb21f7468987db1a22038c639872f14a6003c1f48cd90062355a230c7db0fba34440568a530666158c3e784612756006c0078019275e19549da87610e6a4eb49d353b581961f6c3ee8d11015a294c1998563037a01443ec8d130c260f941ef83d1124a24b43fb87fd108620dc9c68125159605c40d88b59276703c418b80dca76333ec0718c72a75f189431083e307be08a421e8ce2a75b1f74310861307be0f442a6831f1a0203d406e53ab88c21f740568a530c42184c1f283d1036a2d649d380f31a024ea42a48513015a1f643ee8d130fb6344467d80e70e5a05c472c81871ba94ea63ee862507ca0f8c20a8015081e33d40638cd913ce) (ReplayFast.packedGroup 6 0x1e3a057c7d90fba344c1ec83d10ee61dfc057410b814e03bc3ee862107ca0f7c085832d14a604d49d28e58865b042c3ee83d10c26029c07783e503622d643ec8d130fb6344430d80f31a020cb44668cfb09ea16ac34c8790865b1f743ed8d1102161f64689832d108633ec466c72d1cb1042e3ee83d10c26029c07783e503622d6409e8cc7065a042a421c7dd07a2184c05380ef07ca06c45ac87d91a261f6c68887cf0c42186c2b1833301e603c468080dd09ea152c2d587350e961dcc31888430e5e31cc31e937890870e042e087a7260a1d7a3fbc4f50a310cb61ec83d10d3a1a641b4410b8fba0f4430980a701de0f940d88b59030e02b41f183df07b20cb408589c908aa4e244f380571ac6003c00c92e31a4a08844938a52821710fc3ee844b021633d2196c0a7065a029c0c38dba865b03bc3ee83e307be0f641e8800f003600649718a53275e4eb40cdc63703331904318410b8fba0f4430980a701de0f940d88b590316061c056862507c60f7c1ec810b126a24dc49d88010fee1fe446688e70332003c00c80c925c608844f38a53175e347467141998fb21f7468985c1037602b43ed8d110f9e18941f283e3018a358c6d589e70016132c000860b09321fcc2aa855f24b9042e3ee80ad0fb2344c3ed8d1107c60f6408586a1050a30649bc8c730e5e39dc12b8d9482171f643ee832c814f1f643ee8d130b82029c3fb819b0f9e1f6c688893711a62f7405387f7108602b43ee8c651ad60044085819919f60fa466c4c6598ca1f7405683d907c6066c1428c190c4a0f9402a825713ce381400880c898cb1f740cd80a70fee24dc3ec832d9a2617043ed8d110f9e0cb25eec19b015a1f741f183d913922f741428c19183e01746c64bdd8336029c3fb89370fb21f7468985c10fb634443e788d38d420cb69c2937918e5066e196819b014e1fdc46987d90fba344c2e087db1a2218841f283df17ba0fa467d872d0ab6142406580cf14a6004409a4bdd865a066c4e48bdd033602b40088d6a97bb1f7402b803f13cd232631e83f8865b0cb4462c63d07ed226e2418c1f13910cb63ee832d0196226c63980cd26de294a44dc32d1113032c9bb432d8336072405387f71112210c3ec87dd1a260e042e081bb015a1f6c688862507ca0f8c9c682f118e60cb464889e6865b1f7404e805511363062178c72f065a0bc244dc1d5009e03849b7419b814e1fdc42187d90fba344c2e081bb015a1f6c688862507ca0f8c06489e7021633ec44d872f18e623149c68055183207544648cd919c603840cd48c9815a1f7431283e307ca03244f387d91a2617040dd80a70fee210c44d87db1a221cbc63988c5271a015c4e4810b1b3d23163ee810b19f618941f183e5015a03244f388c510861f6468985c10c420f7c06588c90272294c1f489c900ae13445ee846491371f7405387f7021633ec31283e307ca02b406489e7126e210c3ec8d13070217043e7862107be1e9c3d5889b019604e452980cd18e623241f489c900ae2f7660f8d2503aa249e0178bae91931f741f283df0c42032c09c8a53019a31cc31283e3015a03244f38cd919c606640ea80551831226e3b987dd0c4a0f8c1f280ad0192279c3ec8d13070217040dd861b0c264e340b58057027627241f48cd90336144c2d58f350b02342a0cdc7dd0c4a0f8c1f280ad0192279c31083df027234bc0188a5282171f7446987d91a2617043ed8d110e5a156c28487dd0c420f941ef80cb019e042a0ccc7dd0c4a0f8c1f280ad0192279c3ec8d13070217040dd862107be05bc69280cb0062042e09c8a52814f1f643ee8d13070206ec05687db1a2218941f283e31062042c63980a714a6158c1998127024a009406580cf019233ec4f3802f00622ebc66c81990392075460c805505960fa44e484d1119106661ef83d90601029e31083e507be029c09a93a51c59029e49280ad0fb61f7468887cf0c4a0f941f181091a02155405389e701922f74095804700922ebc21183311b1637dc3b0815f0335029e3ed87dd1a220424680855511ce213c3ec8d130b8206ec05687cf03320ee419380dd26de040c0958b590bca182c0d080a7014634920ccc9250fba042c63987db1a22042468085550f9e4ddc9d2875f0e7a041c06e410b9136213c41887d90fba344c1c081bb015a1f6c68887cf0c4a0f941f1872f065a249c52981990bf615542af8d0119b238b4082810b16b203741d083c7034201e406289e718ca1f7431083df07760b3c0508baf034201345ac8105257131963ee87db1a2206642af8cd90aaa34042fd8831124e294c196889b109e1f646898381037602b43e78d6b020a042c5ac80dd07420f1c0d082cf014a2ebc0268d2483331f743ed8d110fb2344c39780ad033236525eec0470092476a0ccc3e507be1f743ed8d111062249c529862117ba032c09a832d0fb2344c39787cf124a1d7c44d884f070206ec056862507c6057c0cd8d01020a042c5ac80dd074206641e38079014231920cdc8e7109e1f643ee8d130b8206ec05687db1a221f3c31283e507c61cf406e810316b21794305819b00f2028c632c0c513cd2f763ed87dd1a220cb43ec8d130e5e1f3c49287631062249c5298dfb17ba1f643ee8d130fb634443978e2d0caa1f6c3ee8d1105d20574056862507ca0f8c1ef812b0192279c02b89c9266e)))) (q (q (ReplayFast.packedGroup 6 0x29c3ed8d150086337432b84d30fba1f3c31283e31516108c4f4804105a6295446987010daa12fc15f888a91a71f643ed8d150666157c053865709a61f3c3108613122a246448b88ef125620d445b8761024e109c3fdc7350a52279a335c0a70fb21f6c68a804319ba195c1f286250c42184c1f183df07a2031c4f487fb0042007c09b81b514aa2d6c0188d291a9a01ec33582bf18d11fee05387d90fb634540218cdd0cae189430988d31b923bfc3fd8f190972123467c48d38fb218941f183e5018e27a402187dd0fb6184c1e884230cd612fc44581ef057d222e3ec8cf9014e31a436d8b588ff71f6431283e307ca031c4f480a70fb634540218cdd0cae37246a688d3013e18f41fa84711b1519ae3ee87db0ff6108a021c7dd0fb218943108613159227a43358485081612e45578043087a18fc4459316808719ac55786d50816029c3ec8ac913d2135c16981bf0fb634543e783e50c42184c1e880250022011402181b5176a29545ad86590662158c3808915122e24ac41a8761024e1cd4529488b850e2b243ee87db0c4a18841f183df07a210f431a868103de088415b888b15962e3492a8d39013e35d25c6cd41013e3602565c26508e201ca445cdbf24aa36ba335c7d9159227a43ee86250c420f8c1e88cf911162b2c335801f003a10f45ac82bf26b218fc9d34b598fb233e43ee8c690de601fc6e8466b8fb233e4565888b159227a43ee83e50c42184c1ef83d1026e06d452a8b5b00fa34a46e8802f0de62ed454f866b27512b2e44580a709921f6456489e905a606fc3ed8d150f9e0f9430983d1004a004402281b5176a2d6c32c807d0e0202d448c881f91de207a564c3e50c4a0f8c90f488b8fb2029c3ed86210c260f8c1e886d50db631a415f8ce503ea0074009802114aa329c95a888a955f1894309840b097d2a2e3ee87db07ca18941f180c7007e00f42114a7585a6135c0594a5381e6279e2a68d0493671f6c320874c9117153444549798b664a6249bc5231a09249e3ee87db0c4a184c25e84b90c7e102c33f48d3814e1f64312862107c60f7c115843d176a3d4c66e489b849e39c2445c7d91a9e222c682484991de2122445c0f51c61222634e863085e30bc45648aaf028629d2178c2f1165604fc66048579caa1bec72748439b16393c0af8df68fff390c77a834f1d591ff60a18e5e8ff31ffc42b4675a51e1c0a283c0a70fb6332432c8b8c85e3050409e8b5482170d3c11940af8c921bb2056c0ad12f201744d940ad80ae016454540a79dda0f64056861b07ca1f740538acb03061f6468987db1a221cb439793b0814f02b43ec87dd1a261f6c688862507ca0f8c1ef83d907a2029c077810b01924b8c4f38a53015e272402b8d25006200bc66c8baf1b2a1cbc63982f10d0e307c6c642f187c60f6498d81d51cfe19d49ab8284815f1f6c3ee8d1107c60f441ec83df014e03bc08592e314a60ccc2b1862507ca02b406489e70fb2344c1c085c1015e1cb43978cfb18e6141c1f48cd919c600c4692832d00aa032c9988c18815f189405680af0c36120c35087db0fba34441f183d107b20f7c05380ef02164b8c52983330ac60f9406489e702ba1f6468987cf1aae4dcc6ca8119006200bc32a80551bf633645d78c1907d24c6c076410b8fba00940858cfb05e2294c3ec8d130b820e0428387db1a22158c199832d019a2224639432d83760cb2178c507015e029c07787d90fba344c1c085c1037602b43ed8d110f9e1894310861b07ca0f8c1ef83d9026a4e9407080cb18e605ac42288490ff21ff4445893d05e21eac0e486a1050a226a283c0af014e03bc3ee86210c36184c1f283df07a204ec0d88b59027a04fc6638d0b0b5a16a43c6884314a6144c09a410b815e029c07787d90fba344c1c085c10fb634443e786210c36184c1f283df07a21cb42ad88d3027606c45ac813f1a1616b42d4877309da1e9c49d87f911aa141c06580cf0215234e3ed87dd1a22156c3ec8d130e5a029c07783810b8206ec31083e507be200452981350196234a400c55b03760ccc067832d82521b3c0b540af900202bc3ee832d1a16168405380ef0fba188430983e507be0f440078015036a15245ac8d0101e6294c09a93a5273920063ee80af0276249c4008cfa924f1f6c3ee8d1107c60f441ec83df014e03bc9718a530ac61f6468983810b8206ec39680cf11a705ac42287f911aa1422400c7dd07c60f441ec83df014e03bc9718a530c4a0f9405680c913ce02bc1968d0b0b421884309880111a600bc5d78a9f1bc219ac2a489371a0203cc5ac48d38fba18941f183e5015a03244f38d2500ae0fa44e448018fba0f8c1e883d907be03bc9718a530c4a0f9405680c913ce18843098cd919c600c46f08d490a924e6c6a0432d8fba0cb405380ef0c26176c67a83d107ca177c4698b58865b1f643ee8d13065a331c3bf8800865b15e41968926926f184c07783d107ca06d43ee87db0c424df400d801914a615243a693ac924f02bc05380ef02ba184c1f283d907a20d94950815511a702540da48cd87be0f4418b864f06352006057813b087e1f643ee8d13070217040dd87db1a221f3c1ef83d90b12236c4008841126a05ac3d380cb27410cb62bc87d90659042e09a8a52815f029c07787dd0fb2184c1f283d103622d640858d0b027e02bc72f832d8d32) (q (ReplayFast.packedGroup 6 0x2ddc5c083d907a20d941f182b91dea3ba41ef83191c5a3bc431086130f7a04dc3358c5e985b005c4664b81985a2e043278d8c985b30b45c04b6d98ae2db432c8c54996f14a46424c2d8c9e33ea5c0cb7717020f8c1e882b90caa0f641b487dd0fb60f7c3ff8c83186e30d432c865716ce48bc6164c8396ee39da617cd0b0fba32d436c8cb697032e04322864f24812e061ec83d106d22ddc3ee87db07c60ae45c086410c9a3d347a18e4f0ff63a5477f834f046a47c461d8c3510ee0c0c36b89330ea222a46874b8187c60f445bb82b907b20da45ce87ff19f62e046178c831d0d32162028c39800222a449987e2985f18bc31587dd0fb230ec61c8c350eee30cc22586c9185e1a8c7724c839c0a0a4c9054b8187a20f7c18c8c831c0a2e0474e87bd1a1632da641c7dd0fb630c461d8c37186a308c39d86d71ec12e061498ee896ef2e745bb9230917f1f743ed8b81117e320c32c8c84a3e33d34727834f23e12dde31784af08b2192c1ec83d106ca49dc2d080171d0e191c324925d1da218fc3238ee119f6191c32486210c26151c32583d107be0c643ec80dd16ee1de47788edd0a42326a93bc64b07a2191c1ef831907b20d9431f87ff24822ddc93b8d8d1d4d2dde325863f0fba1f6c63d8c7d0cb2065c5bb52778c8e005c92ed20d1de149066c68f4c97031f743ed8b7f1702195c5bc52319bba191c38e8dd8973b2e74901c3e307a20f7c1ec92ca9ea7325c5be865919312e765ce8ed89bf7188430983df07a2005c2a6831f026d2e766fd86250c2637dc320864f0c9a12dc7a992031739488661a877918c5487e3ec8c5318a248663bc877724cd2e761f183d11bf6193c15c86250c26193425b86411bc23ba47708c3d09163b425c7cb9b173a195c5c74bb38fb6476c5d952038c9e39da7a9c3e307a20ae43ee87d91bba37446e48daf1b7e49dc2458c5318a231343bc8d9b8df6366c6e641378fb604da756cd8d1ee130f63ee87db189e313432b8c3c98b333b436c8ce6826f04dc62c873b0e72309a62cc7db026e037439e8c589cef3ba4716c2931d0d241649989049c2f12142244e059ec20a4c7514dffa4be07aa5d2c657174937ee3238df79b1a33ea687c51b0809335e6878bad0cba335a6f0c6250c42367e007843c9b3718bc31587dd0fb21b24365845b049223026c6c71d1de1362e3c2877f0085359e3c1877d0085353e7a8848b1e0133be68592790ef233ba6a4c62b07e934be3ba8cbe98bf010c62f877f18752bee79487191e4126f636b89bd00fa2bea5decbbd0dae2eea692cbe11502015c4d14d159aea094474c4d05980a189421f861b09061f745fd8c0117761b6468a4c4b87c601e41e882bd087e186c30983d906d216b46258d25186232cc14c8d049a4b10fc30d86130b5a0f9403c934b0922341459180811865312e21f861b0c2616b41f2807926961f646808299092233d46298c5118961de43fe4d1d9b2209447a84d159b22117c7a84d139b36117c7ad4d11a50208ca685c6dd0db6029a682ce550b063d92680ce55069e3d9267ed2311bb133ee7b88cf98e2e3db24dcc9b913aa02044c34cf58fba2d0c59f86d915e9338676687191d89337e4e487dd0fb2337c36b8bfb0d4a338266cc62f0c4a184c66c86490971339661e8ccf0db2332a671caf3139d33760c38813810a0004910881299b31f741f183d10de61bb432582b6916b06ec067832f025120e60948427116a20e2663c031059601549db4cc185be0312653c6df088a30a63f6890a826f30a490c8c568083010409b4ca589d60b9c0634ca389b24c9a649c4e10b8a18a2380c7d70e01324627480c498eb0b1c37f4c738b9a1eda0c1c1c3030531a611b933298cb0e043d44c1f8c6a324a60cc63907e92f76306861109052ed62b385f309b618a25d7c60b271606825c6c1bb06e605040b54b598aae03cc0924a55837e015c2df816e93d306ec1be805502dd24de177906490fb000443e8144922b0ccc2b1860b2702049240ec56b02691fee7a182931d29034e9ae81e880871f641f283df0086005c310800f026e295400c80d31596184c1e88317194e384407a8d050a921534320922c81a7010c03c87d90fb6345405386250c420f7c1ec8b59126e33f42ad8b8d0cae196466e8bb5087a012c02680250ff627a452a81bf09ae02d4199881d122e20d409480cb01a624525c6cb5900861f641f286250c420f8c1ef800f0032005c6a6843d045204dc66e8bb5006a295249bc0430fb22e3449b8df7001e005c9b78d4d1c42046452a493796b22e3477f80430fb2188430985131e56005c7108549126d2e365ac87d90fb6345405386250c42195c32c8cdd176a011421e4b5b87e60fdc31c848296b3006c0214acb8fba1f6c3218493885e124a557c63b2481294e198820a93cf1934901491585f631d2469c47100e122d645288b89117033c2dd884c8ff7029c3ec82d105a62ed402589e88cd716842a340438fb21f6c68a80a70f9e0f9431286210c260f440218cdd09a6195c2af866b004a005400881b516b6222c6e48eff1c4222d452a803b008227a45da82d300fa0cc467c84bf0daa1c0448a891712561fec3b048b58fb21f6c68a855f014e195c26987cf0c42184c19980f31a0a153439a87611256245c45a842891171f6430983d107ca19ac00881b516b606e40098015004a) (ReplayFast.packedGroup 6 0x184c31f86470de63d2425c891317622ea42a64afd8c2618943358079097e0f949a58ba915922bf49058af51c9e061c7104afd87ca19ac03c934b0c5e18ac3ee8b6924a22bf424a89bd1c8e384c0c38afe95fb0f9403c934b0fb23d9472a8e291eba3d440c3879d15f9387670e8e86a43718fc90d522f840a07a270ec1e524ee191c29fd1d90c5e4d7c75641e5a3b218bc0f2928f0c86387409b853f081a4d7c4898e949c3b1cd4917453f8c8619248ec8137081a14fc4898f431c3a3d3295ac31917594a3e74381e50e6a18bc12391d90cd601e431286210c260f7c1e8831926da04dc2a6928f0c7e12fc5d68b692533168422c528f97524a064898ee0975b30943ed8c530e76313a0f2c1e5175a3a1a7a9c62f0fb20f641e883670f1e49742bc84491d1d2eb631f91d90cd618bc9af829d08271c747b241e58e6a079432492811d3a3a54685841308222eb2209c4091ea6104a940c64924ef19ac14e8ee883cb1cd431782470cd601e43ee86250c26194c37984b903ca3a1a92ed1d90c5e49263ec92438b3e1e3a5d8d1d907b20f4427f8b771727167c1b341e58e6a0f441ef831923b218bc310861326be4db42d08b770a9a2ea462e8ee10fba1f6c3ec88bf03ca1cec5d88bab17261ddc77a523d8e3a3a9a918c745117d48be1ef83d10631480e3ed8e951d46482c90191f0a4171f743ed8b6b189e196462652038fba1f6c39c86d718c147c60538c670cb22dca5cfc0a719ee19645cf4f5387be0f4474a8ea317661d147a951db8b4a1f8279ccf391e912eb666a87dd0fb62eb45d94f53863222fa209c66b00f219441e883e30c920afc326864307be102420988591d2a3d0c7a4829d1e730c6409b4bad971e2eb461e4cff9dfe12547a14ced99fe33b25d1cba31ec13bf636c8f6092271f6c4894bad8db22eb25c7c7dd0fb62e3a77cc7dd0fb63d4a748c62f0fb20f641e8836506c633ae2d2878e974b3c445d28f7090f321e47514bfd87c60f7c9214ba98c4a1884008843c97231f743ec8ce719d61a945fe4b719d16125474e4b699c0a2e44782491392262e045b8865716d12e4e5d4865717253a0e3ee87d9189a1a946284e779cee0a4414e8ec09cef4e8c74148799d16148474848598fb621e442c4e69880a38b68f788769c0b124424a8ef89b371e747844cfd9d160c347094cd38ef22ec25d2c5211e792e8e78285211e6121e63ed8ba310f22e925c8c48d1e3919ae335864f19fa006433548599746334c32c8b908cd719ac31787d91b36381442c4cf98c9a0f441ef83190c86103429f8c5f19f138763de80dd17663a541868e209c0b19346fb4de18fba1f64053877719e52166335862f0fb221646cdc79106c21f847434d7d880a1b7c683c90711552e863968ba08b0b16143e488df11de252a5cecb9d1e2133563ee8ce49907366c45549079242241a62cc15f153530b62c18448975b197467848598cd636ec62c88591735017e0af805e974f1f743ed8cd51a0e19745d34b9b9dea2dbe3908edc90b33b4432086470fb6320c0cb8de1185a1d4477a8cf910b23a1a489c7dd0fb62dba42ccee90a3637840cb862f0c561f743ec8ee117662e6c5d68859046e1b2c77286fb18aa244c7764859976618bc3ee87db048621645b74bad976618bc122885918ad2e6e3ee86250c26342c5d681e50db2168425b8b9a99f322fc7704c838fb6320c61687508fdf00043f7886a990719043238ee91d0e0f4428d862f07b20d9c1228ef51dc233e442c8c830ef2065c6f08c5490b3092431786d70df6101477288a7155e09ac4988e691afa21641018dfb8016073a67ccee10c5e0f8c1ef80a70df63b9455782231bc22eca641c7db032e37845c28c570cb619646564c599b7631641e883df0632336c7568c8301ba1ef467c487d82be21f26cdc921120e1b8266dcd8d1ec932ae7b085291c5131666dd863f18b131066208cdb1e1931066558c4098b30f441ef8319032e378400b8c5f117e4902624ccf7189e2d9e36c8cf0919b1f7462c8c488cd7480c1f183d116ce193c32382b90c9a190431787d90cd61e441a5878f0fb6188430983d906c616942d18d9b002e23342a487509b37189430984b70fba36bc6e48dd11b7e370c149848b1b36313267fcc8b0e7633a2670c7dd0fb633fc39d8c9699b73bf42928e12995714842948e1c97471f745d14b6796ce32aa66bc523190932ae3358dbb003618bc3ec87910f1e32ac66b83e307a20ae43ee86250c260f7c1ec831906c6169425b801718be03749228dfb184a48dc7924cd79d3a4d7c9244cd18b3e1c7c7484cc3890a0a1c3794cab8c9218fc1ef83d1063237840cb8ee1117e320e00b8c5fa4ba3a1a62ecbb31dc119ae3358ce098af2ecc3ee87db18aa1de45c28cc30cba32aa62ac7dd0fb61f6466b4bad8fba1f640f286d9175a1ddc5d34c419e72148c7184ba3974621e46684bb38fb6029c8ed8bb30cb6336a5cec7211df92db63ee87db16d92e0632c865b18812dbe6308b6f0cba30fa5bbc5a109fd19ae335801b1b7519ae3358b67803236ea335cb9d16ee0f641e8836507c60ae47748ef50cd6190477087dd0fb618943098c83170230ec61b8c350cb21b5c5b38c31032e12fa5c0c62f0c561f743ec8d8b17021de46318c5d0dae1bec6288ee508961b225c0c62f0c561f743ec80a70df648f4772466b973a))) (q (ReplayFast.packedGroup 6 0x54114404183ca07cc020453f9d923d8414c8b84808307940fd91d90cd601e431786250c260f8c1ec83d100820adc5c583650a7e12fc73b86eb16d22dc494c886503cd1bae3ec8c3118a631443bc8ef48a7f01045c58afd0caa14fc1ec83d106ca476433580790c42184c3238b3319b215341f28b770ffd14fe5fe81e487cb0f441ef83190fb618843098c5f0a9a037463b873918f901068ec866b00f218bc312861307c60f4402084bf057e091c1f28b6916e24a649b643e58c5e19ac03c83d107c6010415f82470c26189425f91d907ca14fc375929906c23b44436887f036a054408784fe90db1904335807907a20f8c15f81e503f61f645648ea31e4a3dc46298c5103ce1ddc4368449112e230a43fc3d107be190418c8507080a22b4471886b07a20f7c32083190cd601e41f182bf175a07940fd87dd0fb621fc4f289e10e7649140f48e9c90ff19ac03c8a8a8dd70f441ef853f0c820c64317866b00f20f8c02082bf048e184c31284bf26da3a2c7518f530a0e484229fc62f0cd601e41e883e300820afc12382430c26189425f81e523b21f641f283df044608a45a08aaf04ca0754062853f26da4a6402286eb18a6314461e8b888dd71f743ed89e1053a2cb47a1453f80f20f441f182bf0fba3a7474a8e991d4233d437d91e700f6277a020c1e523b219ac31787db0c42184c1f183df07a218fc323822906321bac5a08b3f00824a645fe8c5f0a9a00f406e89c710861ce429f8f0c90872c4403e89c4808318fc32386eb16822cfc1f181e507be088c11483d106324764335862f07ca188430983d917fa317c2a68041007a13fc43f845524ba2ec4122826503aa4c1c072884290ff4764335862f0c36184c5a1935f0b59210e75687db138e03741ec83e50c3605fc43f873910862a6a5a1ce8b091a3a3a5a0c1e50cd601e41f2861307a22ff40da4b3f87c607941ef822907a20c643ee87db07ca18843098bfd18be15340208045191e32345878a31191631fc07986571c411bae323863f03ca476433580790c5e1894310861307b20f4425c86eb24ba091c1b38b7717fa1532596cb2d00f6273c32b89de965b2cfc32b8b2c95933a8c14e8f6093cb2d0c03d89e293c32d0403d89e090ff0f641f2861b02fe1f6c4f289c70eb61ce443f8e5918b236524f2c73b0e8a2d2c03e89e48a0f1f6c283921701b9141e39c8745191d0796335807907c60f440f285070c8a192c15e8b8f15924a025c7c5070c9619140f2866b171e141c32886130c4a19ac03c864b097e47643178ba925322b245b48afe97530f641e881e517160d9428386510c26189433580790c9612fc32787ff185e47b25c7cebb05323d0a283c1e523b219ac03c83e307be0f4415b850717162bf432486430c9a33e473b8f389717476431787d907b20f443c8878f0b460d8a57ec66b171639dc309862500f212fc1f183d1056e476431787d907be0f641b28afd25322da46298c5118622e243bc8641256a3dc257ec3d907a20d943358b8b1cee184c3128079097e0f8c15b87dd0fb61ffc6188c35186e30ec67f8afd0dae1cec90d4b8b8c7e3b825c4ce4f1d292e167928f71243e3b2257ec66b1cee2dc40f5886590ca24cc43b8afd1e2212547b24afd970a0f641e8836915fa34041a784951c8d2e1675884951d812bf673b83e307a201e415b87dd186a30ec36b82351d81141e2838afd0c9a3bc257ec3e307a207943358079056e141c5998e77122619548ec862f0c4a184c25f920b16d2497494c8afc9667191c778450787c60f440f2866b00f20adc1ef87350632141c3248e771226103409b45078e6a19540f2866b00f2476431086130ca63364748925d0a0e1ffc5bb85a10a9a263e087815a8a0f079433580790caa1cd43298cd924ba3a441e883df06320f8c15b87db0a0e2ccc5d48913117e2e144c7873b18ae196c6564b338a0e1cd41e883df06321f6c310861318be153463e87391df1263e76682911d4d25ee1b0879083cb07943228ee103ca07dc0f28ac907ca19ac03c862f23b2079432886130c4a192c25f8aff16d24a649a584550fba090c4898b8900fe02044c789850cb625ea564c6510c8a18943108013087907960f28e868a7f123479241e58cd601e41e883e303ca0afc323853f23b218bc9af866b00f20f441f181e5057e191c31f92410cd601e41e883e303ca0afc32383df06324764317935f0c9218fc37587db0fb20f941ec8ac918ba2bfc45f873b1dea3b442468ed908aa4a641b3934b048a315c5c489d30cb6334c5c54ac98cd601e41e883e303ca0afc32383df0632192431f86eb0fb60f9431086131752153462f81b515923be406e8739191e271e58b807d138d274e599807d13a52bfe3ee8b8f15fe197432c8cca95ff1f743ed8cf10cb63332204d23110b107968ec866b00f218bc3ee87db07ca090c0f28aff0c92190c3268ea31e923d8414e89130812482c2488f2508aa4a645c4934b137a47c257fc1e50cd601e431286131c3a2bfc75186470c8212fc5b8920b1d292bfe70e81e50c5e091c8ec866b00f21f743ed87d90c4a184c9af936d15fe12fc94c8b6918a6482c6288e4f0c82108c7868f711e4a106c3bb92649c9f19ac5b491d90c5e4d7c3ed86531dfe3d0c7a68f190eee112445e89331152219420292330a360c0c3a84aff8cd601e43ee86250c42) (q (ReplayFast.packedGroup 6 0x1ac2639c44518db106c634c45b07e931963f191ef080531760b8815898b3117c2224c578dee15e470b4c4b891a101261dc68911cd20e62b08838986f06ec9a64c3183764d4a617c39d268d26f626a8cc68dbb1b744de4b59845a312a48ac1bd12292c462db930c875f0cdc1d749438daa2c42445c55d111520062dd880092731f4c6364933a66a4c92498c041262d24a60dd92949243010492a47558f2a1d5245ac55d1169247e3eb8c74923b33840534917837a2d62484c7d318c923fe3ea938491eb0aac9ca48ef8fae4e5a471c0412751237e0dd938c914b1f6c9aa47638faa1d8a3b0c7d50ec105b60dd816c82d706ec0b54169837605a20b7c1bb02dd1f263e887c88f971f443e547c58fa21f123e3c7d10f8d02c60df80b08ebf1f543af40b7837e02da059c1bf01651bf63eb86fc8e071f5c3814129837a04a2091c1bd024504960de8124824306f40904127837a049a3d3c7d30f4d1eae3e987aa8f531f4c3d446ff8fae1bfa44ac8a51129212e452884a916f23bc46f489791de22da42ac8ef10a91fce44b87f2905b225c416480f912e203a404c897101120ae471882a900f238c40348c7922e231a443c917110d220648b888091b324a446c48d592522352459c929116523a649c88e891bb24e446e48db9286236a41fc909107d2096484882491e7248447f480d92422032478c93311e92016499880491d724c44794723923e1c8a474c91d0e45182e478860a91cf23ac30548e591d2182a450c8e70c15227e472860a878f22841e347df913e0f1a000c7df00011fce3f980008fc71f8c0004bfd8fba010437645858fa617743bb85b50b0906760dc819c833f06e40cf40b5837e02d20d0c1b903412abe34d8aae97631a6440a4bad8bde328a5d4c7d918e52e963ed92f2973b071c6604b8f838e324240ec1c510392e361c28c6894eb06fc53a4b8b8b6e2e325c4c7d7270d0e7e020839e8a8b01042a24b85867a4b6a5c1cd0b24f103260e380c88187071c06140c7838e031a0bfc1c302fd03160e380c482fb070c0be4181838606020dac1c1036906c60e081b08e271f7438947118fba1c42387c7dd0e1d1c363ee870c96df1f5c8eb4139838a04e2099c1c5026504d60e2813496971a3c92847bb8fb21eea3b8c7db0ee11dbe3ed876e8edb1f6c3b6476b8fb61daa3b4c7db0ed106be0e081ae836707040d947b98fb21ee23dbc7d90f6d1ed63ec87b48f671f643d94b43838e329241bc041106d26ce1558eb09147192c5c1486f925221ba44cc3c70c164c4c45146eb91320f1a260c3c7114a228a05cc0b900e512ee25d91ad0e42463225dc71f0e3a463a160c4c10c2212ea15dc2bb079a0b02155ced123b22b245b7869b0fb21e3c2cf82ab00822d2c375922d136600642bc851b16851ab612486ac96df47a46fb869b23b24d7c743801d23b237dc34d935f0fb21e3c2cf8e870c4a1bac30984b70c420f7c1e8854d063600645b38b110a0e3bc25b3c6130c4a12fc7b08dd116d2141a5a0c6331b363c024efc5071a1604da442c943110922a6778871f1db920ee8f7885a85573b4437580410fb6189430982ab13be1d3428d883b0d361a4434e84b7245a2d2c00c8b11080a22a449988bd1dc23bd47728b410df637825a5c6eb1dd120ee4ef82ab0fb601043a685410a361bac3ec8ac913c21e3c916834b06c215e42cf801910762d0e5888405115224cc45e8b4188923b6241dce291caa37445b48187080a052c454893310752b2677a87191dd9277e15589df00821f6c31086130e9e1d342a483151d0d25ee02087db0e990aae3ec897b0d3a476492191d912f61a746c689df0dd6189430983d907a23a9c5648367048e091415584bf168211524bdcd8d13be1bac02086250c42184c25b8e87168625ec00c8b1119f61a6c3188ef1169600742a64b4b89f60fb477085070fba1f6c57f8b3f03da233461e873916cd25ee5a189df1b1a3a1c31286eb0c2612dc3ec801916222d2c34d897b1b1a18943758613096e277c7438b4300322c445a5869b0fb2186c97b4b4b8c42184c2a387dd0fb63dc47a68ba50a0e33a44668ce70cb207b45cc4b438dd647b2283c5070fb633b25a0c04107c60f64237847125460a1259fc7db014e33dc32b8cce96671a441358244965b37642948da296232da42458dc295931a7437586250c264a6400c84be8fd71fac00049df9592277c3168aaf1de9073610181cc95fb0d841234ac983c601046c6922d16dd1aae3ce86aa93bf078c4ef8041245a1d543ed874f02261d32557c7e113cb0d844f0c7d90f2122b605387dd0fb222b24efc8650d3637da456ccb50ef233ca43fcd8b19dd21b638c8f348dd701045c1886d0dd61e56020922c8dd71bac3ca48158fb233aa3cac04117063a1a375c6eb008218943ee86970dda184c37782b309721e545ce869700821f7437686ef102a21b23aac0410fb6188430983df07a20c5c2a4875490db01045c18e870d2e189402087dd0dda184c37782b309721bac6fb87958fb20d848ed879490cb010431846eb80822e0c7438ed100821f7434b86ef0dd61bb440ac287090a01043ed874f0e9a0c0c28d8dfe8dd7189402087dd0d2e1bb430986ef056612e45c186eb1d461f6491e8cd10f1d1bae3f08df68cd7238c40a44098a5210120f2c409176501061f183df03ca0104321865103e7) (ReplayFast.packedGroup 6 0x26cc735824d1b0121fe14586330fba01043ed867f169614fc21d88ad0d0207ec20d862526ba184c25b82ab167e23345cf887f0526100469e8d79115e000c3f9487f8fba1f641f183df07b20f449648d751a72000c20088a71156200c8f587e5006e1114224845b00b215e436482330d1a21fc7534b9f919a4d7414586330fba01043ed867f08361a040fd88ad0a7e2d2c21d8b3f0556189430984b707c60f7c1ec83d112424b2490f8c3d1d4d23369ae828b0c661f7402087db0cfe106c34081fb115a14fc5a5843b167e189430984b711ea30f44664b3f8fba1f64685848b13663a2c6a08d810006079c4358867100e1fb48f58037046208d412480590d96111c3468d8b26d12bee248848b1b7d2af673b892093c70a641498dae919b26cc47a921f1e2114fe3ed87dd00820a2c31986810cfe14fc21d87dd0fb20f8c1ef822108fe09dc343453f915a1f6c3ee8041051618cc340862526ba184c5a584b70fb211fc364868d003214fc4d98dbf1e22381414c921e8a7f189430984b7055601043ed8621091607c400e874f0a9a2334283853f1659202640488ae915b0f641558b4b0516278c1f18abd04f61f7431987d908fe22b43644abd96960a2c4f18e6d05563ad43ee862526ba184c25b87d90d0e2a7c126847f1b092a7e3ee8bbc93c70aac75a87db0fba0104319868103f61f64488821f1d1e351414981e710d6219c8f589e30d0e11fc6c28a4780061fc24f1c24904610a2e02086390c622d2c14588ad8d1a2bea14bc68912910a2e9bc8b4b0c4a4d7430984b70c4222b461f843d05161244245937a851718e402092d3153e1894310935d0c262d2c25b88ad187e10f4155828b002639dc0078db285172a7c149862526ba184c5a584b7170618844568c3f087a1f6c14580130ff63a9c3ba8b9e85170a6414582970c4a4d743098b4b096e2e0c01282ab0d42012c0268b3f0eea029c4f18a4709ae014423f80b5139220642de92ee948f1f6c3e7861b07b2029c67b89e3148e06fc26b80b50666158c40d881f08c20f1c09483810196060c55e4b3f804a4e1a54fc62526ba184c5a584b7115a30fc59f8a9f241539fe1ec83d106c930f6312935d0c262d2c25b863905561f743ec868d26fa1b243658ec508fe39fc8f34b3f8c4a4d743098b4b096e18e41559380915b18e45a5862526ba184c25b82ab083622b42458b3f187a4e0675d921f26fa3d3259fd35d05562cfc75d87fb05324e4a59fc62526ba184c5a584b7170622b4245841b0556108459f93810eea4e1e7668d5f05324e160078ddca70318e402092d2915b106c31c862526ba184c5a584b700823bfc9c08c3d167e1b6496982ab07b20f44788836511594e064d987dd0fb2342c6308657014e318c9be87751e214df63ee87d90d1a1b24365845b04924df41184c619a161f743ed8c610dae319a9bec7d910f61fb422385790f1d4dee0078dbe8ef71dec3c08042a6f34d747744bbda6ee2ef45e053779a161f7460086d918094dce347847508a933564898d0b15fd30fe3ee8cd51a1630fc36b8c42a6df1c6478841978032065a5a5c63916954db631d8630a6bf354c7a182051d3935369af8d4d040634e29afc201040e3a529aec0410fba1a2c37753578e5e3d729aac68b0dd91f0e34784548ebb0b4c26b83810b8206ec49e89190f521eac37f87030eba1f0c1e35353837e239c472937f08c202d41e08128a6a305f40c0838d01d14d361c38180a697170c2d6534780420aea99bc04d068604e299ac56d0aca1062998c5a309f94cb661c8400a64f106c3414e218916111270fce211c3e0f9a992c9070fca47ac2488299250208c298dd26904654c5e0af8065262720343f3489386a6161c45b8892a61b18fc31853078b4613fa676c24919d94c163f5883f028d4bee1c582d507cd36266c48d8707cd4bde3ad8664a5e749a411852e389c61c5296dc43104514ad62b88134a52b0b84388528fa5f61f2a5cec4e51739018e12880629dbb3b744615281888a1a9c36f52798fea243293bc43b25e149962bc84fea4bb140427e5255850e08d2928c4fd09f614c48f45245a3f6073a921c7990f1e0e243dd5241871e1eea91ec33b0ed947b691e807098e713f427d83f30b2e47b2190c48d18e50c7619083cb063931ce6398400a47b0e4413e523182860212916c635085e0fd290dc51109f9485e28984fb09fa0fcc298842b23d148462bc851b09fd47c61a2876ca3db159c2a651e98b1a165c31451e5a4563ab28edc0bb00dd475e00287ea9ea713743884f398df6198a79ac155038605dc3144f198cd621ea770c30d03d53b763fa82309d630ccc44c4ead84023292750c29904613a4626c83f49c9f001c3f84e4790aa0f1a70ed30f128d385e14881ea9bef47941184de18c6a4bc41fa85650b9618a26cdc5690ed9365631a863099ff00243f84cfb852208c267ccc770f9533d61c792c299df10842014ceb8c7a09246758ced83f60772675c45b0d4e0fd420d866299d31234908844499cf046400280fd10521faa670c0050fe5334e1ac8cd299b313940634cd386be0f9a668c2f503c1333e1a58232999b11f41fc4cc7800a1fc2660c09f00c532d61278cad840e329600381ce99470b1c12c4c9187261eea63fc287046131f604f80030fce20340314c7791da252a443c29f110e1f7a63ac25108be))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c3ff82f917c62fbc5f48beb17da2f1436b9356974f11c422a43e5974e15041f24ba780821f6c3a683e58c5a1f74312801f07ca00741558bb112610f963169249055601043ee86210c260f7c1ec83d10032005c5d8831f0a9a1bbc27f85a106d2317c3ff83e501ba31ec77e8c22969726cc155828b0fba1f6c3ec83e307b209f4735824f182e1c963928c14957b189422d8613097a111445e8905174e1bec9908b4b15792e9e312828b07c60f4415e8613097a0f645d386350c7a3aec738827d049e2a7a5d3c62508b60f8c1e882bd0c2612f402087dd0fb62e9c74182991d762b2c33f89b3083631525d3c6250516116c1f183d1057a184c25e83df07b22a7c13e8ba71dba3aec5658911136614fc9644ba79cee0a644888eba842b116c1f183d1057a01043ee87db1d82374476e84451cee22ec9158ba71e8618d448882150d0239d46a981fb19492e9e3128613097a2e9c6e88bbd1eb9318614586250c360f8c1ec8281090634147418c611b220a646bc4c6188be094466f8ec0977b1f743ec87170e36307437d8491240e2ef260ecf6113ce3cc239fceed174e1cfc60e4c55891a498a60ec0410fba1bb434987191de91cfe39f8ed9083a19543128613090a12e460e845b24c5307631286211b3e0fd239fcba71dda01043ee873f0dda1a4c9b7473f974e3bb476c848526de01043ee86930dde0a1c39f4ba78c4a184c25b8eed1db248845d38ed096971f743ed8b4a974f3ba43ee87db0df6122c5a5cc5519e1219637d848b199510765d3841d0d26219239fcb4b1365107639f861305560f8c1e8841d0c4a12dc7748f3d17792e9e60e8ef48e7f307439f8ef496ff09940ee473fa3b2279c778804125ba107420d865507c60f7c5bf8ba718c2357c6848bb30e7e105442c4d5f8caa343457f4c618fba121463086f3003600846abce771ba12e9e32a8d0d12252dfe02092dd26b510765d3841d0cae197402087db07be0f445bf8c6398c61d3a5bfc6550fba0f7c1e88319003e317c6868b7e9a8b010496e4d218e6e1f22650c28b07c60f7c1ec83d11eb639f41278ecc974f008420e47958e6a1f2237ac6f50f2a39941288d708f2b093c12b8d78883b47643ed8041083a2e9c3a787d90f2a15e43c982ab07b234846509331258d34865d387d90f2a15e420e878f0d2601043ed874d0a360aac32b8f211e123d74210848b1aae35f40078abc9943107402087db174e1d342a087d90f2a15e43c786930a361d3c18186571942384c3128613096e31542898b691be6339c9044ca18c4a184c5d387d90f2a15e420e878f0d2612dc02087db0e9a146c155865708361f741f183d10842328475a8f1d1a8a003c6e182bd12860a646264ca187ea116c6748ca109163152650d2011ba131563ee87d9240d2e9e20e8c1d083601043ed8f291e2210846af83f508b61d3428d8ce92709107632b80a7183a107439b8f70883b1f643ca85790cae029c3c786930e6e189430984b70cae029c3ca85dd0abe30743ee87d90f9e34847928f0d1ec248dc20e8ca119e6116c2da8ca711da0e944a587c88f2b195c0538c1d00821cdc62a82ab0f2a3dc47928ec91e1a10846ad863119421a4c22d8f61246e329c14c800f1bb11e5602087db0e9a1d3c32b841b23b21e540f88ba709ea0fda6a0c92312821f2262ac657014e1cdc20d8d411ed219543928c551a1b0f8c1ef8d09802a39ca60ecc1d014e1dd460e87730fba1f6430d86131a1a169c6844e7f833a1fe43054d0d983a36343ec87dd0ee634346b38cc49a1b279c1558e7e9a131dec6844cc98eea029a60ec6571a1a307432b87730fb6359c3ba8e7f1991307602087db1e5e1a946b387750c62332411d8c1c9e5f0aac14587210e3a3cbc4f38f569a1b195c20d8d0ca4430a2c7724d0d8fb61f643b9804107ee1dec6c68d0d24421d325b9cb7319871f741188cc308912e6e3ce8f2085172e6c1454b4b8fb22d2a91ad2350889482e10181e696971e3c3c885790696499a145c28b07c60f441558b4b24163cf25a5cb4b05161894309937b812e12e29bcc00324d14d7617781d0a6ab1c847a652ef9e8a1c5c38d8f4913ce3caa4f2c2ab13ce186c30985a713ca16a296dc5a323b1488630d861309ea169a90fd26111f5482e02087dd26a948161b08b32a3cf1a2c3184edd9dba11127b6c3e307a23cf69c782bc919b23347604e8f852e1bfa5d8c0410fba0f8c1e882b9056e12bc37649e187b20f444f08bb106c538160c380849b0b01043ee84a70dd936061f183d1003635d601082be9a83279c8ec4d3d840607a269cc29d03cd33de34886390c61319e348826b0485318e2a2831698931c5c38d8f7113ce3cf2621c7dd0fb2488261fd229114130f6902887a977b31843ee87db18910a2e1458b9b8c720104318868d177a279c5cd4bbd977a18e402086310d1a3db45de871d1ed12ef631c80410c621a3438c87171ee12e7e36b8c6296e7362c1194b1595961f6c63380a707c60f7c32c865716e64b6c6214a35946a03cc58a4abd9d8a0a646ea48cd9d9a1ef476448ad804208823d0c2c7123e243c48c891b1282130447687a10f950a2e145937890ff1fbc0f4453f85562da455e428b851618cc3ee80410fb619fc20d8b4b0c4a4d7430984b705561f641f183d9115a14fc43f891104f61a1c54f845b119a2cfe2459262919b) (q (ReplayFast.packedGroup 6 0x8bc37782870dda121445182b31c7a36bc92d92571c111dd647e88ba8e4b094476e44cf8c4a184c1f183d1097a0af454f422f8c6a18f4644822e886300349ae422fa44210c477486fb045e18d497744318c4a029c30987d90fba133c2188cf3097a006c11744cf9dda4884117879d189218b43ec878f099e4b6c3ec862d23e61e42267c7d90c5a1e3c05389e5247110c611792211dd2133c248863508621bec00d8dc8886308bc00d87750c6a3ba42678491090a08bc31e87dd0fb636ac6e48dd50d520fb421887251a511dd67748d0b090a1dd4117477ba61e23923bacd8107c91c961038ba117551aa66c08cd4899f029c1178f210e361c5c78a89e71e4908be3ec862d099e1e441a58ee90d52342c14580a70ffa488431e877b049e08bc3c7857910f61fb440a83d907c60aac13e87750fba1f6c31a93911e421bec392481587b20f8c14582ab04fa029c3bd87fd049e1dd424584470d462d2c78447fd85563ad424589b28ef739b42458e6a8d5318f41ec83e305160aac13e80a70c4a184c25b92211dd21f743ec86a9180633cc37d86350ff91aa631e83d907c60a2c155827d014e189430984b724423ba43bd86a919be0fac31a8aff0ffb151475d477b8c7a0f641f1828b055609f405386250c2612dc7748f6d153d133e31e83d907c60a2c155827d014e189430984b724421f641e884cf1cda3ad4794824f0ef6300c602877906ca2f8a3bdd221014e0aac2678eb50c7a39b41278f2907b20f8c145827d1dd22e6c3bac7dd0fb21dea267c63d07b20f8c14582ab04fa488477487dd0fb2133c2459369136639ac12787750ef7010c36b8c168eeb029c9108ee916822cb49c844cf8c7a0f641f1828b055609f405386250c2612dc9108ee90eea4ddc5c18ca10d521e7466f83eb07de2bfc26747758c7a0f641f1828b055609f405386250c2612dc91087dd0fb21dd46508ecd180630043518edc8eeb0aac1f183df07b20f443bd8d6724ce4b2a37ac17100e916161f183df002a22b22a2c28b11363cfa209cf57049e39ea1f2c0430fba1f645cf8c50814f029c1f2841310d912a60b880ea88271c841f2c7d90c5a0f943c78ef487cb0f9405388a887cb3bd43ed80410e9e1d3428d85790c5a1f643c883e50696104c1e8830307be0c5c70880191c8636ec0c3814b25f203fa209c62d0a8a0aac4f043e58c5a2052053c28b1dca104c05386fb0c5a49245f286fb0e3218d47a240a78eea06145de86f50c5a49241ec83d117da0da4053844b07ca06145f6862d24922ef43ff43e585161f743ec83e307b2331465886a9183a2fa2053c18517da029c1d383e50c5a49241e88bbd07b206145f68369014e104c36a86f50fba0f8c4f384a9119a0af44988299188630d43fe8c5a87cb13fc316924907a22ef41ec836907ca13b421f86210c26153439a87ff014e1f743ec8cc50b0a32ea3bac6f507ca184c1e887751392215c5958bbd0c5a49241ec83d117c21f743ec8b5707b20f441b48e5f0ef22c9242bc775177a104c36a862d24920a2c3ec83e307b22bb46118e5f1c7e215c31b8e5904fa38e43ce824f15d5308e5768bed977a18b492483d907a22f862d0936695db1bd41f2861307a22caa4e4c775177a104c36a86f507ca184c1e880a700861a8c4e4844b15da2cae04a81b495db029c02186a313921a9414583e307b22bb413e828100da18dc0aa88568eeb2ef41f2862d2492184c1ec83d1027606c41b487750ffe2caa3bac62d24920f445de83d902760da41f286130362104c3ee87750ffe2c923bac3d107b204ec1b4861303621f6437d8be50eea0f441ec83690fb22f84594879d1d891dd61a7877516512f9631a8f4c977b18b49248ef50e3a0aac4f38ef0976319ac0424b2d8df63322498c28b1b9a37746ec87bd00861e746ea44138dea18b42098bbd0c5a308c63d9249051601043ee87d907c60f641e8836912621bbc7a88f651d82340431e827d1cea3d741278bec92632cb437a862d1846492414583e307b22ec4665863d04fa24c42578cda88272cb437a862d18464924276828b07c60f6403c8be508262ec44988c1d8c7a09f2498c62507c601cc00980c6882701e431680410fba1894377841312612cb637a8ca50af218b46118c7b090a0f9492483d907a22cb403c8be506d23074253839f050e1ffc1f183d905160a043128079018a186c0c08d0924b639446b68cf11c7d34261f183d905160a047128e0d1ad633c61288d24983b0f8c1ec828b05020f441b48613036238a472a8ec11a3a061c6808ae097cb18b492484ed05563614209c41318392cb637a862d165a2ef61558d8509523742596c62d184631ec37a83e524920a2c310861307c60f641e8836905022ef466d84af094e369c6d98dbf1b9a37746b1854d069e2cb41288be4977b0f8c1ec828b050218b492483d1184631ec1b480410fba1f643ff8cf117621bbc7a88ec11a3a2ef2678c0410c5a1f7466586ef1dd1332e3ed804103ea1d3a652c62d1846115a63dc5a108ad308e37a844b07de13f25f7c2351e3202125f6c79d17d92fae3bb8b2a8deb18b492483d907a24a641b3862d25322ff4924828b07c60f6431e8ba7050a091437a4be19ace3b325decbe917da1a8c5f043e58c5a49241f29299003e0aac5fe828b0c7a2e9c37ac6f507b20f8c145827d07a20da43ee87db0fb2) (ReplayFast.packedGroup 6 0x1f941198cc3069615e40ad87fe826f085476c80a70e7e065c02087dd0fb61f643128613096e04dc3fd88f50d0219fc0fd841b07ca100445591eb0fca08cc224834b0af2362c3c98ea687cb08b48ee8293115104de3ee87d9026e314210ac0a70e7e3b6402087dd0fb6121437993910d0219fc0fd841b042a3a2c47a927c842b122c456419785161f7479f8f01032e12143798d4e832f029c3ee80410fb619fc20d828b1d3208b4490840126d622ac377869323d61f945b98f5a8227011402182491db208b4053828b00821f743ed86250c260f8c1e882b709720e7c30d823110ee21ec8f791e10fda044c340867f03f6106c45183e515f604dc2008f00826f3b743518c4c8227029c39f8ed91dfe0c846e44045845a0f641f1828b008609f41248ed9014e1894310802100260064488873f1dfe10f46e4848d008a0a1c6348edc808b029c39f8eff1db23724246828b1e7e1894310843d073e3d0c55e83f48087029c14586250c260854021804500421cfc25c811303ba24440f78dc91e7e0e7c5b48f4305323a0a089c0a7008a008439f801d0086085402087dd0fb6188430985450d0207c40f781130e9e1532089c39f0c4a184c25c87db0ea2104c4ef8b66808b010c10a822d014e01043ee87db07c60f7c1e882b70226146c0cb80450d02151439f801f12f60c7c209813703ca186c20586f288270a2c2094045814e01043ee87db07c60f7c11080450445065e1f180a707be077443680a703ba044c116804307c60f4415b82150516189430983df0e7e12e41cf861b0b0a08a40cb8f011b7e2da474141978226146c02087db0e9a029c3ee80410fb619fc021822d07c60f4415b839f0c36044c28d819710f22e8c4a189208b0b146c1f183df07b20f44008821f12f6387c77f85291e91044e053858503ba07ec08945858086085405380410fba1f6c2c2873f0f424a2c2a24045808a19fa2c2c22d07c60f4415b87dd003e00542c287a10da6186c379841525fe2162369c913081e2db230dc22d13c6355a089c3e3014e0f7c0ee886d014e0774116804307c60f4415b8ed905161cfc1cf8113043e372479f8eff0ff6392c6744113845a010c1f183d1056e0e7c31286130972029c0ee80410fb60f7c11481130c361d3405387dd00821f6c33f841b045a0f8c1e882b7073e3b6414586d3060607a406988671e0236fc9928f048da708b41f183d1056e0e7c76c8b6705261e7a30dc28b1d3236bc5b88b90832f18941f18043018e08b41e882b7073e0854053828b008218c427d84ff0d3e0fa42d180730fc23452089c621014e010c01181e10c2604240898547045a0f8c1e882b7073e189430984b91db2029c145861b07be0f6417d851307f2039c2418171032e1f8474c8daf1d3a2dc455e419796b236ea089c113106d010e10a80a700821f743ed86210c26006400d8017001e1cfc3d081dd03f6065c369867f0836010c3aa854c80870a2c3ed87d907be0f444bd831f0f9e2474466889b1d321a9402187371a0523361ef83d112f60c7c48e828b0fb23c0467e86a51935226e90680d28f9f3a8c7868c5f01a51e8605380410fba1f6c1f183df0a8a0884340479f814e1f7409b8ea31e1a248424286f3246d1b4e00b801b0a3625ec62080a703c20f7c1ec87a0842b3b6411680a7051601043ee87db07c60f4436981dd042a006400d8017001e065c33f879f050e0ae404b8093011208c45fe887b0d261fb43e7851b26c6310427d84ff07d215e403984471b1a344a3e7c62107be4ae402087db0c261f3c3a7854d15ce30446068a2117b603c439d8e308f9f0f7c1e883168f3f0854007801b0c42029c3ee80410fb61b4c0ee81970cfe106c1ef801725721cfc00c81fb03c2226c46686d50dde1bcc349809501161d54310861307be0f641e8854d063e1e7c62087a189f6144c17d479f8fba1f6c3ec87cf15ce26ac6088c0f181a302c5108bdb03720e9c2f584d705a6158c199929101e21e843cf8e34919b189430984b711ea2a7c456ce9d1c5222a645480d306060c3441b8f609153146c4bd8caa91373b643128613046221dc8f0889b096e2a7c451c1e71d39226e5e087d9177e0a2c02087dd0dde1bcc34984851dba48647258f5a842b029c36981dd07c60f7c10a802110db005456582288da708b405380410fba1f6c369886d042a36ac010935b002a16147318d350d020a44738820516b921b605380410fba1f6c1f183df0032006c007873f04421a0473846d3814e01043ee87db0fb20f8c1ef886d0032006c007873f04421a046a68b650da62d8a436c22d014e01043ee87db0c4a184c1f183d1042a008400f935b002a16140da80c70d023534567899116ba01ec6d78d2910af3ab4267c00723f5085676c822d014e01043ee87db07c60f7c1ec83d10e7e08541cf8287056e07bc9ac81f504621a0470f874f10ee372477f8f4923de123420442158c4a184c25c80a70e7e3b6414583e307a2133c15e8dd11ea23d0c5b48a8b1a0a085403947fd8d362bf2117ccbf027a2b1a053c0a70c5a1f643c8822f1de9029e11780a71dea0d843fe422f814e08bc45182ab00821f6c1ef83d118c63632053c62d0fba010411786ef0dda029c312861326b64dea40ac51907e51ff63ec862d0f220f641e883630c361f64316878f014e184c2d487e10f220d2c2bc87dd0082))) (q (ReplayFast.packedGroup 6 0x1d3c3ab85690ee12abe08c8038955b17cc27f4a9f8b3e13fa545c2a105c2090a541c9e1048a1a5c1604a778d2e192c37b4a438ace1aa2510c4910891283e34d82ad15f927ee19d877093df0d5c12249e788da10b41b549e5876204444f1c5f5036920462248811010924ae34b82ad0c96278c49583ad003a06d2495c6971255278e2fb86f693c31a7412249df85ba0e1417f49d38422191434249c99c76057c6f449c79de61c8476d49b3838e070c038499b86ca054a4c8c20103ce4794431497b838e07040e28a4312b601f4503496d871e1b045d488c89287137437482db0e2524c693a88f892570ab412349278c72144c1fc83f709f613f421c85ed0d5120b607f8405105a22ba490c565123b17cc1b54151875a17c40a881b08e7b47848f784030e7a07a21c8c39102fd1d1e19d923d0ee21d1c3ec49138e9248f2488c56509ea152a47ec54109f523d61a292ea91c71704914929326161ea40b6834f04b5233608181348f8711bc3e148bf8aee0d1c09c48ad915a015c02e89a4915b2a0c02c896c91530b9c064466f8aee04d2334c66f0dca18c433486e70e251b9635a86e50e2119be35f866f0e29228e0bc80e49137307c09c46cf8d9e049243cc5770ee121b65078b75019e29da0edc63703b521662cf8456906f11fc1fa47ff84860eac12247fb8b8a172c27e47e180ea01c416f80c682f7185c0bd85118a221f7607580e7067e4ae23edc7050d991f6634692d68083010497d47cf8082485a3d0c0411bc11e7e0208f348eab0104928473f808247a2369c04119a51aa60208c928c5301045da43e780824c621b6c04126210dae020862885ff01041f342fd86d60f241b640a785fe0f4c17e40418082029c56446258e8a1b82020c04115921a644f046219c5a100230dc22f16a5184e09f8aac8b0b48ac0e745458cc633b4357453f88e2307a283c5eb074e4d0a20ec3a70f95105641480f887cb17ac1d3889887c71e340a943df94d603c44fa43d994be03cc4f743d195722ce409e8cae873f168c0aa40a7814e3512155ca5915d20504570428b89ea16a20f2c07d00f63b7209bc69b06c20912089c5c102dd037653a937f108d0116344892a8087093c0e740419db2029c14580410fba1f6c1f183df07b20f44021804501ba0aac39f89b31d7a4b2475d80190d0224444938a8b1b6607bc13e848d073e31847608abd00e503760228043014e01043ee87db07c60f7c1ec83d100424b2406e897b082a103c33f8e95083a079408940dd808a008400d8daf0c4a0f8c00a80c70c260f4400f81b5014e01043ee87db07be0c7c75180dd082a103c33f8d0d1d2a10746af8bb3117e1cec4e940dd808a008475183df07a2007c18f801b1b5e010c1ec83e325923b6405380410fba1f6c06e8681026e102c283849103ca3a7206ec04500423a8c1ef83d1003e0c7c00d8daf002a3b6405387dd07c608a4493850711c612443798e9c808b011456580a70fba01043ed80450cfe106c34081fb00860aac4d980dd002e38340cb8ec912f620dc28d830301a5065e294830d01a5037602189b305561f6c3ee8041014e011434081e30c4a184c25c88e31b660e7c29f40458086029c02282ab0e7e3aea022c1e300863b6431286210c260f8c1ef83d1003e005400d92b9036a031c11480450816103c4bd831f032e03746d18d291bb20814186821595a22df40798a1081bb0f7c1e881e312f60c7c06e8ef9042a08146ad830d1a61085656c8b9900fa266a06ec3df07a2078c18f86212572037410a87431c61085618680f701ea356c10289fa81bb1f743ed80dd191a2dec32c8c8e81bb03743ed8491138e1ce47648f6103cb1a5c5fe419787be0f440f1897b063e184c0da87db07c60f646e48e1f1e92141c18680dd10861ce44e34045808601144f381971d763cac5579354832f078c022897b082a0f8c00d80a700821f741e8841d0c62044c3798697056d044e6af83e307be0054114801b0c260f4400f81b51b021aa4489935f1ba2020456a404587c60f7c0f180150452189400d80c7003e010c76c80a700820f4418f8045082a4bbc20e8d5f176622fc31881131d92376434b84911ec1044e30983d1036a1f6c186873b13a6368a022c3e307be078c00a82290036184c1e8801f036a010c05380410c4a106425e8045255a3aea022c3df07a2078c18f80a7083a21640f288bf1c62356c07b820515a9010e05387dd07c60f7c1e8822d008a044c00f935b002a006c021861b0de6249c20a92ff045225ec18f8137052237240f28dd8826f3a540f28ea28087044c00a822d26b601143ee83e307be010c5658e9504521b4c489851b081625ec37992031d39010e0218249046221dc8f08113002a08b49ad804507c60f7c09b822925de1b4c28d81e703d625ec58a82050e8a356a09bc043049208c443b91e1014e01043ee87db0429044e0228043014e1cfc0898017026e0a1c0cb42158d0207ec0f34197849208c443b91e100821f6c1f183df07b20f440cb8e951c3e07ac181830d0e9e3d220cbc249046221dc8f080a700821f743ed868103f6079c74341378226005c053873f008a010c12480410fba085409b86ef0de61a4c04a819711563b4405380410fba1f6c1f2867f0827106c20043e580821f6c1f183df07b20f4470f8409080a48ec7a44197845a010c1248ed923d6) (q (ReplayFast.packedGroup 6 0x357c65d43b99a5e071c0e081b70386358c3cd813d06e626341dc85fb0c0e15842b18b3116a21b941788d8d1b3e130416782d315b6362c5a74d9f8c46070419788f515b5363631183dd129a2b163e487350ed91b960e081c31b190ee60e0879b027a34bc0e183b915b60bc46b1832f038e070409e898d059e00bc1b981b70c4e0f843e8839d0f4613041e3815f129a207c05b85fd09ae1f2c5a786d50e210ee60e0879b027a071c4c68d631a5e06dc0e183d70c3a2b1437283b9064a0ccc5898b511abe2d3c26b82f11b221cd43a48b470bc61f244a588ed0f76359a6c8c62324791b960e081c30dca36361ce82f0970b0f5c30e87ba8dcb1e6c09e8ac5038e07044c68d2f036e070c1eb86270c3a0f845c282cb058a0b4c1558af9169e1b943888d8b0daa1ba45988b3d05e21e6426a85e70f721f2c6b38c76970b1e6c09e8ac5038e07044c683731ac6188c0db8259078e118440f8c0d16622e1447a8b50970b1e6c09e81c11ac6071c4c681b7158a0dcc12c8461078e207c6068b311b162d3c260893f07ae18743dd879b06e604f469781c10386359c5a989090f4e1cbc3528b09170a0aaa1a8c22d06a1362e31383e10cf61c52606c03109aa2b1e094815f016d2b160e087d70faa2d3c6af8b50925f1a6431845098a121c6c282479b83860f5c30e879b0f762b1a3d1c02f059e3034094479b8382070c536839b1ac61e6c1ba8d8b158a0ccc2b187930fa6070c0e38975038229b469781b70c4e0f847ac82f10bd61e8c32a871515860b4c37d928e8f4707040e18a6d0bd61f4c0e38975036e363456182d309ae130444c892f0f461d8a6c6c1c1038629b42f587d3038e25d40db862707c21c4436a87cb128e252c4a6930f09821d8c16287a3152623b437484cb1575362e3cd8d630c460f743c987711a5e070c0e38975038229b46c28d5d006200bc55a867d14f9361600780111bb6061c719488d809e00bc6ae430f911a0c3a296c8e511b214b26c0c1c70382260c1698b249af307040e18b27027e2aaa309c1c10386184a6b8c1c1038607144f8813f140135b653a815f024935ae562813d16a1359e09e85c116a5358e0e081c3038a282409e89f68ef71f5419985630ef61d826afc62707c2356e33c87149a5f07040e18d2f05e1355e9bf87de9a5f18741eb87730f72354c6a78d2e834303c41928e470341354e0e081c30f0a1de430d4d4f8382070c3bb86138c262ca26a6c2d5050935162e4817e872317241c84d35849a073a698c5ed0a9134a619f80e10ae204e2692c2990dbd34762e481809a2b04442fa81b09a27154c2f0860a9a1b1a7422a4d0b86821dc2684c2df0191341623784569a071a5c15982469023124414e88109a031a343cc4cfd88ae136422c4cf38b8a120a678c8f110b525b613b863b17da11fc366896d0da1337e31e851307f1336e248927299ab171446284e116c5334e15782a305fd332e2388452999309ac633847f011201ca662c24906960912661c6910c762c52658c69924852d66227844b16b132ae21683f6924313643fd84ff124213f2652c50b25e1328634a8458993b1f0c2f78456993719046ca4c978c8610bc31a8682992708443414c8f84ae37ea646c71b1b25322638d8dd2969b1c846cc4b49838e07041f083cf271e026a525c1c1038a325c5a480f1149529360e081c5193a2d340788a4c990f07040e28a0501ea2cea634c5210a4638ba631c71b1dd5318693a840098bf49d42094c0f981e013a62dce5d0e32395a624c7191aa9310e93681ce9883071c0e1806e986b0e7c4cd4c238a7a13ea60ecf270e323c7a60bcf3b0e323cca608c16b033a4dc44204c0f87ba0f846434c0d88c20962367c3b707721b3c0b74c0b8bd60e9c0cf4c0587021e9a601c803000130061cc83c697fb071c0e281fb005e013c6914b798382071456a80f1142527060e381c516f228bc01789c096eb137c5ba4bed84ee0782145c5c30bda0a2a5f2c98b01e2256a141ce8d061a385213fc27f07aa0a0a5f1c63326192f862468c8497b70b4c26b870097830ccc2b18127276a02d219bc33705ae07b41144bbf88e235225dec5c90b552ed6136827305fd2ea61c78ba89767193c3184bb188be111a5d5c695095e11525d1cbb112152e6e5cd8ba19742124424a9166974345f4246916e9723097c5c84b9f848a091c131825f05520bfa5cdd027203a122c80f4b99842218dc1a081de9723098c32282110c6e08dc0fc83a903be0cd417f4ad18c6e2b4257fc26515fd2e0e26e89430486097c133871496ff0cec17f4b7b8c6e190496e4aff848609143ff8afe96eb0b6404880c496e715cc2b788c4965718f434e8afd03c20774122838316552dc61c4824496db1a745b4cb5908a92d9e3768b658dee0b6c38a4b638bda0dac2b3856511892d7631485f3118a15941b54b598c7a232422b83f50ada17bc2e184db06d5290e2f68a4296af1bec3574aff84ca2dfc57d8aff03c12d2e1438242962b091412181dd03c22bf41c18b1495ff0e0c57f4b418d2e090a596c36102b12cae34e89e104862c561d58aff85ae0bfa0c1c5d303052bf60f0833d03b9203e40789028437086c0ef4afb84ca2dfc19e81e095db139c3894aeb8b960daa451c2f511452b860ee838b03bd2b4610881dc959f1a4413182449597136425e4ac984c64a1c1c681e0957b) (ReplayFast.packedGroup 6 0x4f454b4ac78382070c6b54a998f4607040e18c79161604fc54c4a5f8d1a2f8a529c63f1b29237e29e84fe911b1a2c5f1486f87c20f3c15b864b05791f1631383e1079e1b9c389864505711ee635986308f4f158c75847a58d1e11d422b47a38382070c0ab8e40812f07040e18157012e39023aec0f118211cde41088e08d4b00c45ef46a3a44611122fec32f0f450eee38f8e5a876f124414c8edc874b0ccc2b1934e845f08bc3bf877916a908be5f58b228227032c0b54097874a070c11780970286071c0e0814112be044c53784d705a61f5c0e289eb1a5e0f5c30e87bb14e616d41ba82f10f260e747ac86a314ca0edc2ae856114d20ee61f48a62876f07040e281c313d6188c0db889f1132250419283330f92297c538873524790e9611782598386070433e4113845e07040e1867d045e025c0a1814104b2044c0e081c30c4e0f8438a8b8514e60dd42da87d30caa071c4af81c513d634bc0db88ed0c16239449e887126ea22cc3d383a514c600c421443a584b207040e1862707c21c545c28a730caa071c4af81c513d60f741eb86a51b1629c452b83330e5e00bc1678a5314ba04a40e480cb060109660e081c5038627ac2b0856314c61a945384113812e070411781430282070c31383e10e222e1453983750fa61b540e3895f038a27ac69781b70bfa132c26a8a6714c61ba435282f114b629c41ce82c506664a3a04bc22f1a5e071c0e081b703860f5c313861d07c235c412c8a6113060ee404b8d790666044c2fe84d709962c9458f87110dd21eec36a82f115e2184c1d282c507024a3a089c22f1ae2025c6bc856306660ee40e081c304b229842db81c7130634bc0db862707c20bc42ee88ed0c16252c4109375076e1c4436a87cb077630340898b1b005e362c56943b7845e35c404b8d790ac606dc0e081c304b229842db83b905e21774476893d125a252c1998d2f07ae187439b875d0daa1e6c3e587c50f720edc3ad87a70c251cde39b87608ebb07040e38259130608bc6b881c314c2025c6bc8563077216dc0db82f10bba2c944768d2f07ae18743dd81c103860bc430987930eba1bec7b14113a6ea208456340978772070412c822f03861e9404b81130cfb177417843b9838209641eb861d0fa60ee204bc1c104b2070c1178d710c460f742ae856116422c6c178888d0ee21a946c081c1164a1e940e3898307c20f3c32a867d15a600bc19780b71036207c437891904121c040f186d50db21b5c5788b1f012e0afa446c1c1038e260c0e18a6100ae0fa458e46a58c4e0f8435247a58382071c4c1862707c2135c26a8b2516361a9633b8714822708bc0e081c304b229842db81c7130635c40db862707c223b4450860b127a21c4949882126ea044c59287151abe19dc5698b1b059e0cbc6064113845e07040e1825914c216dc0e389831ae234bc31183dd07ae187437c82d30f4a1eec3b8876d0c26195432089090d461a9458e82ab111a2c840898b03065630341f48b1a822707040e18a610702071c4c183dd07ae237c0288113016e032c017830103aa2b4a46fc3d707c20a1431b81d507d21a0a446c1c1038e260c0e18a6107ae0f84067873311be2c0c028828503920754569802f065e082a3d2c1c1038629841eb861d180a0ee63dd8b2884b30f5c30e87bb111a071c0e1822f027e25ac1dc8aa909ae0b4c0e082f10fa209642ef8d711a5e06dc30987930b6a3d647b186fb1e9635b46bc83330ac6226447687a5125a1d8a6b6c1c7038625ac6c28d5d006200bc550867d14f122360e381c3045e04fc4b583b91552135c16981c105e21f4412c85df1ae234bc31183dd036e0f5c30e86d50f9625244a586890e0219543cd87b90c2616d447685630ee235e23cdc6930f310ee60e081c305e21f4412c81c7045e04fc4b585df1ae234bc31383e1038a1c4438a86d50caa2e143e586130f26251c4a5894d0b6a3d6498783b91af2357c33b888d14f10ee60e381c312d606dc19985630ec623b43d284cb09822a9416286e9151909660e181c11b5d08be0e081c307722c8c6d781c307722a9c0e08b230c4e0f846b68cbb0e222e1411783810b821b540e28a3b04b232f42b183330f36071c4e58d2f036e0bc42f587cb1296253447684c109960b1465986e9186510762f5841c9adb07141dc8a3b04b232f43cd81c3154e071c4e581c1164606dc1eb861d1b46369a0b1cd6d09ae0b4c44c83c702c6059c40f939914ea061c0924d6d85a635b26d1c2d30ac60ccc1c08da31adb06440c7818b078e207c9cc8d6c9b470e042e084d705a6158c19988990c1606340c4882114ea057c48a42598f360ee40e28a3b03862a9c0e389cb03822c8c697862307ba06dc1eb861d04b20cbc5c38d5f19760bc426b87bb0eda23d41178735195217042b085068f370ee40e08b2303860f5c30e87d31b4d09661dc8db31b561e6c0e28a3b03862a9c0e389cb03822c8c697862307ba06dc1eb861d07c20f1c9918259103e2d44914886f1952368c5c3802f0f761dc411786550cee1704484820b1976072426b86a5016e2f9c02882849b470ee46d98dab0f36368a6d9c1c11646070c6d7c3a705e136ae0e183b9154e070459183d70c3a0e046d3c7bb045d368e0e28a3b03862a9c0e389cb0c4606dc1e38b5111ea32a25a8d399103e1584606479b838e272c16782d3170e)))) (q (q (ReplayFast.packedGroup 6 0x1e8c30d80b302c22a9a0c8c1c301662a9c1ba87d3038229b41cd81c513ee1e8c04b86a10c460f740db87a9126a24fc4a084c106662b1c17885eb1589059e0e180b3154e0704536839b038a27dc0e389750f46025c3508623036e182430084d109ae0f4456186c50d82186c54481670f5224fc260832f064a0ccc53e8a9d158e19e44fd41678f4607040e181618ef20bc2059c7a302c2059c0c886e5016506460e381c10f46058409e898d012e070c3eb87d315862d4c36086c3167201dc02b8d1682cf071c0e087a302c204f44c682d31586025c0e182cb05561b1459c80570d86186c35f86b5058a2be43c9822f1b322ccc3e28630816707043d18161027a0dcc6b181b703860f5c30e80b30bf6158c2b08ac71662367c17884c11b1a1dcc3db8d52816707043d18161027a358c04b86a1038602cc192833316262b1c17881650c36359c3c98d53121224f449a894102ce178c5a387491b21059e0e381c10f46058409e898d036e23b426b87c915861cd44e84165812e0f5c30e81639a021eda059c1c703821e8c0b0813d131a0dcc6b181b703861f7c2609323078e231c344893f16a22cc40b280b302c622642df85bb07a20fa45a241638f46058409e81c116620dcc04b86a10bf2058c37f8ac302ce071c0e087a302c204f44c680970d42070c36186c105562ce402a846482c701e40e087a302c204f430a81c30c4e1b5424b8b3d097e101c5a385e305e102ce0db816106e64c8c0b284c1127e1f7c9bf81c703821e8c09e898d012e1a840e18163016617e402a805705560f4436381678c3608bc3d44165838e07043d18161027a26341b980970d42070c26884d707a22b0c36086c50c360aac02a88e282c71f7c44c937f02ce02ca0b0c1c51476097456385630faa06440b081c71396070459187a3012e06dc1eb861d02ca32ec6d182d309ae058c65f818d03120e8c1d087b7178230cc54c868d004a00bc0188b8719524cac19b416583822c8c3d181c31b5e05920c5c6410fb1059612e8ac70faa06440c58161038e272c04b86a1036e070c0b284c1077a24fc5f380551b2601dc360861b0b821eaa0b2c1c51476097456385630faa062c0b081c71396070459187a3012e1a840db81c305962f9c0b286c50c3632bc17885c10f5613442f58c3e84bb06440c58161038e272c0e28a3b0f46025c350862307ba06dc6d98d1f0ee2195433a8cbb114a19dc5c3804f005e35520c8c1c514760ccc563832515320cbc5c383c1012e188c1ee83d70c3a22943a38cbb0f6e0de430d418b838a28ec04b862307ae18740c88cbf0f6e062c192833315321d1c563418b87ae071451d83dd0316032c06683808317071c4e5818b17ce0b2c0b087a3036e097430385ff13d221246d983c684bb071c4e5818b17ce071451d87a30382070c4de8ca904ba16fc2dd83d107d232e212ec1c71396071451d818b17ce26f46548055059605840e08b230f46188c0db89e9109a2114424802f08c22e1c09288f503122b1c3ea83c68323071c4e5818b17ce015416581c51476070459187a30b82118c563856306660644065892903121b3a0c8c463158e1cb465c872f18de071451d83330322071c4e5818b17ce015416581610f46025c35083dd07ae0c040e483e904ba32a45a8888288c7071c4e5818b17ce0b2c1bc8cbb0fa605840e28a3b0f46188c1ee81b70ee236cc4528677170e32a41978b51078d06460e389cb03162f9c1658379197601540e28a3b0c460f740e18caf00ee06445638771114a19dc5fe8b868323071c4e584d103162f9c02a82cb02c2071451d81c116461e8c1ee83d70e5e158c1998c6f0322032c18081c9260506462e087d31252064461b418b82c2071c4e581c51476070459187a3012e188c1ee83d702ca186c3e985c1077a0f0416782d3170e32ec45286c5158e32bc397856309a2015c63781d50602032c0b78c37108a062c2308124877b059430d85c1038e272c0e08b23012e1a8430a862706f232ec3628caf09a2015c1de937f118e02cc231807900f601f421f8c3319661ba425e43bd838e272c04b81650c360de465d86c5195e015c0b081c514760f741eb884714aa2274065838185f631ba1bcc5c10fa6071c4e581c51476070459187a3012e1a8431183dd036e070c6d184d7158e1dc46d986551712246448d8689103e2d545c388f519520bc42b085eb11cd05960b081c71396071451d80970d861b1c65d8caf00ae16fc0b2884702de032c1bc80cd18dd0de61ee83d705f505960e389cb09ae0b4c04b86a10c2a189c9bf88c70d1229d423186ff00f2124421f86d5097a32ca0b0c7a3012e0ef41df837d02ca0de40b0838117ce31bc65f86c319762e140e389cb09ae071451d80970d42188c05b93b7103e158c48c8ac70e0619546854b8597ce025c35c8c6f038e272c0e28a3b07ba0f84012802f00622e1c65481d5265608aa33ac2d309ae19d25a7c1c3038e25d455387a3012e0b2c1698a870d862b0a56dc4d718762e22561c1c103862b0c09e8b4e93a307040e187a305e2188c1ee876f1ac6025c0e381c50e0a19e433b804f15b61ef4017803513a12b6e0e081c314fa04f456d4b55805e0cbc05b816509811ef66ae8d590f7a3542594c68b25512b1e3d18ac71979186e3d181c10386186a590c39d0f912c7e13382409617036c4118000952f) (q (ReplayFast.packedGroup 6 0x5960e180a50f46058409f81631502071c4b581211552177c0598d710ac61f5404b86a10c460f740db862707c20094017803114f22a840c486130d721b1c55185b315b619540b24189814a1e8c0b0813f038635c40e3896b005e29e401281631502048455484d705a6177c05983330ac61f5404b86a107ba06dc1f085b515b6182c0c48655098208ac1bd81d51529058e04b87a3014a058c2da861302c204fc0e185b315461adc1eb861d0f321eda0b1c1c7038602943d18161027e25ac0908aa909ae0b4c2ef80b31ae20ccc2b187d5012e1a8431183dd036e0f5c313861d07c2082456d860b14f2195432b88211542058c30987b70d1a063c0128164831f063c05a418981661e8c0528d710ac6071c0e18161027e25ac0908aa909ae1f542ef81b70c16208404b86a115b61954199820914f20b4c0c683a3074202d45468a99004a0cda0b1c0b30ac606dc3ea83330f4607040e1837f07ca0bc2090c1c3014a1e8c0b0813f0bbe02cc6b885630faa025c35081c1036e082c0c48a790242182c47388ed26ea231c49e82eb1502097455186c102c608bc30942eb8416071c0e1896b1ae20ccc2b186a107ba0f5c1f086c30c2623fc54a81d50602032c0948025006208ac33d8aa084bb071c0e1896b00b211920b1c20b0d42070c36286c115121ea43094121814a1e8c0b0813f0386071c4b580b31ae20ccc3ea80970382134455186c515020b2c17883a70242058a0c4c0970f46029409f820b038e070c4b585df016635c419985630faa07040db820909a22a8c3608613031208be3bb82f0831304fc0e181c712d606dc6b885df041608242688aa30d82184c3628a89005e0b3c35081630f52062449d8461024d082e0e185b50b66184c3608aa2841300bc1678191831e182c41080b482c7071c0e1896b0d4206dc30084d115461b143608a890c26130449f87a882c31e8c0528097038e07040e1898314c20bc40b0812109a2135c58e8b250d8a1b04155879300aa11fc6cc41618f4602940e081c305e204842ee8a610b6e02cc6b885630faa025c35081b707ae1874476893d1212058c309412187ae18743b987b71a9d02ce05287a3012e1a8431183dd038e07040db81c3038a02cc09f85b70282260c5008b2702c223d43b888a5163619540908b250ac21f5c5c489190cfa23b20b0c0a50f4602cc09f81c102822b4c3d180a5016605040e281c1027e28040e38983005e0b3c59380970d42188c1ee81c30eda1dc4320812102c202dc02a805705562c7435d8d9482c307040e3898307ba188c3b881210caa0714500802f059e206c40f88b312321c0c592867704122c6a090c4d709aa2c9433b8b1a816702943d180970d42188c1ee81c7038606443b880b302c235c44b581210416135c26a8aa90cee2a82105c1c7038625ac53c802f059e08bc05a4121838e070c4b58a79005e0b3c19781c114c20f7431187710caa1a840db83d700f2061c03d807d031a2a34552825d15521f5c5c486751232246c9cc88730242082c06581c905d60c0454a425d8c2a189c1f083cf0e0a0afc01084be845f071c0e1896b14f200bc16783dd0c461dc432a881b103e22cc48c8703155219dc55082098ac210a20b0c3dd0c4602943b8865502c21cd43d18097038e07040e183d7038a050c4af89eb045e295c19782cf005e097453786770e0a013c5318d511aaa158426a837910e2082c10481c9070202d440d84610252032c177830114b90e060f181c103860f841e78079053a0afc52d43798386071c0e0895f09aa07144f585610c2a189c40f8897016a109c03c83fb092a12fc533425d8382070c3d180a50286071c4af80970d422e24487894105e209663c28b2081671e8c052819107ba188c3b88655012e1a8405988f504ba071c0e18d7112d62aa412c8aa084bb0f7431180a50ee219543d180970d42071c0e081c3038a050c4af89eb14de298c12cc4d7171215840188919112e10a2117c0a504b21e8a0c8c1c1038635e40a18a7082c3188c1ee876c8167188c1ee81c30166229455540b3814a1e8c31183dd0382070c0a188a514e102963d1862307ba071c0e180b3154e25d40b082cf05a629f456180a5114a2b1a052c097016605843d181c3154e071c4ba82d3158602941658a870d7e1ad41678a7d058a2a4c1e081c114da07144fb83dd079e158c0c8812701de03c40798a9d158207b418f874b0c6106460598161169e186c0e181c712ea0b2c54380970f462a9c1698ac30d8a2ae42de83bf0d4220c4914822f0f51063e0c3818f2706049a052c1c3038e25d41678a7d058a2a4c1658a87038a27dc1ee862707c2009401880a9014a2ad433d822b04521c4c13b82b51ac1059e2b183331065059621e8229045619449b6416182ca059c0e180b3154e1e8c0e08a6d0736071c4ba861b02c217e42de85b907a22afc11782f104ba064405a881706f225043ca4191838a070c4fb81c7032225d21bcc1c301662a9c30d83750fa60704536839b038a27dc31183dd036e207c1e383330eda2b1a12ec7930382070c3d1822f016629b40e389750c2a189c03c818700fa38cc55d825d003e12fa12ec0b30386070453681c712ea01f455d807b15261e8c178822f02ce2a9c04b86a10daa1ba420e8e8f1585064601883e9156905860e180b3154e186c0e087a302c20642117c1c10386) (ReplayFast.packedGroup 6 0x1c648d44d35a31a1c5c8c54d2fa0f61c5c83c4d21a39e347e38b91cc9a2b449438e91229a274694687c717234534168da8719236534068c0871722fd33c68c1871922fd30ce2488c3299b3193496e4cc38e3e45ca660cb8522d132fe38f8cbd8e3646a265dc71f205532e638d91209967080c2594caf88b6118a654c29d0109329e1c182fa970f061c2488b86994b0a749904c9d8e2e41ca63fc30d20e531e61488cdc98df4484635c7172245310e38b902a987f1c648ba4c3b85f60762240d2830d5d11ee23d84809873093c1184c3385323372617ccf11e71303629e929e980b0a6411a44b38fde34e2250c4b309420daa5f6c29124152fae1248c7e97c7169422b4bdf8e3645125e0c3930f212e1e14e8b86937b12446534473937a166c2c8847297470a649794b8797464c825c2c71b22e12dfe41f814a937b11644de845696cb4b3c52a4b5584ae31f25a9c4210232081401c4b51840a079a5a7c71b23392d2e52e90fa968b12349394b3d8e3645fa59cc71b23712cc63ab89fb0e992c9e1d681b0835b18b40d64b2584064912591c48d2425082637d8208964318b43cc878f06ae1eea0d7c60f036906b60d781ad0f312c7e3168a8b0e1d2c7698780a4963730e44f34b138fe6123446184449617230c7104b0984a20192583c25104652a9e0c38aa694fb003453e4b03a33a18cc8ca4b018c72472257cc4851a1d2b6e2368cb08d9f080c3674ad38c7a2972563c2031886482a562c24d23e92b0e1778b0a95831c6c7fb4abf8e36400255dc2e10e292ae638c9074956b08a40ec4aab892a2aa614e8cdc954f14a407f4aa58df60814331921f03cd2a8e8c58719231d2a862d28458953b001c4ff4a99849e2a5e3f8887b19f52a5624a8c8495270a6424a8d7c951b093c67d4a89890a3212543c7590cc92a060e78839241529f617791f894f31c6c8ca4a778e36428a539c71b21a90c9607d80ff064a04a2538c62d0c562d9a537c71b1f6d29b638c910694d3080c2184a638e323eea530c71f220924c620089311e7128ee28a8a3a94bb1c6c8814a57945a408251dc43907e528b638d9028945315ac0994a198e36411a4f7c207100f27bc403843084131b7c104920a9403046450c49ffa3f632d24fbc62d0c562d9430d49ef801a10841038aae93d7148c20249e98afe233e46784f293cf148c20149e18a4210124e9c60d0c2e1522240c48106d527462f7934a939705c4073447388e60dac24d8454937b1294239498d80de336403a4983871609f24bcc2f9071a039a4bac24f23f125ae19f856b257124ee1c6838b12760f541c6838b018e01ba403c80710bd24fe1c182f891e7074c35888f310b924f641d8400927701d4272806e88e711ac2394935926a24ec52e8141161124ee0a18a96926b2a54637813f160524a61c3817e923b116467e891c923718b431586ed0d7a1e3a48acc6b160203cc51441af8be206ba488c911160e03c45164913867204d2488c0f701ea27fa484c3b3036923fe0e281c301c90b6616c80c6915322a481448f5849201ca471c07505be01c2466c5c70f65231e124834b13c122a61779004914b15fc223489d8c561d3a44dc3450ee1225e149920a9107170c2e5845690f315bc3b44873893a11ac22a487186ba0ed242cc5a318b920e61248b4a906f167c24b883392421162418d29f0fa62dfc9b0481b8afe489240ac62d0c561bb4336874e8fbf1d943a647d384d20bc2239c47306d51f162d580968f57093c81b47a9a5724aec3d3c56b08311e8e13082a504851e560de87a6834306f40d046758fae2b6a0b3c1bd02cd19a60df8674874b06f41d245fd837e17f216dc2db0cd11dee2b8889a8a0f06e42834779837a20e23bbc5dd185d1d2e0de877a8e8f131c689473d8856279a37fc56113791b963ea891485d7136417546cf801634d235dc46f19391ae60018cc08cfb13144bc466f8d222c7a0b2c34502c902962b180a4844f1a3c6824225844e0f6c112461b8d264d92309c437194918261338cc28b830ce446645bd8bda24422dcc251046116c631b89d2892f1a6442c4465855a29da231c69d08ad058e31d8162883b0ec468a43e58ade342a1e8c63b17d90f062b988f4877f0d1c43c43bd8ad2244a1dcc4eb11510e8e31c883687030d1c337437f8d3a091a1bdc575266d0de631e83f486e31cf433242f18d3627ba175c6190c3e136c40a425d892a0a746ff422f879a0f6c18b420b8a52100a104c90710cd06462af86570ec1063e2e387b683130b5415b41658ade22920b1c27703b905861638700824318bc315846707ea136c22a40b38f761f643db40a586661d8204bc1c103861e8c17880b30f4602940908141038207140e1814313d60ccc2b181c712be1f5404b86a1036e1e142ee839d02c229cc2da83750f5224f449f88ed0982134426b82cb14ca29bc36282aa82c304841ce80a501661e8c0a081c1038a070c0a189eb0666071c4af87d5012e1a840db81610b6616c45328a690d821b1c53782ab06e219d432b83b882c3025c3d180a5024205040a18161073a17743c280b3038207140e189eb0ac61f540db889f128234820b0c1c3038e07044af84d109ae29943608a6e824302cc3d180a51ae20ccc2b187d5012e071c0db81c302c2177c09f896b02422aa416984d702c62a040b281910b6a16cc30986c71545))) (q (ReplayFast.packedGroup 6 0x35cc6bf841383ce104c5fe4df78c2a189c25b8df71e353b4630a8627050612dc5a483e1079e0ae412481c703860f5c140807108b63b447724ed99db236f41db8f029dcb0f841e782b90c2a189c25b83dd038e0f5c0e28eb31d7e4b247578db11e3a3b9414e8c550022288c4dd80311a753b467928f031e363b446e74f258c2a189c25b8df7076e3b646de4df7838e07040e28ef71d1a370424a829d152e288c4dd8af51bee009c0788d4300223852141cf271e1a3c941414f298d26314a141c2831dcd3c9e1418f271dcd309661289b500fa2bba793c6b5186a3c96349864918a532266448dc485070a0c00d8db69b5f18541eb861d079e36ba61ac6150c3a169c77846b58382070c1eb83cf18690a0e30a8283003e19341ee83d70c3a0f3c18b86b506ca1d5c04b853d0b4d38be346936c8d6b185431386d500f212f4141864d003e0f741e783170d6a14f41f14c53a5463c121f1cf05254618540e081c307ae18741f0868d05021e7c1f185a88d6b193431183dd08321d4c21787708507189c36a8f0507c2007c1418713252a190c35a936c85070f3c30a86d50dba189c03c84bd07c20ae431183dd0382071418f828314462bd46298c2501e238bc39d876d189d1b761ee83d707c20f3c792428387ba0f3c18f81c70382124436e8f23050630aa792c299053a4b22790c1c7038a288c4dd802f16d538ae71587171c5d321e0c38b0f8382321c5874f1d891612446de4c3d987a08c2782cf0507c20f5c4d9827a9e2b47ec6564f1185222b1a786c6150c3a16b47784f0985de081c4364f0587c20f5c13e847f04f538de30a81c1038618740aa815306c2169a6d7c3631b5d21f61ee83d707c20f3c6d48e371c06379c972818710f93c066f38eff85f223fa77ec49508093be66bd8def23ee390277acdad18fa35ca730c8a91b51380610382051cc1378e04b83d7079e0d8a4dbc1c7038226da6efc29103cd2bc61ee81c107ae0f841e78d9d1bd638046ef8de305220d3c0c38af09de3025c776c3d7079e0d92671cf0b15e71c5c78349b795e6338c4db80811309338e0e381c119c53ba62bc834b012d1e7e311861503820f5c31383cf012e1e7c1b14ee59dca3c0c6de83b71d5d3b961ee81c107ae0f841e781c51db23afc9648db11c16124414e8ce9144603cc57a4ed99da2373c6d6829309163b72768c48d076e3b741488e9a9b9b145428b836a9a1718dc6e64b7385ba08a21e0cb73078210bc685933a826715c409949df8c6a1a12494c63713bd173e2e789289d9b3b0409a49dfa672277c0f04ec98ade13ea762c5cd0f1d3b062b5857109f50ac62b882b09d7b084499c4ebb85c6032275ac1f90c5e091a758c5650b9a0daa753c5e70fa20b4c36b92fc888311042d988a111ba1622751c6d70e020a5c3e54e9d8c76077274cc4410b110b9e00782e69d2b18f40ee4e8f802206d22eac5d50f753a2e2bf814685cf13ac173491f84ca08fa440c25f042f085c0ee425b859a2204344825b0526247a0cbc2050842065a743c29303cd120624082309d07039407485cf030139f638d91c0922b190c31849119222245273dc007040249ba158c0e102690a9615882a4923b220c48e48918d12224273bc6f70de618fc38a42a1841a0a8273ac5d503010a8612f82a10c5a0772173c2e701890a8612f82a1048539ce03884df01161f82738c119000a0362382c6330e0939b69b092b3253e0cec31a8770906718bc4198456923b159448e4e6b8d261e3a732c4212659398e2e185650bda0daa72ece5d07ed397e1b283ad02a939761fc8a4309f92bae1fb83f50aca2baa72cc2490e0e1b3272bc47107e9392e16a8e4a9cab0a4414e914290730804756883903cd39461268a9696a705c44c641a18742068233ac00516a506fe0df86748cd31f5c33442db89ce0b6a283c7d10a0d2abe0028aae906f1a6441b4cd599aa232235dc68f0d7521ce34a88729c97056c1d982be8f4f15d43d34e4782e2054a721c33f05f138fe0c2815a97072e0c37742a5854a0bfa71ec2871ad938e627392949c6b4ae430b81809b9b087c0ef4dc99b923732382c7050cfd341e9908d07080138ce38d909495ff1a6c57f4dcda3de47842008dcd03cd38c6124806497c71a645f14aa18d322a82716c30d1c2d38a638d915c9c4b193c96e4e1383be07841078bb49c231a1417287109bc31c846f04e0d8d2a4aa2540c85f10d62a02704d261150137fe38d90b49bf708046f9d21d0fc5378638d91aa9bbb3774346868f230537768d0869922f537662bf84489bab0b8c0634dd18af205226e6c1fb264d372637c86de9b871fbc9194dbf8fde385a6ddccd1258a0bfa6d9c11901f936be2d480968297061c0a54dab92760bea3e2c3cf0c3a0f5c1b387c49b4f0bec13381e09b4709241438ac69503080c5404d9f852630e26ccc1871b321faa5bfc18716fe1faa6ccc82901fd32be2bc8cae9b271a6422c4cd184c633426c8c367012d151637d85449b1b1c848834d8b8e42469a6c2c721229135e614987f110d621ec6bc4d8182ee1f826bec2931af308c467681e69ae309940f04d6d8d36091a6b5c2ff19a60d6c11f4d6783be2b8417d4d63a1b21c6486a4d5fa32e1c5c8ca4d5da05a1c648144aff95fe099462044738d3211ca6aad1590e2e455a6a9d15b0e32455a6a7cd4f0e2e1c748d54d4fa35a) (q (ReplayFast.packedGroup 6 0xd3c7208579165e49ac6f74d51802234fa69dc1c70386234c5f8c05b18812ac61eb83cf0b3e025c35a836294b7188c1ee862707c210f411489c0939b296c74648ad838e070c4568ab1139a01545f84d278382070c0aa4c81847a08ec6404d239a4e34aa3c6c3d7079e1e341b24a9195220452597c1c3038a144c0734ab388de3062538c1c3038e234c28d862307ba189c1f081c509ea039c97883f707e61dbc31c844b14e21c545978b0d1a463214559849508423d02691c3e1079e0afc6918b05000a349e0018d649a472acc24a80031b1d33963228d94992710847494c81838e070c313861d00de4c541214c5387ba071c0e183d70c4e187431e8379118a4a1c2898da709053116003820123f92e5e1ee83d711fe18f417c4b818f8a4b744978dae95672acc6934b2f8c4e0f8438983dd04520f3c15f89b71b5a373c6938dc719ca08145ca86d7172d2c3669384211b8d2c161ee83e10452352c69b8d51053a2dac5c08c4c956712546a84a91803a0c6251ec42f25e1266e3e281c103860f5c1e7899a8f8b18543e249cf83f6013a4d4c4fb0a3631924cec0050012348a392c45f05221c924b2c0e705f521be0e381c110de26a44b2805d12fa02044ce4965838e07040e189650102257a4d4c1c10386016403e805714b121be1f1805715210f8e0e381c3135201744b8405b87c621bc432805b10de193c3168c5290cb4acc3cf43e380b621bc3278f05038e070c1eb862707c20f3c58682bd10ca18dc1088c350f3e0f8c3ec82810e2201c43408c930e920fa427d486587c20f3c3138a3d161a0af4782805b00260924311843d10ca2cbc31e83f508b6273c1db8b04939f350c6228ef690cb188c782805b0026189c51e843d0c2a12dc58681c7038637046938dc71b9e36f44328f1d084209dc93189cf1566015c6b04b059e0635445828f40965f0f841e78a3d161a0af402d80131a763abc5828eb890cb189c1f087130c4610f430a84b71b82349c6e38dcf1b9636f42108864961b006402d4a3d8042016a517c1c1038a2c345178a0301ee28f2586cb2f190203cc5864b2f81ea03c4597486f80b600644374d1b8a4614a479b4c8b9a8604646fa4c558c2a189c25c81c112fe25ec64580f116752ff66d08d2719ce3672437c05b003a016c01083cf0f3e0f845fe82bd10de3ca25fec3cf07ba0c6c782805b002630d47678bfd1b6d31165828f16986b084432281f897fb34fc76f8b058c46185431383fb084212e421e89b6947328dc519873914712bd61868eee94b712346d649fd88b634424ddc2911d7d25fe4bf8ef71e3a3c0a4bfc48d092a3c6a4aac0f31909207e67d8283a3c6385a02dc05b002e0a0c742479f9e1a1ad461a428385063b3c02d8ed517fa07943cf8ea90382070c0a9834b0af23c1412481c707ae0f84688823308b621ec4d987ed0502112431d868b090a026c40f86c90dce314a40fc3d70c3a1e2c3db479f80b6003c1418bfd0c4618541ee862707c20f3c786869318a618fc3238229087a1dbc18f854d1dde383c0e28529061a28cc5be8c81193200d432e8d4a80b7016c6e08af51d1a0a44124823100b6370457a8e8d05220a0c77b83cf0312071c0e081c510ee47bc8f08e1703ce0c0c0fd879f1a86008c08a851b080600d401989548f3f071c0e081c5009e106c00884031c2a104e07a80f713f9016e7828283079e062430a862709722bd402d8db6851307040e1815283cb07040e181551bc5016e12481c70382070c0f2848d1d1233ec148887b0fda0a244bf896500b6111c2bc813f02aa391202dc24908b626cc6bf805b152d0a2667d887b0fda0a4424681c1038601f452d8289088e116c02b89b31afd0a262bc8a9700a61e7c6bf41e5849226ec548841311823b7422281e506e60e641488289117a1f9474491ef103e014c3f3481f8382071449984011a36071c0e081b7038a106c01884d51a6e02dc027881f03aa0f1c1958b0488272a440e281c11266092422d89b300ae35cc6bf8cfb052221dc8f791e108252a460e081c3152201ec53349bb8492071c0e081c307ae0f844dd898912e20a447448c5508b626cc1408d730c76311262ac1c1038623041a5813d02a638ea57ac2830c2a189c25c83cf03122ff478283dd038e07040e183d707c2071475992c91d5e36c42468af5131225646fb807108b6315467484450836146c07988bd1c16478408a830303d207ec01a804f1a7537de757848d0386071c4b881c107ae0f841408d770c7637dc4dc8c4580b60fd420d932c95eb2bd424681c103860f5c1f081c5126601ec5338c45050235dc02b8df71669311624681c703860714038845b18aa33a4222841b006222f469d91e1009e00440fd8e0b01ea07a257ac48d038e07040e181c5144626ec57a8c4500e2116c62a8ce9006203cc69d80111c1531160e389bb03862a441eb83e1050235dc02b8c451bef1b143794bfd85063c14124861507ba071c0e183d70c4e0f841e784b705722d24768827717fa3acc75f92c91b6235dc78e829d152226ec02b8ee497fb3c1476882770c2a189c14184b716920f841e782b90492071c0e18df71db22ff47818e9b1b9e363c24682911e492ff676c83e1079e0ae40e381c31e3a2ff46d68d6105263c96548805713752ff61f083cf0572071c0e181c50dba08c45488a23137621dc02b91ef23c2) (ReplayFast.packedGroup 6 0x14c4e243df9522071c0e081c3038a03dc1ef805317c900b631e8647255618c434a8864804f351c01380091af5009e0138d7b1a7e354400a813f0c4618542a48c0f005700546ac40278382071401680270056280a6a3cd691a8e35ea4cdc99b0816343471b4d478012000c6c78d471aa235665488ecf0a463b6a6a3c51b1522188c1ee80151a562cbc6a385250ee249ec6ac4d8f827e188c1ee8627079e0c5c00992f49ad335ec6078009081e04fc31186150a9235465978dee9a33399c00583cf07ba0f5c1f08c8d801a3594597897c981f071c0e081c31316014c5354af7838e07146074a6588b6206a512c24d18f9287657b80f1144927b602a894f00ae254e02e8952929f071c0e181c500aa27b402c894e828b2a443f5883f028927ce1a58e3c92fb32346c4495f8382070c1cf8e3692af257c4be4055838607144f981c7038a287402a8956930f2a446fa8dc102be05160c381451dd22d824afc1c70382070c4af8a6500aa261a4afc1c70382070c02e805912bd324e6ed87211b892fee2c18b7e95c734345a44ab79e1e1c647834a59838e07043f98b7911860a1c2248485013525f60e381c103862b8c52c805712f902060408b7893ab071c0e189d517f6015455b4c69838607144f6805714392e5614c8b79a4d208d2509c62707c2284a5b0c18726092b567408e3b069e3a92563c7e70fca29ee22381c1038615e40aa4a5b83f60a1c6f94a37855a2d02509c6d10d0e18cc38949d78382070c6d681549383002c8fc49938b42349a4c2c41b11891d6e31183dd0ee226143ad8a90930b04fc1ee83cf062e10440f9840f0ea51d6e0f9840f1d0a2bd409f83dd079e0c5c31187710382071476f8eeb1dde1d6c58b8981946e03cc64c4285838e070c1eb83e10c72234c1424411882207ca4a8caf512a2275c14e8e5292a3071c0e08af5190e061c4eb807f130107ce0f986430c6a4b720f9c02103e500b60e381c1038a2614016895083e7071c0e281f3009e34fc09f83dd079e284c34d83d707c2264c7038e1f1c06001c18a499383e61ad409f862307ba0f3c18b89931d0a2bd432687711dd61d4c29e871b1db5264e0e381c51382264c0188a10942707cc0d081c703864a1c509837908b618f40ee82491b6e31f46bd4a2f84ce3a72509c1c7038a013c69f49959dea34da0f9c3dd07c207ca0d0c00f03411b6e09f83dd03820f5c0e283011c1e3bac7338def05de244235fc3610b4a025a0d0c01b03410c563f88a80834334fc0e380190d3604fc1ee81c307ae189c1f083cf1d9e0c545198a2f1c0e31a41148e1f0d7e10841028e270e26265453d8b950df6388c0d08e03250e099c6b4805516c1068669f8ecf07c20f3c1ee813f07ae28bc6348e1f0842071c34d83151466070400c82291c0e08144ca86270d7e1c4c5ca82d3038a284c0138ad51c4e346403c8a8124ea0c5c201840114b6179436d81a11cf60ddc5634a2f862a3b3c69f8a2f0d36324a517c69b062a28cc7678d3f003204fc1ee83cf18d22de418b8a2e96f31a6c519813f07ba0f3c28d831707ba0f8411481c70386296c5bc86b5250e35441028ede9aa335cc0018c648d7f1a6c31383e105662d0495986470dde1afc38a4c69862a309634d8c9a9467188c3138c9b08790c5669f8ecf003204fc31186150a9a0c544358c2514662bd47424a33984a00641ee83cf027e0c7c77781c7038a14a44e28a331d0a00bc0f44c25827e38aa18acd3f24ea0c5461284031522071c0e081c517ca00ac3f84c25952214a47774a91827e383a18ad27500320f741e7813f063e0c540e381c5138a28cc0188402862b2a443f88003000e00145978314952304fc6348d1b1c3129c622d837893bb300c01b45478776393218ac1c7038635949438de683cb1a5c529413f803e3b3c0088d3f03ca04fc34e83150842151c76f8c9b15210c560088d3f13ba37bc00287e323c2079409f869d03820714538851b022a2a4418183151d0a48bc6124a71802234fc00f8ecf13ba37bc0028c648a8f188c00f861514e2151c76780111a7e079409f869d19271084612cc9b1dbd29c628d80111a7e27746f78005003e3b3c0f2813f0d3a15046328c85083610842428edf08b2005c6728a7095230f740e083cf038a2a424eecb2f1b1d04fe6a881e5027e35ec0e381c3003e3b3c038845b1daa005c6db848d1882111445d922b250e399c1248ead13b904fe6d0813f0af23b5430a81c70382189c0e28079003e3b3c25c848d1b4e112408a88bd0606007400891ef23c23a1469f81e9013e371c2004bb9892237624eec01d1d0904fe6938e411daa1854313801f1d9e005c6db84b9091a04fc04f8d50827f071c0e081c312e2262409f89dc95af39146f8815f1afd2a3e31f929a8d6b1ad47008e9293773a246498d368dbb1b744dd4999838e0704790899900f62b5a35ac201040a39ba0f2c6b503c9275e0e381c1184925ce4b989ab00ba275a4dcc71f1b8921be0e381c1038621bc4dc8df7177201545474df780f601fc59a4de38af2111c224848510dd372e789871f1e45371e01a895885070a0c9384d3b88063a2235ac6b51a7525961f489649b5b16842d2899a9b4f146c00f8b231d9d1ad635a8d8e9a7734ec6c7cc631db534ee7548579003e3b3c69d8d7b1b1e3b545978def00122d146d0c0171b6d363e720859f1de6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c00d83e1050a35d41bf42858f8a2cbc1e781f50036070c0e388d3027e0f7418d801515220f8415e80211b6e0a1436e8af5136a30ac6bd809f0f7911361e7813f03ea0f7418d81c7002a2a440e1862f0c5a1b6c469801b089e1a644448695089a4d1c3e283f900422cbc2de8db712a20a1236dc62d0c5e0f3c09f81f507ba0c6c30a83d70c4e18742d685a925ba1a34597805b126633cc1fc85bd05f6078436d49338c5e18b496e8bf08827104c54846b58d6a352c69982031a6d085654881c1038a0852209c41301ee03d49664413952207040e28a1501e22b6218fc3dd079e04fc18f83e10572267464b88ff0cb225f449986d90825196631183dd0ede2a444c08a4d184e32645be86d90cb23d024c0c62307ba1dbc0e0898115de2c6458b86d90e723d7a4c0c62307ba1dbc54881c501e6260451c8a110cb23d1a47fca910382071447f8a351495267631383e10e221c4c4ccc6430fb1104e54881c1038a104c50e4933952224cc74d497d952207040e28a4d01ee03d45064933861a3d7a47fca910382071452580f701ea282a209ca910382071420948ad8c863652364c6390f75110e1ee81c703860f5c1f083cf1e26234c6c443ed804e1fc2142c3cf07ae0da454883dd03860f840e28d731bd634dc4e48ad5023227c2111c46f0d1e1b220fac1f507da088c009828483eb0fb422183e10c4e07d431c86350e2a04fc31186150c3a1f142d4861b1cda129c2a443ed88860f5c30e81f50c721eec1e780971cd60d9a142c223088607d431a83dd0c7a00641eb82f911fe188c5488615038e070c30e89331cda13ec2d683ef07da234c14280211d9e35ec4ab88ad161a061c62d493383ea18d431e84f5096f0f741f0822b07ae0be40e181c51a7e399c76f8eeb1e1237ba221c22303ea0f7431e83d705f223fc00984038c7218d431e83d987ba0f8411586270e2a2a440e28d3f1cce3b7c7718ee71bde081c37d8a00844707d431a862307ba1dc409f83cf062e22720fac2231c1a100c5978223027e0f741e781f5062e0f5c1f08443096e3b3c0a3836305722d2404b844f1265051e0e181c711a60f5c1e7869d03420d9c04b82450af209246bd8e41027e0f741e78317028e057c6f74147804e1f9c41e880d152207040e181c5028e019422d8d0d090a321407b83d8896f3b3c1f083cf057e18541eb862707f612fc25b837f17264a8225bc1c3038e234c1f083cf057e04fc597802707ae0d8c5588db71af639040a2815f15e237b2201c223027e0f741e781f5062e2a44311861507ae189c1f087c50d32100c1b1809725660ae425b83fb0a9224cc6db84bf1c82321c24a8ee69267071c0e0809b001e112c51983f490fb006c76744b79d9e19345c0440384461f1434c813f07ba0f3c0fa83170c4618544448c9b0c9a15243b88750844704fc1ee83cf03ea0c5c311861504461f146d781a125ba4aac326854907be3222111c13f07ba0f3c0fa8317044624cc1fc83f708b6106c20184438a7a110a201c3d7079e0d8c04b8579004e1fcc45788c3096e146c20184471ded12de09f83dd079e0c5c30a81c70382189c1f0929f057212dc04d887c92670f5c1e7822306c6025c09f83dd03ea0c5c30a81c70382189c1f0828b253e0ae422184b7013624ca221c64d0ead088e0fa86150c3a4aac11185ad03424b743268443126704fc1ee83cf062e0a2c43ec3df1b6d110e0fa92ab0446185430e85ad0d364b74326844307c20f3c0d082bf07f2116c59780270fce203412182491df1110e01387e7107a1fcc46183e1079e185430e85ad03420afc34d8579152226cc22d8247069636dc4bf814b08863922111c1f5038e070c1eb83cf012e0d9c0d0869b25ba326c3268223250e13f44d9813f07d22bdc0114223879e0f5c04b836725ba1934955862707c21a6c64d871303ea068415f8615097a0d2c09f8b2f004e188c1ee893309fa0fa46298af70ee2088c43e8db712fe26dc58289bb04022662499c09703ea0f3c1eb83672556068496e864d004e1fcc4578a9107ea106c27f851b1b6e34ec201897f1e062aa472241f58c2a0f5c30e83cf0c9e07d44448e25126507d63278631038e070c1eb83e1079e0d8c04b81f511a61a3c2268695089e0a0457182bd12f907d602d8c410c9e0f5c1e78363012e18c4786868d0c4e33cc95986230c2a0f741fa83f905161d5c3a68771085e12dc31383d7079e0d8c04b8cf300b600640fa897d9af621bc6db49338b5a36421efc97f0c2a189c25e8a91038a2c3c62a80f701e628c2013c3df004e399c0068dee87bf009c1ee83d71dfd014e5978e368057124422240278386071c01388d3250e016c0374027804e0f741eb802b00a600240058f0080a700ac1ee83d707c20f3c6468d6e80570f3c1ee802b00a62cbc1eb83e112fa000c0158d3e80a72674691402b838e071421d821f009d009e548813f0c46185468c80271af60024001802b1a5600540098df11bd2014c28d854d005a37e40078d9d126603c412e40538012000c6958013002a37c454883df00a603cc2948dfd005a003c499cdf91be218540e381c10c4e0f841e781c51b3a0afc25f849512662562029c009000634ac009813f07ba0f3c18b80528057000c015813f07ba0f3c18b89c5802634fa015cb2f000604fc31186151a7e00542a483df0056014e0e381c31536) (ReplayFast.packedGroup 6 0x5144c981c307ae0ad44b2899a860318d4321842f056b106422583f480a7051400a851b027e0f740e081c307ae0f3c029802102a60c5c17d82850c6a190c21783f5190218c2142c3dd07c208a410a933b0d6907d62248d82810307d4040822b93ae05120fac1450102051e4c986bf138d02060a2808112be051a040c87d010235446f781c3038a039c28081f51db502060a38ecf010236da105c53d260d0206754801500b602041a58c41041502060138a910fc6209c69f811901f63b543f988c301021122105c0270fe6230c02d814507c20f3c04b85a318c63c4c6c386db1bc5051e43e8ab7028e2cbc6f78c1d03421f947798015089212146248a910232339c0108db71d0a25ec29e8af483e718e48f341a1804e1f9a0a3c13f0c4618540d08549003607cc09f86150c4606842a4861d0b4e051c64981c7038a25740e08a09002a1cd4548861507ba189c1f08195032601f403d8a45144e101c25e8a3f0daa1ba45278a51252e25243448bdb16de195450b802d045507d601388ce83e704fc30a86230342152400a861d0b4e025c0a28a9107ae0f3c1b280531bde046469f41a18c2a18742d38097028a2a4409f83dd03820f5c1e781c514922d1c0788c9506ca0c5c0298def023227120a3ca91027e188c30a83dd03820f3c0e2854b14922d1c078831b1929051630a861d028a051c2d683cf07ae36420a3c14503ea009c0e381c307ae0f3c46981a11ede396c6cb87e7107a082c5978dfd028e0da47638097069e37420a3c1f50386071c46981a11cb6082c59781f31e16103400c8146841705143e241a1828a1c7438b8f6a828b07d4311813f0c2a07cc2a6820b153e07d42a3820b03ea07cc0138a91028a068455882851e6e3c2c763852307da21ec54481c3038e234c6cb81c101361f0c14385b91ea90a160fa820b028a06845588a910386071c469802707ba07041eb83e1079e0a1468d83ed190a21ac43d848501361f0c14380191dc24b246b985b91d2d0a160f9820b028a06845588402828b07d4311813f0c2a07cc2a6820b0386071c46982b5060205141428b2f0805051654881870d32070c0e388d3087e1dcc0138529028a1f8c6428c651b32209c242830706162a7c22c87c30af22dfc192815f0e3e110a192c3730382071c4c581c5140e00c42b08a9107ae0f8437f832515ce20bc140888f06a10c060fa8eee856b082c0fa8623027e18540f9854d1bae2a7c4dc420b83ea07cc01382b51366116c180820b1b7a375c3f988af0825082e0f981f5004e1fcc461820b1e463c2c18fc48d0889082e01381f3063e1f8c41387f3115e185431384b903ea188c09f854d15e62a4401381c7038207145538529041610241868be517c225ec4e680310026350a18fc1f303ea2a4472d8e451c9236942948ce8860306845f842b583e607d40138a91038e07041808e5b1c8a39242948c850fe21f8c242848d091621ac8f78da51ca606841ef82b501350c061dd8b2f03ea009c54883d90fc647bc18f81a1060210360138d971bae37f40af81448603082c20d8c5307b22a44294831f0342009c0f9813f07762cbc3f191ef03ea188c30a854d07ba07041eb83cf038a0c0418d89111daa312c730431f87762cbc01383d90fd620943f181f5063e140402d8411081a0064226440d9b2e10347b3444da3de104e38b8a910a523c7c6258dd28823009c0f98a9107b21f8c8f787f110d607d420984111ece3b0c74f83df1c5a374a209c1f303ea2a446bb8d731b2e38b41ef8d60882307d41ec805b03e604fc1dd8b2f004e2a443f588250fc647bc3f3883d0fe221ac18f8501038e07142068529041610241ef841b139a261c18691ff1896273c5fe440d804e37f456180db1cf20ba497343df9522071c0e083e1079e082c204848501360a1c15c8ee10d26294c00789ba87770c7c28081f303ea009c54883bb1e163bec7228ef70a4a27a21ddc1f51522346c30a861d0b52025c1a580270fe21f8c43d91ef1b960eec01381c7038232142428c4b1b8a068404d92551d6d0eee0fa802713d20eea18fc1f50c4604fc30a81f30a9a0c7c27b83df081a18743138639090607d45488d1b004e319420d83f2881b07cc0fa840c87bf0c7c04b83d7079e0f7c1b1440d9e16100e38f8efa87bf2a440fa8623027e18540f9854d063e13dc01383dd038e07041e781a125ba0c6c1ec8d1b190a1f8c644884323de0f7c6258af50c963a321ecc1f303ea338a18fc1f303ea188c09f86150a9a187499e428583e6009c7228ad7028a36f20f9c3d7079e0a1404b836306ce0c7c21781f2863f0a141eb83cf012e0d8c1b380210eb50a161e7813f03ea0f7418d80150c2a18741f0844d050a16a459788ad063e1924318863d0456008435a82150b7a12da10ac41304290c7e30a861d050a16b42d48b2f089a07d409f831f0b7a0f64315840d07ed0f6600a84030c610c7e1e7801507ae0c7c1ec83630f220f5c30e86c90c610f6696e863d0c720f6218fc3e103ea0f7400a8651063d0a16226801503ea04fc311861507ba0f84142859f0a961b7422786510c860c7e1148411063d113e22682850c2a04fc31181f50b3e152c227844b0c461874205863107e62e5c28c46dd8c92129c227c41925821152142c44d050a1924253844f0dd91b6e01082b6889f189c1f087c3115a1c52142c3cf07ae)) (q (ReplayFast.packedGroup 6 0x153c30781bd17ce2f445fa8c1306561f5c1968129027604f441a937505564dfc3a381b317fe01e404789ad08f70b4c05a44598a9e06f43ea833308b204a49cc8461125a23942ec8bf51826195c0c885270ef111663ea87590a36153c307861f004a113c0288c37186217942f08ae908e62ffc04780c6889f06f401280c9089e116423985b70bb211ec3ea88a1252612840668bc70062267a250c6e501de03cc0b5813b03620aaa23dcbf9006226c2239cbf5006226b222cc45917ee135c4d244598062134c4d7444f97e600c44d5444d87aa0f6c17d444b867e04c2221c513004d105e7708413830e4a9a1a8c5ef0b86142c1a880f1023a3a42208c00902be2d82206c155070e0d92205cf9708133edc1778f84880710cc1fa43ff89f6274427f43ed8fd208ca0d0c63507ea11e40d04027804e13ea1f3d25f03cd0f8e26d84e70c350f86439859101e1009e0138e5c854b009c15243df804e2baa1eec0271b990f660138eb087af009c48e43cf804e20ca1ddc0271cc50e7e013892886fb009c7094373804e36ea1b5c02708f50da60138d6a86a3009c2504345804e11ca192c027106d0c2e0138830860f009c5da4301804e2e7a17fc0270c110bde0138cd28593009c5ac42b5804e290a14ac02719a90a260138b9084f7009c490423d804e249a115c02716c508560138b1483eb009c5ae41c7804e2caa0e2c02716d9070e013873c8383009c5b44041804e01020dbc0270f9d068601387a0832b009c3aa4193804e1cfa0a3c0270da5051601386a8827f009c314411d804e0f9a078c02706d502b601382fe812f0d142b787708103009c02e845508b20fa4731841880bb119c22a405b88de18e43e1840b07e901660358d0880a73a5499d863706f20fdc3628683084619042b783410ed900b613782e51d29009e01681c7038601c422d88d3004e1fcc4618053028900b6631802d08b6016402d81450382070c02e839f1db5017602c879e80b7009c3f988c3028a08541b08c1d14f6051202cc145132601641a580970b4a271a02cc02d08de05144c980270fe221ec6bd805b00b21afc60b405b9af60ad4016846f004e2a443f988af0fe221ec0a2805b00ba2a8424289ea80bb1c847658b071eb1016e0a3814480b33cb45838eb680ab1a345d9405394f63b52016cd7b005a014c02a8145087e38da02ac145138e2f8c76a4053828a009c4c98d270af21fcc02a88c31b6e014c76a848d089101560e0814503860e7c4c98c1d028a349c2bc81a10fca07040e1839f0c3a0f5c3db8027158e117c22481451a4e15e402981c10386054c0e384850916026c11e82370566284c7a7402d828a009c30a862701020c040168d611b6232244c98b2f00b612e46e08d9d04563c746e787f110be374c5628da90c7a1c5c4328dd6805b0c040408027152200b46bf805d00b2361c291805517c2360a02ccd7f1aee345c0a28027152218540e381c10386189c0e28993165e12e46c18d65091a07d43f887f30af221ec4618157088a0d2c5bc823300f625644b88059023a0df42668b1080bb0c040168d7f1aee345c04081450276009c5488615038e07040db81c30c4e071402e8993165e016c25c8d831aca123459a8ae503ea262453387e705960df42d992a502da02145028849052a046c1e3405d860200b46bf8081152204fc31186150382189c6c385490a46015425c8d83091a2cea02ac14517c62d32016c3010102051409f86230c2a071c0e081c307ae0f84016899317c60a242a4857900a60154140827b0f86121402e80ad166e29ac02b898a80bb0de420d81c7038a0164056805d12b502b65488523182d01760e181c513ea015c5204059804e2a4407987f3115e0ffa02ac053004e2a444ab830700fa255402c402d952204fc3118615038e06dc0e1862707c20f3c02d84b912ae08ac4378195032625fc03e82b70daa015407883070a9a152439a802d165e01744d38963134213142df8749136202b43ea856318ee1f3202ec735060e255c548805501e2071c0db81c300ba25bc4e1837d03da1d244cb89d913b60cbc16487d5267d017639a83dd038e06dc0e183d700ba25a40f6874912c225dc05682f7065e0b243ea87cd12ce25341bb84c0860f2a444ab805501e6071c0e18972856b014c2bc81c103860ad202ac1c7038a01544a9894e860307040e183fb00a615e415ac15502890a260a28be31de102060a281c1038605540408579042a0d2c1448c63004e3c4c52c8eb6851302042bc8215165e003c1a58027038e0704144848501360a1c15a8d8314b235da15ac2150696016c0e381c512ae27b454880270fe221ac00c8c8b01e207ac52c8e808513016c0e381c503ea255c14489ec80b3015402c8c688513009c0298955152108ae0e189d507c6016402b8a84842b0a240a24081828a07040e18153028a2f8c77640538102014c76741f5804e488c0fa405380a608ac10a42858c864a2210ac1c10386051428d815302aa0f841e7802100b6005409f83dd0f1a0c5c4568229042a3a5435a422b8456014e00d8053028a1afc0e181c711a6005428d8a91027e0f740e0862707c20f3c010815502a60c5c1808229042a1ad431e8a2f03ba1c545c6824911fe0a143268649082e19646868af508b62652142c13f07ba0f3c0108317038a00541f083010452085435a863d050a) (q (ReplayFast.packedGroup 6 0x15d4066412786de046c1c98389071e2f141ca8a7f027a213c949816d00a21fe405080cf17961f540dd83d50abe182c26a84cd09a6267c5e48bd3018a17443608711095e120a08dc393071e02840678bcb07122f141cd839514fe04f41ea85af0bfe16ec2db8bcd17a217bc1dd80f1179e15c42b68a1b178e03cc199819d10a2118409380250062267c04580c681430e4c1c4838f178a0e6c1ca8a7f027a184430f80a10b7e16dc5e48bd1028a139427184d9178e267c5e98bcb0cae01f40cf88530d12044e5ed86d717b10286261839307120e3c5e2839514fe04f43ea81bb07a60dbc07b80a1109e4dc4949889f02d6157c2aa856301962f1c5e78a1b09c220740d98bc88143130c30c8bc5073604f43ea81bb033e028494988a10abe15545e38bcf027e13a45e5807d133d02865e2839b027a067c0ce84c30faa0dbc0b6816b019601ec50d87950ac6046c0de80a1125a267c27584e917a62f1c32b84b7032103de5e2813d0faa06ec1b78bcd0ab6228430592930ff205ac065807b0199033e1c98389071e2f141cd839514fe04f43ea81bb06de0f540898bcf01ee033c420929312824dc446d819f00f201f44cf80c7004a109c5e6855b1002228450d84c700922f1a213c39307120e3c5e2839b072a29fc09e83bb17a22f64173c7850f9612442c440f7871e0e4c0898bcf072a29fc2dd80f70aca2f32067c38f0726044c5e78389178a0e6c1ca8a7f027a1f540dd83d306de05ac06580cf179a03342ad881d00f603bc06a877f133d033e1c7839302262f3c1c48bc507360e5453f813d0faa0f4c1b783bb0aca2f445ec80cf0ac6286c40e80ef05cd033e1c98389071e2f143c2839b072a29fc09e81bb06de0f54067844f0f962f2436a86d717a605a6360871082270e4c1c4838f178a0e6c1ca8a7f027a1f540dd83d306de0f542aa8113109e4dc43fc929302d205b43a3889f00a22f1c26584c9098a267c5e98bc901920fa4375416987aa0dbc1e9838f07260e5453f8389178a04f41cd811310a223642aa85bb179a03dc2b8856d14362f1c07983fd075e14ba07bc393071e0e5453f85b717a216bc07b80f0822715543ea81bb033e067403c807d01de03cc4cf8a1b018a031c0238051004a01245af8bc70cba131c1fe842711620a3494988e702d216ec06592b51799033e0dd894512964a4c42a88ed02da067c265805100f2033a07bc39307120e3c5e2839b072a29fc09e836f07aa17b45e78bd90aaa1ce408987cd128a252c9498855033e067403c807d01de03dc079899f1786286c062891300a2032c0b4411387260e241c78bc5072a29fc09e87d503760dbc1ea86d50dae2f4c38887130d8219545e485bf098a227c450874b26e24a4c50d811300f51e862eb85ef0be62f645e88bcf0f0a1ce43e442e7833a213c94993710faa06ec608816d01960b9c44f855f0ac62f1c50d83e902722f240248057133d0b9e26384c5178e0fa45e441b381de0e4c1c4838f178a0e6c0ce884f25261fe49b8861f098618641ca8a7f03760dbc2df8c1102da032c02b899f09d613a426f8bd3178e2f2c3eb8747113e2f3c2af856117aa286c1a385410a3104c609e814115be2f442f881b281ab0dbc427929302da01443fc937107260e3c06a8501019a032c1e983d5026204e40248bc70ab21e7c30587d705ce2f4a3cfc393071e0f5426684d317922f4c375c6c124ee4b8a098c61f0aee15d42b580c917aa2f1c5e780470faa2d7c3a3833117961bac5ba82c3176d01ee5e2839b027a0f4c1b783d5033a067c0778079026a04c41c0881d0c3e153c2ba8bd5179e2f1c07b8bc300f6267c02380c516be0144198865d02da21149878761075f1ce45ec407b8faa2f141cd813d03720dbc03d84d5176e2284949816d0142226419883af16bd1e3626688a1252605b40288057019f03144cf40cd819a286c0678bcc819b03540668a1e8eff06e4265807d0bd22eba3bcc3ad03691d8e2e584e101e101662728058868f15dc1a3876c8e8b1d143e441bd837a158c476475b8fae328a23dc4d708f51d6626c931c824f03cc09347558a7213fa110c3d5071e0e4c0f082208e930a74149901a8e7f17dc565473d87060eac05646ff8f8618e4113811d15651ba628580f08dbb1a742d283610f2d1b6e1288c750efe08ca369c207185e32d235fc4db08791ad634a86a988e20702352c48b0526499a07ec30d0a5203f232cc3d50792091411f8697057d19468828717220518a67db87171f71189e84c85212139188e8258205209d18767dc871f1f5d18561018f828c13093c76e45e587ba0fda2d9c201000e37ca2a3c24d00164bca293c59108ad130638d9068896f1c5c3b144a1a0d60bbc8ca44738e36446222cc6d50f95113e2ed84c508810f0e063832b8656023c0488adc86572b940468bba85570b1c60041178a9e183c30f81bd0a36045c06680cf17a22f145e68bc717a617640a0856f0fae182c4728bd510964dd498788b30666195c0b6819100a2113c0938529084d045e2a7861f08b20aac0128117182611cc3eb80c70192014461b85e50bc22ba40478bfe822f00942a7861f037a176408b8c310c16014442580c917161a944d14117822e1f5c5f48c15028215bc07681591bc90aae2a781bd05561764195860b0fae0f0c5f4814106590cae4259375171604a41958bc48557) (ReplayFast.packedGroup 6 0x1ecc3b9874d0f8e15ac4a38b1d1435033e1ea87130e2a1af459440a387a60f5403e80a30e261c54594876a81470f5403e80b507260e3c0178bc70cce19e45af8bd90c621acc38886d50dc61a4c5e580a30bce0e4c1c4838f178a0e74024839514fe1cd43b287cd01e223344a285d117a223745e481410f0a3a62055cbc9179a2f44266877681470e4c1c4838f178a0e741ca8a7f03760f4c1b78d9b0eda0d1c5e7854f0ade286c06685e3179a00d419785fd111604a44cf805108c20ee43cf88e480fb19b4026c6bd0e2901261c9838f005e2f1c1ca8a7f07122f141b783d500922f2403e80ab009901f63078393071e0f4c2af85530ac22f545e78a1b0eda1dc42a18c1f2571013626684b70bae06ec3c6860b00f21fe40d98adf0be217dc5e88bd917961e142204049871e0e4c1c48bc5072a29fc25b85d7005e2f1c0dd836f07aa01244cf804d15be0e6c03e894d014602d430584c709a62f2c5e985ef0d822f645e887110f0a116205ac38f072602ae3e88bd88147183c2eb839307120e3c5e283d30abe154c5ea8bcf0eda17b439a8bd117b21e143e4407d86de0f5442587f902da06cc02880790189013625b81bb014501261c7839307122f141ca8a7f096e00bc5e381bb07a60dbc26a8049009a286c2b0807d15be028e2f885f70bea2f445ec8bcb179e1e143e8839d053e1d1a03ec5d70736028c03e8bcb0be62f645e787d101e639fa051c19f10a64dc49bf889f078a02d2026c36f072a0e4c1c78a7f07122f1425b802f178e01340b580cb07a6012426a85d703760f540558adf00f6028c42980d526fe2f5423d80b517a60b3c3608d5b16bd02ae30785d70be217d42e08bd117b22f3c5e187850fa20e742a98c770e89028e26a85d7037601f403d8bcb26e217cc5ec8bcf0fa2154c44f404d89aa2f1453f84b70bae06ec420884b0156250446d80f515be01f45e585f317b22f3c3e885530c1501265e28a7f096e183c2eb80250062286c95c813901de032c0b58841015625049b888db01ea2b7c1cd819c805f0e541c9838f14fe0e245e283d306de0134024899f005e03c425b812502d605b406580571792028c012813907d20332051c38f07262f641b7838f07260e245e2839514fe06ec0268049133e00bc07884b7024a05b402b8bc90146175c3e881310be217bc15a8adf17962f3c60580cf0996214c9b88bd5113e4dfc2ab847b14362f4c33b83be82630dbc1c7839307122f141ca8a7f03760134024899f005e03c425b812502d605b402b8bc9014601442eb8bd10f0a05142c38589026210fc5e78bdd07d217d43d68bcd02ae140c874414587260e241c78bc5073a0f5447088b71042252c23d87cb17a61b540b440a381e2175c051814515be17c42fa8bd117b22f3c1ce87850262238414fc89506a5051607885d7073601f45e5813f0bde2f3c5ec8bd10fa21e1409888e111b622dc3fc889f1296067428f87c88263161c27783e9179904965e28a7f01e212dc2eb884112824dc446d80ab01ea2b7c1cd807d033a2f2c09f85ef179e2f645e887850f9214942c340f58bae17c42fb8bd117b22f2c1ce82e68157210446d93711282212c5e28a7f096e175c0dd837b179e06cc56f85f10bee2f445ec8bcb0fa20e743c287c90996161c28e860a805f0e3c1c98049133e0e5453f8389178a0dbc1ea83c90c1e153c2b985670aea05145ea8bcf14360ccc0558079005e21340948057106a2f249bf847b17a61b0421b8714815702a40b5884508c2049448b80ef036a2b7a054c13b026100be1c783930aea286c2b98bd506661f542b38bcf072a29fc0a2854f0c1e06ec1c48bc507a60dbc1ea83c900f200bc05480ab01ea05ac09d813d15be06c407786e502cf178c5ec40f5908a21249498461078e228448b83990bc201d656f8bb701322f2a017c575143600bc5af80250ae62f541998567179e05142a7816f10822114423888508c24dfc0928a7501ea2f4c5e1867b066e08a45768bb703c61b541cc82c5053d01261ca8393071e29fc0dd8389178a0dbc1ea83c90092286c03a860f0a9e15cc2b3814517aa2f3c3ea833302ce009406480c700a205bc42288491096118448b8adf011a023c5db8bcb07320aac2f083c717a6182c16184c516be2f2433d86c125c5059e19987d5065a213409d813d00a204c456f80c9011a06c40258bb701de2d7c1cc82c302cd12de09e814115be17c45e8407587aa01d4064800f171d109e46d858680eb00fc02680f10bae0e3c1c9804914360e5453f8389178a0f4c1b783d50792031c00b8019010e01d418b8adf07d22f0c09e839b019a1d721bdc5d7178a17d42f68adf126a06ce1cd819e80930f4c1ea80492576005c063404d872a0e4c1c78a7f07122f141e9836f07aa185c2e887af0b9a171c5e48bd10282049c422884708c24dfc02681b300920dea0d9ca7f179a286c0d98075019106ce012804b116a2d7a026ca7f179206cc5e28bd100ee267c02b84d1009a03b47e8878517b10136026837b81d604e2026c025009a02dc1678b5e8367032c066813906f600940248b5f133e015c26882cf016d049e0b6816b00ae032c066899f009204e206ac11b07260e3c05080cf17960e245e2839b072a29fc09e81bb06de213c42a9293129605b40b587a1024e2f1c0a280f10ba217345e48bcd00ae03544cf41458ada)))) (q (q (ReplayFast.packedGroup 6 0xb444668b5f0f1219cc0cc40498d8201f438892b3119901161c98389071e2f145ec839d072a29fc01785b717a216ec5e683bb179e16fc5e486030bf216bc1b783d50792046c39c8adf0be203c42b68571143601245e986c125c6011432a87731a820292024c333178e2f3c39c8bc5073a195c0c883a512460b4c1638941133e2edc94b808d0daa1b5c15f82bd1796008454140458d822332017c393071e2f641c9838f009a2f4c024802f178e03cc07880450ade2f5432b80ce808b012407980f10a9e01d41c9838f005e2f1c0268bd309a602d41ca8a7f07122f141b783d5079202445ea8657011e1a843d680ab0bc62f3c2b58a1b019a03b484087bf0f82029402286fc81571a840dd83d5079223b407b81bf1232267c37e88ef0daa1b5c5db8bcb06562dd459982bc8123153c0dd85690aee2f3c50d80cd0bc623943058c3708c2212c028816b027604f456f81b101de048c01280310192267a03ac393071e00bc5e3804d17a6134c02480b5072a29fc0dd8389178a0f4c1b783d50792195405580750d4218cc3d880f117b2153c062856f012103165e2839d0caa2f1c5e984d317aa19fc320864506322f0c39d83270ec219a4496930f133e23b43ad85e70bd62edc19582be8123153c0dd85690aee2f3c06685e311da182c61b81bf1232212c028899f0dfa23bc0b580c50dae04f4195407587260e3c0178bc7009a2f4c2698049016a0e5453f81bb07122f141b783c901222f545ec839d01e603c42a785690aee15bc3d98bcf019a1dcc2f188ed0c16252c42587cb02d61b5c36c813d00ea02a2079c0b507260e3c0178bc7072a29fc1c48bc506de0f542e885cd0b8e2f245e68bd10ab203ca048c65507260e3c5ec808f87260e3c0178bc70abe012405a839514fe0e245e2836f07aa023c07885d10b8e2f240798bd0811f0e4c1c780cf179a0e245e2839d005e2f1c2af804d17a6134c05a839514fe06ec1b783d50792185c06a8bcf0ad6286c06681170bce17ac5e58adf011e2f0c39d83a5014a0b4c1638925133e2edc9498091015205aa08bc333037623943ca8c3708c20b4c0288129133e009406440d58bc61ce4476894b0f921dcc3d940cf87260e3c0178bc7009a2f4c26980490b9a0f640788bcf0ae2178c39c874b143502ae32a8393071e00bc5e3804d17a6134c02480b5019e171c07880d51436045c0558bd9179a0f642b78bcf17aa178c39c874a822f153c31f86d50caa0e4c1c78bc709a60e5453f81bb0d421c1437e856912322f3c0b388ec81570e3c1c9802f009202d402680cf0b8e03c406a8a1b0a9e02ac36a8bc717a6134c1ca8a7f03760e245e2836f07aa0f245ec839d022e15a43d98bcf0ee6178c67c411797b20e7431f86d50caa2f1c5e984d303762f5433f83330c5a4a4437782d3133e024406380a9004a200206ac54f0daa0e4c1c78bc717a6134c1ca8a7f03760e245e285770ad62f545e78bd9073a178c39c9344819f02ac242863f0daa195402680b5005e0e4c1c78389072a0dbc1ea83c917a20494067811701aa15dc382412587260e3c0178bc7009202d41ca8a7f07122f141b783d501e217442e68bc9179a15640798bd8822f0e4c1c4838f178a0e5453f8bd1028202ac24286d50caa00bc5e3804d17a6134c05a81bb06de0f541e486170a9e033c5e680d50ad62f3c27785d90f66227c3b9842681ab2f342a78bc514fe2f440a08bc717a6134c0dd8a1b019a045c5c58bcf108e4a4c2b4868911422f545ed81610bbe20044cf80250785033e1c9838f005e2f1c0268bd309a601241ca8a7f07120dbc1ea83c907b20352055c6d50caa0e4c1c7802f178e01345e984d3009202d41ca8a7f07122f141b783d507922f2c44680cf17a202ac2e683d901e203565e78571022e286a067c5c70c7e1bb434987b281572f342ac84d3037605042ed88ed0c1624644258b6f17b62e2c0b68b5f133e033402880471d7501361c9838f009a2f62051c105103901361c9838f01462f540248389178a0f541ce80cf01e201345e486c10e2a1c4432a86d501560f642b88bcf1436178c39c92971c3a0292055c3d507260e3c0268bc90d821c4436a87150caa012406780f101560e245e2839d005e2f1c0518bd50abe03545e785e30e724a5c4a3930f0ec20cc45af87b30ce22a3a06ac393071e2f343608389178a0e741ca8a7f07a60dbc1e4856b14360334092873b178604c456f813d0bd60354400819f004a00c403c8b43133d04c6088831a824b0e740528923124a250494987cd171605bc5e58bd100a21d62026c04907260e3c01783d508b604942f18bcf07b20fc431a804c811f279420e808f0276267c0188800824b04941c98389071e1e0c5e24125872a0e4c1c78a7f0376012405a802f178e028c5ea855f099a227c4a0845b07122f141ce83d50f921f2c39c86d5179e1c441ec86bd07e103ce26681bb02821e1422785dd0f1a2f2c305807910961fe40d9816d15be015c047899e819f0e4c1c4838f178a0e740178bc701462f542af80b5072a29fc0dd83d50ba21ec42e38bc90e222f4426686d50f0a177467c40ab87260e3c0178bc701462f542af8049072a29fc0dd8389178a1cd406780f10ba217342e380aa819f028c01780cf01e6033c32083d50e2203d635e87b881e7190432a86170e6a0e4c1c4838f178a0e745ea86d50e0a) (q (ReplayFast.packedGroup 6 0x15e3da839316e1013628784fc80931c8486c4047870a02b41ae8280808b0b9433d8aec806319dc5d2402f87260e3c1c4839507a60dbc5e28a7f037600bc261861f00922f342dd808f0062267c27584e909be2f4c5e38bcb0fae011406580cd026a04e40488025008e239c5af828d0cb610a2022c393071e00bc018899f00922f3427284eb17a61f5c26f836f07a60e245e2839514fe023c2dd8611098618640dd80450c16239442588d502d62e2c282813b17a213b42d485ab0f121152022c393071e00bc018899f09be0132018c3c906de0f4c1ca838f07260e245e2802f009201d453f808f179a16ec01880a902d6211446a850880630f241b783d3072a0e3c1c98389178a00bc0248075006229fc03c8045009b02845e5404589b213745e48bd300ae037452a403194fe023c5e685bb0c22130c30c81bb006203b403d8bd30fae30dc44f860b00ae4a144258bc902d62e2c270813b027a02a45e88bc715be01e40d88105267a2f3c21f804507fa1262018ca7f011e2f342dd861f009a04e450d808d0fae34b45e9803109ce2f1a046c61f098606ec61b860b00ae212c5e4816b09c202a45e38079011a4d4a026ca7f179a16ec26181bb004a01ec5e987d711ce182c9bf884b08f601340b5407594fe01d45e9807b89ce138c1f94075819a0f4c30f80cb0272009409a83c906de2f140478bcd0b76130c0dd87d700ea015c5e484e109b22f1c5e58091113e239c9b8828d00f62b7c0828bcf07fa1092048c5e10bd22f3c0828ade80eb0b4c3eb8bcd0b7618442618619037601d405b860b10324a4c0b6813b027a05040548adf17a204145e7933d0bc2127c5e5408f979a16ec30f85fb0ab2156c2ae8551178e2f5450d8bcf09c2136c27484e717922f2c4cf8bd317b20e7436b808f024e295409e80cb01462b7a047c841108e2504344929717b61cd432a876e809300bc1ca8393071e29fc0dd8389178a0f4c1b7804917a6139c27584e3178e267c5e4808f0c0e157c2a9856117aa2f3c50d83bd02ca0efc3bd8bc316be032c1cb82cf06462d92047c39507260e3c53f802f00922f4c2718bc90b7e13745e584eb133e130c0dd836f011e032c52a884710964dfc048860b0143179c5ec4091872a0e4c1c78a7f005e01245e984e3179213ac4cf805709ce2f1c26187d5078a2f5405b816500662d7a047c39507260e3c53f802f00922f4c2718bc90b7e13ac4cf805709ba2f2c2738bc70c3e130c30c8389178a0f4c1b783c9011a01d446588b9084a19f41fe8bd10fee2f3a03ac84b104205b4058804d80f202a2024c02f0c3e130c1ca8393071e29fc0dd8389178a0f4c3eb804917a216dc02684e509c213644cf8bc71796176c03a8bcf0e8e154c1fe884b11ca2e2c45980cb084a023601280310272286a03ac393071e01245e8802f009a13645e585db09c22f1c272899f072a29fc2db87d7098606ec03a8bd50abe195c4768919022501d61c98389071e2f141ca8a7f00922f4403a8b8b019600bc02684d91796176c272899f0b6e1f5c30f84c30c3206ec1e9836f0eda146439a8bd90a820e7436b8ecd1d4e4d1408f8a1a80eb0e4c1c7804917a200bc02684d91796176c2708bc7072a29fc2db87d70c3e130c0dd8389178a0f4c4209293128222842af8bd50eda1cd412c8bd8809b0e4c1c78bc917b20e4c1c4838f178a0e5453f804917a205042db802f0c3e18641e9839d0f0a17740268bd50eda1cd43e48945252623745c58587019613b428c404d8bba0e4c1c4838f178a1e141ce839514fe16dc3eb802f098606ec1e9836f0792028456f804d019601d44a588ed037a155450d80a3179d01d63e487cb0e721cec36b86d9179e2f0c5e58bb701322792026c5dd0f0a0e742db84c303762e2c04792930f92228439a873b0ac62f0c50d8103063501263eb802f0c3e18641ca8393071e29fc1c48bc500922f5402687730f5a2f641ce808d179216fc03a8bcf09ea146406580910bce2f2c26f84db133e01dc5e383f500ae195c31a90010e363ff2048c39307120e3c5e2839d005e0e5453f836f01422b7c04787c90e6a1cec2de81111785023e2df84c3037625144a5929311da29542af899f09d22f1a046c4c309ca138426c899f178e2f2c16986570bce3a8a026c393071e01245ea802f0c22130c30c804d09ca138426c899f178e2f2c169855f0cae1ecc35084690e06169c48784ed09ea235c5e783fd0bc20ebc29540758aaa1f5c01784c30c320e541c9838f14fe06ec1c48bc5073a0352026c39507260e3c53f8bc90b7e01245ea87d70df200bc30884c30c3206ec1c48bc507aa0f243d98bd9073a18e436686910d161a3c2d384f5179e155439c85e301424d1456f86d70db22f2c5db8099057901263eb86f9005e187c30884c30c320e3c1c9839514fe0e245e283d306de0f541e4876d0ee21cd432080490f6618cc02686cd0d221a2c34785a70b5a2f6427a813b073a2f3c3ab85e300ea4a5c36b86d917962edc26d82b903da1a0a03acbc90b7e06ec4a2894b252623b40b5855701961dec50d404d8d6e18c2024c3d3005e187c3b687710f12326a022c4d9179500be1c78393072a29fc1c48bc507a60f5401785af0bf218042dd85bf0b6e2f345e48bd117b20e740228bd50ade03c43b687710bde1cd432a8bcb00922f4c36b929712921a2437e87010d42) (ReplayFast.packedGroup 6 0x3012300c51b0bff15e459140ff830e148c07f45fd8636186c299891b0e0e064a2fdc7f3118611249088c848bf300043f1922b23c220e22f5c85f10d620e22f4c15d16c115ae23c83f2878f15ac1e345e7867a1cf22f1c2690cb117860358b9c8bbf0e4c3638d4c85b700ec19c92b8842718bc109862d0ece1a04568819d05b616c22eec68b0c661f6a2ecc2911be5175e54587148bab01bc038824913f9053604d8017164e0534038448184a212022e8c62d2485170631a89f70c3e39b22dfc45f02be002458445bd910615b42ddc4ad01e116be1028e8681f7061c08c80fb23ad16ae38b9172805f00bc3da458988e22eaa2c0c4ab01e115de38d91868ae73c6404145678ace15cc6038733183515ce398872f1811159e5eb8bd50e5a2f322b1cc432051158661c8f191c09157659e91768ab729e48c244c1898241c22acc00700163dca2abccb9223115562aa918f0b0645da2aac57f0b02460a2a8c47d07e5153e1ca85d48a9300243f54543853a0822297c24d164914ae22f80091035149e12783508a3f12441a844cf899e132a28ec8611c11142618187568a0b475c4128e7089df0d2c3cc444b8c7a34a422582f325760fda275ce110cfd01d603a8244819b033407544db8b1603c226ac29d1379134e210820511e20dc2268c51325e1132e103800703a1067e1e6819e8167171c05943478b460d1a168c4a705a1047e323811e84430f4c110430b898e0c2a25bc4b725cd0f862cd83e0808b18f4022432f8bd60cba264c5c50eb1088e31c8222898f1a5c3d144c5803224aa261c00915850dce1508372808b0e8c23f827702c60f4402292e9096d0b7613f82dd23d9012e274804b1ba912f6148848d03ce4ac422244b79d2a18f496f837917521a1c368868b008900e62108205007233ba250c7570e9e274c19685f50ad203c224cc69d174d11a612b8eac82ff0f540bf40c98aca0322230c5f30dd9116626e86f687fb1eec1fe43338666468a227d03d0e2e40fa220d171126e43da21dc71b200510a62578aa0884f12349964377849a0dda06fc0df1a8a0f4c95a4425861a189a20ec19309fd10561d5816106c50ff61d5879087b3123473243318756010207ac0f50662188a1e3c5c50bda03c2166c2cd09a61c0a1e2c64d0a7a1062115c2fd0b3203c210fc43b24ee342c10f80e1009d07d60e2846708da08ac0fa92a087870c4c18880ac819b033427d43bf8b924d321dec29d082d0eee2378639265e2aca1d8c491246228821d7c63908de1f0c35d83a68753129424d80f10ade04e21d3c3f907ea136c1ee42b1983e49dc21d8c9f1a16087c035804f067e0ac21d2c35d01590e6e62c800308be027c45d880b00c5014e10f843b00a50e660b8806e86ef3a1c184d1e3247d0b2e321842f0c6a19fc2b78a3c84bb14a4186825c81a7125469c829d10ce241c36f4037800e0814210852313ce034c4538309060a200c91588eb006e32b40e88663059629d41bb8d56872f001473243918df631321bdc41b14e10dbe3908fee86cf21dc48287810dc10d4614c8ea124f24c821a3c3610ffa056c04983b313c50cc6100820720b501f610384a0806300c403e40f59f1218547c0403181ea0cc407a8879006218ac38a86c107e100c607a887900620f6c38a86c125bd0cde10082031f4d03d6323870d0d821c4c1ed87710ade15cc07a43338e36462207ac62b07e101f603e83d507b61dc430b80f50f7501f619b833300fa4acc389433781ea1c541ea87b486670ccc19b876f0c2e18c435987150e1a0f5434987b6866f0ccc1ed87b90e290cce03e833187b61daa197c3a70f910ad615a85ed08f20f7a196c6110c3e1522195c46701e10c6e9b08b2906364a7a191c0cb0885017624d805c863718cc1de8ec913f50c6631a844281cb05c407242fd89fe13f4173c53705cb143c07842d380e20e4403942d18d2a192420c876308a90b3e46284e109050b1e1e583d306c90b162bf8b448573127c22a42b789c60f7a07dc82901f50aae2cc8754837706ec0dc8e8a853f2a1c3a9428d8b9603c212cc313157907b649d82f8837f0efc44e41bd8c9e38ba0d9c32514c506c61d483b102a5067e39e83b302a50676327820f062207e20c8c4951a0d060e38d91bc82df187c980416da4ea1fb4190416b8ae61db20b4c42f0c8618d429e8419147a0d4427f41678c6e4b620b2c47f183d05861e483d5056d029632380a4828b18f40f081dd05d207ec7388aaf0a02261209cc4fd09f6162c29980f0826b1684238846708da144c28580f1025204c62fa8b768253056c0aa83870305049e75084950c4104963d293730bde11d4559863905d64b7c2b6932901e1048e1888313060d047e349861b16ce1c2c971411b884224f46564117826e368c3fe41138cd6020a01cc809007104464bc80e8820b05543bc815882070f541ed82f881ef169459640f38b4a2b6c5f140cb8b42032c27f40ed817a01c2073c4790de903762898c2281ab144c99840cfa6a2039a066c96b01cd032e31685a107ae13f2064c56b01cd030e16f80c2818b05c473940b58b3e13f2058c5ef175a0fcc26d84b909f6162c09f40aba6c215bc73640a9882a1faa052c6930ddd028e34c8526814313a401f80c68123159c20386be811f0f241ea82bc811b4ccc16a83c9057901ee2f784bc80eb0d9c17e83ab0485))) (q (ReplayFast.packedGroup 6 0xefc2b580a7145205f4824886d05de43521dfc4fb0a6614e427e8443019a18b42a787910ce60efa3b1c2030e951d8635290b911fa150436c90cf040643243a5d0d31f221d2c868475da19a1bf435e875b8a7a1d6639d84fa8e9710843a3c48b12611d1623c83f48e7b4c840b6890a8e77142c5984739849a215a35eca730dfa358c31a90cb25ba4acc35286bd0e721cec22190c5209200343f8885f21a2093c8fa90d48e77431c87090df0e1a436a39cc01502d23e4c86390e121be1c0e10087028d7b1a9431a92dd256642f485b90c1217e05a414990bb0d7a122c43b88bd088a48fc22d928107ea317c48547338fe62c2a398c7ef112d1af6149848b0e0d17f618d85fd0a3614cc24283e70d7a0a1c05246bd8c5a1af426e81930f1d1cbe12783098612225a396c24f052230e49258eac8e27093c42b470d8526122c61c870710ed1c2e3f18707920a3722382c45b183d124e86790d514d24122165cc9709260b2c8f8470385263a1c8f18c388b2316440ca46a58c724b4a1b3c29309160d9c3c187870dc230a4224436789160a4c352836704691c067c8800f201d1bf686b86ed8e2e4352345c0450d1625b201cc52300711496292830d1b6621a48ff46eb892a0a741f346e987a64afa372c64f0c7a18c422182110427084c6b345c98b9216b201cc005023200e207ec11901f9086e179821a8dc7477c2458c828b8318e42e04535887214d2253c4a705c91b6632393610ade2cc232cc48b05261602146c4d90519103632c8fe482b710340ad46d7879a0f541b246d198fe410a366d25f03d11a1e3ab84ba8cf7093c1268ff28bbb1c6483845bb8af249ca2c5cde1231d0f5e27e83d709fd1606210925316a113ce8a091a1069e4342252d05f001a43ca24fc2770bb910ae326874c872b0e5473a405d88561b5c02e449d9f423efc1018f9884471b441118686827304e42ca84fc88a31a54228849d0b01115626e87c2844718cc4a1413fa53a144c09f83f2831f18e43478223044e063c3664393893e16ea0c7c393031d10b621684a48833162c02643ff9a1a047423142e78d2a115422b849d015d08ae28782e7083a08ac1ff8418885b142c21683f2894b1b6402e867b015e129427946d9880e13ec36b842b0d6e13fa36bc62d07e91b1e38b90308d83460c3ce917a8d7f172c37442d989ca0b6235bc50b015d120637d829309011ace89c90c9069e45d2344c44d07160a021d4c64d07521d3233ed2e715fa329a24dc18517dd114e238832302510b962b282e4880f14c429b832b080e19ec3168452880f14dc298832b0936101c17383f288a714dc298832b08a610ac1fa44538a6e14c419580af08a519ee02e80af08a119e609f8e568cef095c17788f28aa303c430d85510c6a10f22a8c50f0aa119ce289817b0ad603c230dc50f1999174e127927e8b2310ac1fb453b8c8610bc31a84ea8a6b10d4078450384fe35346b6432b88da0caa279c04d01e1138623b84351831136e13392e6894f10d41fa44118a1e163427e43cf8c72184c1a2847708050d1607881930a7613fa168ce21241e477a0e1c49518c103ee2918b22810316841e7405b8102016c6f040a984ae093c7f440818102016c55140818102129c32493351942165427a82d08103129c34a80a901021152054c0a909f902be2ca84da815316542c580f10a6213ea040c4e3015d016e253869500362a841a28021003e00541928d9308aa166c2c884e101e2070c02d80a908de41dc7e08005010102a623790ae810314d486f9037239641dc8978187061a0464054405b894e1a5422a846f094e1a5422a8d930b22166c00f832509c203c429a85d300b619242bc801b0102005465583eb0832146c38f80fa80b70d1400f8a19094e2a8400f81c30d2a115402d846f2105016e2538325003e070c6c985910b361a5422a84e101e2020402d8ba7195618f47eb90b32112140c26141c38c92129c6c9859b0d2a1154208851b03851046253869508aa364c2c8859b003e0c9427080f10d4214d42e985791542006c00a861b0ce637fc07dcaa101f63e547bf841108e23dd207dc0fb09e6140c82040fb81f619dc279c4f319c2234233bc50321cd19ce7e290e5207603ec85845358c92047c29a87de8c37186c2538d930b22166c00f83250d2a115427080f108b6020400a801b0e3e40347c68ba7195618f47ea8b55210d186e38f85d3064a00542538aa100361c5c7e190e301f640e22e9c4a71b26166c34a84550c92174c0e1c1c30831174e2538d930b22166c00f83250d2a115427080f1068a14d4697871f20e5152e1868d9889c3192430f84e309c2186c2a5841888771c7c21d407d80fa10221a2c4a7068a174a338c71b0e3e45921a2c471068919b67d18f7705223e72333c71f1f710d1632484a7068a005400f8667154202046c98591019d199e19f87a8868b129c324834507a6020407487a7003e005495c45d38d2a1152040c649094e1a540404345894e192434a8081094e2a8434a80e901d61e9c1a281811a3a174c228465d88de1772290c29116a11466106820f01590eee23783bb044e0fe49948518855f11e403942a38a42312a020c2a3055e010439e82448cb73fe438b8ff68cb31c5c7f146278996188e41d8cee8c431c9c33246159fee182e38c8ffa8c0f18e47f9429f8a360a7a301c4951cd2) (q (ReplayFast.packedGroup 6 0x1e7c00390910f4700447d1479f8d322e9c242811d212244fc0088e651f451e1e2428814824b02a434c813b08e22e9c22b82d3011602a4238869908ae166c5d3848509da0bac02d83fb023a12fc0928bdf001a1c7c64287e30fe24cb428d91e110f6106c38d83f507e61e2436c9040824b02a434c84ed023a049482e900520d60b74836476b8406408a257c291241641aa228c29110f630e221dc4df05a502a621d80a90f0d10ee56080a988761dac05483af00160c9425740a988760c943b580a900161fc442f906908a21a640058315230a11bc1138c1f0af23ebc93589f30b651dbe0078fae8ed702a40058699062a1dac53c46cf801e3ec2261c71b001e3eda07ac199197d02a60548787158202a607a80a909860c9400587f110be1b3c8c244c38152093421d80f50d3218d40cc83250ede34bc67f84c310f6297c91f8d208edf0ebc261c00b095f1fc442f8451801e1dba054c0f5095e02a42288cff10be1eb4101879e8153002c3d687a7015112be07a86990c6a06641928d5488a30c9482f40a9875e454c0548b2481eb002c21d87f10fce217c43d880d095e0934367923f0ed603d48fb845b1756464a07ac05b095e1dac00587f110f6093491f885f0d9e1c7c3f1800f01ea0ebc8cb8451232512be00587f110be12bc0078337191e130c82e879f88624512261c3af228112be34c871f0c6a06648a34451975612bc08f40f583c603d483f83bf20f910ee02d8451098610ec34c8ff1062a00347e78ac10f4e3fba261c00b08761a6418a84c3064a4612261c43b0d32002c3ca443b898610ec3c3c3251fdd10ee26186990c6a066421d44c389860c9481084c30d321e92261c76b064a002c3f188270fe2217c34c863503321e7c3c38d2f2316130c2f5850124ee3eba3c3c3af00221dbe8c384691f5d1dae34c871f0c6a066465e44518f0e11447e4901500161fc442f86cf204511463c3805b0ede1144148876b1fe2080c905886723d60a4461c85b30bb20034329cff31ee61d9c11e8fce88a33f9c00587f110be21ac3d682032416323c3d4845125663952228c3fb03c644f42cf892f09fa194c3d1850b08a11eb68a8859f251a41848ae925d09851dbe3c3876f05221dac55f920b10ce47ac61c86ff1fe51dbe3c38fe700161fc442f913f0406323c3b787a98c7245023b7c76f0ce11e9e2cf928c8edf002c959876e8f0f1e1c7e48787202a18d412687a72042110c45489c08f4f1a643c387a58c6a066465d47878f0e1e943b582910b663fbc7b98c1f0f4649da3d2c6990c6a066421d876b0f0f1e9434c8a530f0d1e9634c86350332307c93b8671227a1e8e2e5846f0b3e32c23d0c41b1831152e294854a8f3f463484e830d154d0efe32383be86e31fcc3f188fb06e11e363f8887b052230e48c34785802242723c1c203077d1dbe38d878522b91d8638f919e80b71dbc00d87830ede016c3b0878d14591e5618a8a788f1b1c6c8d184b31f6d1e2e14987f110d621ec497871b2416367c5814789852230e49058b028f0f3e8c25991428f0b32cc8b04783802a1dba3c0c24f1e210b7610185d281bf11c41f988d300e6037c16e804e84471a643d2847526e62ccc633826b0f16088a3bcc69908e218d43bc477f8e3646c48a6824f0efd04762388ba708ae18d408e83f48ef745b489c824f0ef51dfe8a68a97205d1dee89c8a9720391de615c846301460fd42cd843701e10eee1d783ba8edf2e143b0412182421dba3bbd16b203a44e43b8c2030bb118fe31f916e8edf18ac5df8471174e047422b45bda03a12cc7d541218c562efc9278ba7024216f23b5c00b1ca11d9e8c28fef20421d0489e44518b3e1a6476284508ec31d8419291690036005481084b31f5d1cb68c3872d1f5d12ce003820109651d8e10187410ba6181a3b0c32522d2016c8c4475d87de143c228474180160934788470185662d022c6c2250d9113c62458c8509e249ca112c2250e82124e86582250b1a42e43ae86fd0c9a191c31590c90886434c24582030926216c8f791e1080234e421087008ebb163486747418dfa193c86146ed801a17ea371ce4f0995188e26987e28b1b0894376864121ad0dde1008376871336fc3a187410dc508966b1858d044a1a6c37e8c9b19ee0e242ebc69b055a119405284dd0bad0e26311858d0d36089437e8e252192006480790cb091a29cc8668c9b219e435467b90b90582434c1c48b1f0e96412405382ef18e1188e01082248b1b188c6b1456b8a2613ec94685390a6616340c985350ad51d2e28984fb251a146c2bc92148c4729cc86290cd21961bf435290b9044a008486490d1049e1d7486787610d4a0094103862302361d2c28d84850b824a6a3b0c0131f211d7618c90d514fa4122364ca7321991af617785048c47188c6564621891617ea2e4d2110891132e103885f11f21884265454f8b1a486a1b6c36d257d08968618a7304490efe8f091ef0d2607a40f38303050e4a7c57c86f68713434437d90d2844b43341128d628517144c94688fd09f6033429c85c8844b1d7435e90cb044a42e4864828b0926412442f800d0fe10a2e0128513251a13ec2bc851b16461c02112c6fd0eba1af411286a5219642e43b090cf040643241df850f05161b643a5428ba1960a2c3b1879b1cd64acc1c486c8877f080c27d84fd0a6616340c9876307c6) (ReplayFast.packedGroup 6 0x1f8c92c87f3121a12348aa8b4516260a7421242a58296016c1119177091a1f8c5f091e102760a942478693227a12748c287431a79127618a91c6891f123c34d8a52854b1f8c8f08be10ee61274152829d1a3d12765f084270aa61f8c92c87f3121a230c24691cf053a1ccc5108425810a1b84266857b0a0d0a961fd85b303d60a94212448f891a355409dc29124e604ec0a18b788183160406044878d26294a22ec29d091a47bc8f08905189618949194223844628b21f8c63907e10e9e8bc917d066f080c1df4327955612cc6598fbd002242a214dd17917da44ea12aca8122f1088e02d814b03770b1459e414b8376052c81041bb829606ec1114253852221ac43d87888447088c8b480150d361fc42f58fae84471e3489e41bb829606ec111868d062a4612111d13d0ee246120ddc68d0c6624548b4414b945a016c3f5883f074e088c24e81bb0d360c5400a8b390afe007c7d8909f10ae33140a541bb8fe6230c3f5883f0fe223e443d886b10be016c25281bb095a2a346ec8487091e206c22e8015066e073c12982550d4e38a490586610cc607a414d8eab0abe0c9c44c44ada2820a449059190894b1fc443d886b094a2a3489d44a5a29e2fb48db449d8efe10e634d831522d5088e02d822302ae299491642238fe6230c31a9167177210e434d8222887318d43f8887b151e10a68d78a8d22950e9e1d3868d08521e545ef44298fe221ac148920b14f10e9e4cc8b8484f7193435242238332330a0abc05b1679028e259917c80b70c9402d40998c6a10dc72b405b80b6028c87d406d8006027c210820513b9016e02d80a302ae2a845f185a5085209ec8c4806d227a0a4c23885471fdd01b62d28be3154201b406f405b864a088c02d80a320420e9c04c86990dfe047486f82dd21b90e9e86683a72279088e051815701be16945508be304f61a6489e876720423fbc2378635033209348c6872d103e0044186909c82af016c05183252199028e11180a3013311c45f1406d86c21ff409b809900da055a1f0d16d1f561c0c8b743a78b4a1a641b0879881ef2f8c07b806d026d0e86148858086932a5c24a824f063b0a4c54b813b0fe617643f18cb31b86092c1d0890d03fe496469286690105088e52e8ac10146037c5ef824d00162f8c22d87e7101a01940ae87f110f6169466781588147028c539413b8522204a06fcbe30ffa04dc2ef86dc814713b405140ab9ada091416a82bf0792140a054c64d125d028e02d8b4a8117443438b910a80b70c9405480a30156016c06f869908e22e9c3bc800f090a022c8c28faf11ea046a06fc0a9014602ac06f8125800e1dba06fd13d001e3ebc10087f110d63a1c2c49188817f0c3429486cc814702ac05486990146088c05f83252042461c0d6918508e22e9c22b8485062a001c7d78a3b07c2150c8c440bf8152028c0558699064a41a40068315023a4612051c0a9024a10e4055805b07f6078c09d831d000e02fc07780230d3211c45d383af08ae028c51d859b0a6a03c426f80de817f0c9405f849d075e0d24127927f074d0c7619284a5063a405c81a86ff0f562c92252c3250d3202fc252900d206a00445d383af1ef6121481b824f023512961488ba7075e121425282010b02174c8e244a5894a1e041a444a5a15a00447df4125815202ac34c8325024a003400384a5200e3e1c14886ff00222e9c83b9045090a1582092c0ab01520c9402d8439024a1fc442f831d200e40d4101843120710c7634c854b063a31e42428ba6863b1f8c34c9151063a45640908782824b02a419280ab08721a6409d84ad0986049480644c3852216cc2ec849d83c6080c24e8011215912b634c813b212604962388ba705d6004422b80a3024a0b4a21cc1ad01510e9e80680111ef50d2685780111f810c7680b8aab22a90a960088fae818300447d240bf864a44f2055c0a900b603040558779017e073600384c2817f1a6400b8a77174e12144f588af0a3a29e2055c0c1015602a402d83fb03c61a6405f8007035a11c45d38457090a0e9c07789eb004622bc38d8a79145a28ec930820307c234e48d141ad8d32047205fc699023a1e52055c0a9015604ec34c81cc815702a406087d309da016c1fd81e30d3204ec2388ba705d6115c051859b05a6029c25f80f1024a02fc21c8e5707e615942b785710156004401e831d035a0d2405682a510e10e9e53b801114dd07362388ba708ae05fe04582d2824b1f840bf80c6818302a402d8699024a03041d38471174e028c15c8485095a0e4c1ee89eb001e022c9a483f3114e01cc38d8575245609240748ead05d207347e343a781520494060801700b61a642388ba701460ae424284ad07260f74007808b26920fcc039841b0aea092420080e9114e0ba491581cd1d5a3e3a060c0a9024a016c1fd81e30d3204ec23883af08ae028c2cd83a701de008c29a8a3b01be030407843a780b602a434c871f023a04943cf83a7000e149c805878b80223dda293c3af0522149c93087f50f13482c61c91908a4f0a442388699174e12141d788af0a4e1014200851b08360fcc36c871b14f2467410491a28a4f1a642388457174e12141d788af0802106c1f9851507c21c6c8ea91d30a4e47421d3c4710d322e9c22b859b074e048424287e30fe24cb48f0887b08360fcc28a83e10e361e243c5903c8f3f))))) (q (q (q (ReplayFast.packedGroup 6 0x146c11e9027190a3194242841b064f047c1f9431b81460e9c0518411036e00c402d831b203e18843f1823d204e1dac1df431b814606dc01882830c420c6c1938641115225d431a8a8f25ba406218dc31b0c821f64812441181461e2a1d3c00d20090db631c84e10822009c2858344864f121c227431b889e223481241b7814600c40db8007203a095418d801f01ba08f218dc03100b6028c115901c8507016c051901e84ab401400387f110be08042189028836f028c0db8f76847b40ac811900b04061fbc8ff41b78146005480e40b78d8e40ca051c03100b602dc0518007036e08f41878fac836f028c00380b7006208f47d581958a2606dc0ca84790ab108f605b80a3045f00340038f8483d3144c0db8479032906e631c844281471fcc45780a3016e00c402d81b906320a0c625851b2539079e0c18fac83731f8c8f087f10062028c05b81e3063207a410084b3047a06e434d81e7003e311442b82e9049208bc18a8245a13e47fc8cb41e78d3612cc18a91928373080400f81b903ce14849178429060630320f3c1e7227e14f418d8252847b08f48b587770d260c520f4c031016e028c18c87f110be1f8c8f081e3064e3ed47d58fb10406482c00f91fd039e07a43368f8b05d209241868fb9045f1a6c29e9361253e0cec117836d0489028e12a803103061f8c8f080a300620e9c1008413082e48bc1818425181a007c3f191e10a421a4c10083150853451c8ff9090884b110426744178fe2217c83584312329104e25982010fe2217c83783cf8862468a1d3c7e323c2028c05b81e3064e3ed43498fb124160c54336432799663ec212ac05b016e0952141c7e3064e3eb48bc83a709a6460212ac7f110be3eb410081d120ce0bbc8bf40a384aa00c40c180a284bb34e4375886b0a361fb427f85791441028e05b848700b6028c02d8fac84ab00c402d82550457190c31a8169085e164428582cb0456138c9164255816e18d4547823d8b7a45ba052c6930c8e116405240b78062016c05b823d04ba0c3c02d8031016e08f412e825500163fb42b58d0084ab00c402d80b7047a097434d87f10632095212ec69b07f6097424683cf001600347e780110182410c8368187050641cc64d906b170e41bc0ff92a90a362c8c2bc804d16410f3e0c1825c854b117445e425da0ce00343f8885f04ba45e4101843122fd0976006869b0022426c5558a5322f908f605b803100b60a9412e800b047a0d240fe857925190d267f3856b066f451c16ec717228908f689d8319047a45e416e917a84bb016c01880b7054a0974187c513251a180427d425d80b602dc12e830b8fde0a6a12ed13b0022426c555917d151e223412e42a5854a003482e9067052207f4246857909fe146c67483e708b6080c60f906a854b060c89d82911be61f9c1a4820323d645f48bc8a8d111a45ea141c529061a20b212ec7e30fce47848f58e17151a0c0c855854b18f21e1c8dd4183891a17ea05bc015016e003400580311fd641942b5814a816f005405b84390305088e34d8314830700540c141e7a27e427c7169196837339549059192831b12bc82e41838eee02de018805b002a02dc34d8c9b029716ac8b840b78c6a2a3c60f87fb08b600548b387f30fce230c8f580b7005610a205bc3cf22724264619877b0c7e1f62018c031016e4082060c26b08fe0e8c01f8072816f28b4018c0b70062001c7d78031001602dc060805b22ee00548b4848d0286060c7f791850296080c008918d017e42720c1c48d230a4624101829d0022079c209909c82871a6c31a81991a69030605b8031000e3ebc02d8031016e060c8bb80c1037244f2060c0b70306016c01891770182121c111829103fa0634148848d24ea19ac625808502861d0c1414223891a454410180bf0022424a060c05b006202dc0c191770182088c0dcc29103fa15f42bd81b9031b21ac43d818d1bbd06e624692750cd61fb462592d11c0a021418f84cd0aa606e429680111c35088e05b913c831b072c11840c180b645dc246818d01820a4420b8784818345548a8829d04ba0304849418d891a307c22d8445117a11748c44183816e00c40038faf002a45a205bc031000e002c02d818d030615fc05b871f044603ec1528a6f01f60fec0088487214a052c7e942a5a14200447da4223806206340c1857f03fa03ec00387a31c6507f6246829103f9060e0c1869b00b600c40c683fb000e002c1118fad0e3e3fb48c08c9b0295088e11180111f59088e1fd917d1742426c14e8e05256e27aa0c1c05b031a060c38f913b0d261b548c0864719361a941d3917b10ee2a320ffd2b31cda05bc2e0418380b600c40c680071f5a016c89d81ff030612543758405039622ac8f58ea083ff148c02d8011213507f661e8449039622f48f08dde831b00c45c28007002a29ba0a5c64719ee1a4c3e984c7027600441ae830b065a1c545b38461097104ee349879b0f22171c3dd40b78afe001c0058bb9053a124440888bd030e063492c91e1120a020c69c92330dbe135c0ff81fd016e1c7c18788168063088c81082a50296016c1119177091a0fec3f18be10276478428d848f066e1a6c2128647253e4d8418181eb050e029437b84dd006212e42f78e6a884b46246599184866f1f8c39a877322a20cdc212448fa2ee123409d8c25227910962138be10aa6) (q (ReplayFast.packedGroup 6 0x326c8d240bf8c6a06644568cc28157005c018409786c202ac3fe406986c2168c19793068063016c0f180970016003400380311f9240147bb8011002a28b4810856b00d100c602d80310b1a025c003800d001602fc07d81170286059407a81eb002a06540c640f582e20a4424681fd0af203d462e41eba2d6080c93f85d3049245b40e5c47f0de90596148805b0c6a110c0b2818d94de3eba0c2cfb925663ed20b2c01502ca307c93b845b08f20f742ce8c5d06960d6491a92c31cd62e820a1c291045a001c006800b02863fc4101920b0ec649fc2e9886b0cf6194c0b6871f1fd609ec7fc41438ab20a440058c1f002a116c7f584bd091a072c76e4117852208b47f68fad02e2045c14d886723d630e48bd803f874611fc01f8070822f18d4221855c81f708b48338fcf1f0a005483280fb031a41ac435820302da174c31c906c81f718d40b2816d08a241b205fc007001a002c08b823d0286094c0f58203017e0d843fe8c5d1c8e0a1c2ce81850766482c74781b510d6007c3358fab091a021205fc1711f46004400a9091227212341a480bf227a451c29180fb07ce1b342bc8e550606055432384a083d744fc0f58fb0815731740558e4684a718d422182530d360d843fe819918ba391c2ce83b31d1e1872129cfa3227a004400a8c1f212244e422d852319d1050e00585591fce1ff400a8011050e3fac7e9848d02863fc410183e70a36148c9838fee82871a6c31a8443033232fc0a1423da2763fb47d681eb86c21ff462e8e470b3a0ecc7474117a0ce41747e78f850d361ff49028011002a0a1c836904320ca123408b906b040608241f380bf20de146c0ff9072822f18d40b6819910d61b440f540f582aa0d2c24d40ab8b3a242204bc05b0062163405580f52046025c08b9014812f016c055809701ea407c812902304061cbc1279027039e0fb442f885d06961fb48f58231050e158c0e8c6930c8e315c3cd40f5812e016c018858d01ea080c08b81d104a6176408b9141227a08f42d19331228a1c5c8a392b30a1e1742129c2030bb2045c5ef423d9caa450c248820883a345ec3c0913a81eb02ac04b805b22f200c42c681e303a244fc1b0813701ea464c1ce84910b7508d61008fb083a31fc412940978156016c018858d012e408c51690210b464c1c1a39307040640540e890290e2e40ac29e8b290bfa40720e8c51b0406409c14985630a7a40745cd83e68317007c5cd409783161a34055805b0062163411e8283062a0a0c04b81d10c8e07ca0e8c203066e0a443a0920b10d6218c4339275245647ac11a834b1a6a168c983851b1896074438b84311ff2317483941d1a2e219240f940978506080c34681e305763954905886b10c6219c3f6922b23d60744152825d046a0d2c14b872b08621c9c185809704161d9c62e9068812f2e6c1608b6b188e025c627430b8af2168c510918884bb44f48a1820b04ba44e2152ce552416219c8f588632456080c34683370e8208d41a582970e2e10c48c68ff910b241ca14bd18b0b461e62141d185260e146c6af820b17c245aa11ec68d047a0c5410185d917bd08f60558a78831702ac02d901f22f20c2c346831481eb1a4c5e0813a8157121c05540b3a28a44f4983853d0e2e451a055c0f5052e016c018858d03c602ac1fd8b9b016616ec1ce40b38166409c80a90250526093c304899108b6307c7bb40b38caa3954059818b15321dcc8c3919b260e146c1418c4a8317450c89e930704ba146c1008ce90e0a3e8a059c0b315320c748cd40b38166190472a91430c6a1c2a059c67115321d82055c0f5052e016c018858d03c6062c34d8361026e02ac1ce82690af202cc5cd92728167190c0598790831703d40c59027203a40548128293049e30e443a922b1d5a00547bb418b852e03d402d80310b1a39540c5823d054a082c1a9913c854b45b45cd91390c121c141f0423d847a0a941158353802a1cb2152c22b227908f68b6913922e608f41f080112131062e5ef8a99169d03d602d80310b1a0a5c52f80f50316158a07ac6330d1a0d4c07a81991a261a340f182a5073a0cdc1c4918d260e146c277860287130a741c4439d86c21ff47258136854b15e42d18a21054a463207ac6330d1a03d21a9c6330d1a062c48a814a8637493461c429780b600c42c682970b464c1c28d831b22760d1e1b0832f931e0d1a18dd01f0ee60a4418d9167065e45ec546824f10ee207c8f78303080a12145d08a8f22fe1c5c40a9180865f459c80f86550d4222348be8b9b0506101218dc999003e237c8bd909b230208f611e8e2c852f016c2ae428391564a948f58907092a30147508d2501061b841ce824b171222441a94255852e0cba11ed1e3151906de83792b320e502de8b792b322e5028e2458dd8806300c405181b7016e08f412a80070fe622bc28984fb0a3633bc811423d80620c6414180b7000e08040db80a3006218843f8885f0c6a2a3c8048431207902de0db83fb014600c402d81e308220c6c11e800b074e02dc289928d08861d2c27d8639082601a4299819307d70f8c1f98bad023d01a694685970a2613ec221854f18e615341f5861f1d8203245ad80e9022201a419e804f0045104e7be8fcd0ad6113a05bcf791f9615ac05b43a786360c64018423d863610440db80a30062016c18c901f0c42144c22184fb0c72) (ReplayFast.packedGroup 6 0x1ee010843f0456065c0cf807b224a1fc40b4842f06f2240422d9121032a047a0cfc07b002a3e7488e8169085e0de43f5800109a2047c412880320ae1b140a24197803e42320cac6f90d5501ee21f822b00f5063e31e867c81df185c07741778a161d720b9c3ff07e90596237818e81f7193c07d41578796067a0a1c639077504a62d08452820f041c16d41258aea4d0202ec46700b9045e16b85e6806f072401b40fb8796096203dc07b02d2190c1658537022d01ee07d802100f6449208bc42f0c6a0adc916407b885e13440b4843f050a48b424284d90e7e184c03d8125074604a408b8224824b190c165853b1ea60f6c3b640fb81f605a408fc643059503ee21786350e1203ec29b83de822f160c93940fb850a48b425886bf147903d638b913681df05cc28840bf804243aa059c34f17f502ae30681770b1e0412051c0051f2d024e03c803714b901e601b90fa8087024c7234037815603bc051803100b601e40598037001a001c08b80f50a9e110c289928d0e9613ec2cb8043001e3ed47db87171f7214cc33983e30325010e31c800b0ab23fd47fb853507e61c5c264811f1ff100de03c80ab006e1dcc05f804301f6080c0928421032e393c42f886b11f2132c65a81cf1a7a482c332866311d21c8c1258305124a096c302875e824b03ec1018043016600c409284430c722c94127800f1f650496007840b23f903ee02180b3014600c43678201082e110c31c87132321010e05980790156010c10180fb0842088c8a2880720ba144c4d440fb808600c411180fa8087028c0188043227d02fe05f852f024902fe05981250406088c05f8fa31c9e217c23491410c724514221843120b904960598079015603bc051803100b645e40078fb10402291c31087e310d6464c1df8244816700dc0188125014600dc8c2805b22ee01e40558031044644f40078faf0cb210840cb8e4f2312463442f84cb256632d458040798062006c059814300f200c40e58425088618e454e916c8167050c01880b3001a001c0e580f5002a0652059c031003601e411191388157028c055909f0406016c84d80b30062055c848800f1f16001c32c842121421f8c1b8816482af02ac018800f02ad072e0078faa816702cc0184143806e0a0c0184079814600c400d916a806f00c40078037000e29ba01bc0370d360c540f540438d361b3c72785ea806f00c40e681cb014600c402d822f0fe21f8c43591ef006e080c398852f164a47fc127871b03fa148c6778b1b0836010c00783a31f65010e7f98ff91fea181c59440378396016c01880a3006e1f9c3f287e323de1fc443d886b10be006c8b585231636477c20d919300f23fc400783a31f624644100804280f3072c07780a3006209342a38233050e0d2c0e8800f046a091201bc0791da63b5c8bc852f022e00dc0a1422fa27e44ec101801b2272148c07787f10fc63214435848b053610a20fec01b22e107ae0518a7882af055c7c541cb8062005c53b4165877e42920abc00703f904de22d87a08167006c00b90988147028c059813704921ff41438069017e26440c640b382ae028c06a81570062016c05986350456003c547801700b6028c0f593310a024c1c28d8165045e003411e82010396468c129c6bd214108f63108fb4845f3e14837820103970a4c24583e682cb4cc428081cb02c907ae8338fad22fe45f417782931cf5072e7d59099088214120b2d065041641cc38b90708167028c0ab93070a3600c402d80b30c6a003c547913b20ba3e8c8a29143040210c441d91de8167028c0ab84ed016644e20abc031001e055c89e8faf0c6a05948c492b31a69059614989911a6a093c32086a5230d055e018800f00b6055c00380fb02ca3eb433386350c824acc3528fb50e1a3eca0abc22f17be055c0518031001e006c00b863514de072c0f58a770e3e335c245823c83971ce442b8feb0492072c185422f8062003c11780fd04a600c400782a5052e1c7c278848704790a5e018800f052d0a96018805b0ee6050c8338017022e426c10085252302326c1528ddc8617093c00d916c854b0804127871f1d5a26448c0885b05260efc8be4253817e3ebc834820104a647f214dc3bf22850a5e00d8fab0882311212ec59d03560552129c2ef231503f65ef913c814703f4003800d014600c4092831901e903f602d803104ba003c14b822b04a618d45478031001e03f431087f10d3617ac7da40fd8c6a1a6c0cc805b088600c4007906723023eb414d882b002e03f484d429b8d3617aa14bc03104ba003c05186350d3606643f8886b002e3ebc8c6909d040247fa12ec05b0062097414b829b0c6a2a3c22186210fe241bc42f800f1f6a08041e7429b8c6a2a3c89d917d052616cc08b42978c6a0974547805b045644e405f916f052637ec7d5425d814600c400787f110d644f412e848723110a0e00d916884bb3a1c1008fae84a73eac0fec69b0bf102fe0078030814700c40e6805b0b1a02fc0fe87f3118618d459e88a501461c7c22d8c1f03d608f68d28fb50c821a94389919a83fb00c400d8b8483d74acc65f416580363eaa0a1c01b22cd02fe276805b0b1a00c405f800701f6045c2bf80170036003c6608f8b0a4648540f28fb4822f003c7d640fb801e3e8a07ac00f1f0902fe02d858d167a2f7c34d80bf0e3e1fcc46180a303ca))) (q (ReplayFast.packedGroup 6 0x14cc53e90650a9e144c94683eb01e110ae010846122da18e4215446189da0084196916722d6407422886a1049e147c38f916f02ee45ca196c021170a0c948b441778d26193c243801d03fe18c44e9832d0ba227dc0b78d30816b4af42cf817701691176254857101c9116604f89dc88a3008489c90f708b245a4228800708b91146228845d80263eaa228c69b19ca45ac8b8901d08a243dc00e9099099e0ba449b928d244e15e42f4445980422e12030c8c700c10f063f392a519b612442bc83c087db0fb482844558b4a2a840aa85f70209114e10389dc88a301a4192858c889f122c00385fa887345d438e9172886f00c43098550885f081c97b442d849e1ac2215c055198510a65ab87751c4110962458c5886e318e41b8441d9766072a1a9c59b06a5074e0e7807d03a5105e34c8ce48827192c0f94411801600347e8440f86ca0e0c374440b9b0a354a203c24f021646b2055c0ab0d05100e6f08aa287ff108436943f18c3e1d9421b84ea87db1b5406083df969600c487b414980620f7a030c00502be027c0a48caf00c10bae24c82eb097d0306060910083db144c0f6922687bf1a741ef43e981120e6215cc46b057103060688b4b07da073403483250b1a1a6c1f4874b01464134881800f001240447ed871700260044060910521d6421487f8c9b170e43f21f6cb4b039a18841f4c32521f10686013850b034213fc2cc8551070311e420141a18a720e040d043e18b420f5a185c51308324a34058859509320c2a1efc5a1253233f455684be82e718d40b9407980f243ba1e7c00920a50f1630b860f0b4d05963e186bb02ca115425f40df81ee037a1e0ce3f01090efe2d0817102aa043c5bb438188660b92068d10101a243c21a3c0050bf503461fd834716960efc00782c121f22e6c80882990e96440c053904d00260aec61083c10c42034451183810e4e313a1e0c011077f0efc5a5874b014618821dfc34721f10ef632287d887770e640438e468767001431041ed93960cfc0f643a9a54a496445588bd06410e9e351838998da4cb2113d379160d024604880af88de125a048c46f0f86089c0b28455015e1adc1f88437012213ea1b8c05503950d4e1c98d92869f06640e5434989a2184c21980af25190d1e8818719220e0c9438d90fa866f363487d408b94c2022a197c49513c10c7624a8d24861b142c20e430b9a1a033c760832a860b02bc286813885fb49c48f18dde85b7125499642d7a1f243ac02d81cc8597125414e8580856f108463242a588fa360214dc2990a8d0a5e23c83dc84970d5411f422ba1ea00dc8af402b80561fb408f41e98df613520e5ccbf1a6900c600d803081eb33fc54040bfa2423f7c82b8ac521d501ee124814480bb4c4c2df4031806201742038a9f1a9d00c60e580310c7a4abc03d80310c7a02fc96e864d1a0102fe018863d088601ec07a917d20ce44ec00a811f198e3eb2018c0bf006201740b4c05b1a9d00c6018807b045605a48844031817e00dc018805d1a9d00c605f807b02d200c401b824a81bb00dc6a740bf817e037407a802122460176203842d08da01741d483c507d204e207ac07b03d1037606e8407153e008407a41e98042445a06ec07b03d100c603d80dd00f60084018425b869e3012125d1c30e3246fa115c07b21f207a60109117006e03720b5ca7d20cd020606580811111037638e9182815705ac34040318062445a03dc0ab0a7a19340e5807b087e005406e80a3045618f439d802681bb0374055c1cb00f6007c0558015052e067e0cf800500123dca0cfcf8500063f3a055c1cb003e01ec0f480ab2086001400a8f8a8157072c0f4807b002a028c31e92af087e01ec0e5822b03d2005412580a3015601140cf80051f663ec47ce8f771f6a2e1c7c8419f833e4122125c1e304b6092a051c0a31f0a001c82640a3801a028a0cfd00520e641bc82b819f07790a5e2a780d50a264a3427d80cd019e14c468e83d3257102ae00f93310b464c1c055850b05fa103c23c83a30ba20fd2142c7bb0f2505a6326853d02d21d62141cfc90012401212dc7171f6e0014838424b8042448a11ecfb100063fc2117cf9d00063f7a0c3c63d0885047e435887b1af901ee11e8563030e047c1178283030e18ec125807b04b646941428491053a1fc466e886b10f6435c6be8069228d0a1600f90a48507096c125822f00f610fc11587f1121646948cf8283232d09c60ef8b7303c1096e12d8270850712446524271803e1c5c851425b80f60c341258dc31a1d092e0c3822f0c92091631e929a847b047c0c34235952e33b42ec422f830e047c6a7420b85e64ce20c3c07b039600dc808807b045e072c01b82350c9a14f400f8187211614246e14187887e082c2498037030e1f9c9529101092232a211ac07b039608d401b801f210908d603d81cb006e441403d81cb045e0c3401b8dc3220108be03d822f039608d401b8650846b14f40ca422f839610fc11541cb839619346a7422584e20282111d1a30e32469a100d1990e3246520e5cd4f03961d6a0fed14503d71c648a441cd94da440a0e5c1691a9d03d638e80f4833f4014248906e80f7008403d407f98b2117c2dc807f00c5065e8d087192339065636c84fa823f14f4932853d24e612141e283c1085501ee637807b0a7a193446f84fb0af249cc24293351661) (q (ReplayFast.packedGroup 6 0xc6c7db805f1f5a29bc1878fae80bf0fec38d80b11f5d015e18283d6806b015c01a8f91201e0c6c2c686c91ac602d405790d30066434201ac0570636017c01a901f205228b481081e30e2e40ac32787e723d6000491590291b6a36e43109027010a07cc812403580c2017c02b831b0fe61fc446188fb10be21ec07f8035037601f438b80c30216046c31c801d165242848be80b3234d046e8d684412301042e8bd84412341030e1278407021647d4145907480fb217c0b9807d0236466c24380c2823718e41d192bd0836109c8be40c3a2f60f648c8407d8236030c8fa91f9039e053c8c881b900f905ce43d885f049e32d461c82330e2e47d4143834b029e465c8bc81d12325053e243831920dd03fe3f988c31f5a3edc5a284410e2e15e47dd8fb9251a193c20486a512ea3eca030c05f00ae018418d4099a3160c6c1fd86a100661c5c8c48177231901860308555168a1572030c7f3031a22bc07f81730d1a053c31c847f00aa0e8c1fc841b0ada0b6c0308a5f07f6026421e8e591e29053e07f81730fe6230c457811b013218d40a7805514be0186030918882e745ec1629186829f1f8c92c8299172a0a6c1d88fec823710841ef84271fd903fe3f588290fe221ec42f87f3118622bc1278cb51872073c14381fb0132191431a801d03f20c0c190917701fe426a04cd179058a461202fc05700be026408d86ff2049046e3f391eb049e25d408588a90f4e40b2061c24d0cf63fdc1de81d281330c6c02f80570132030a048c67b023500ce1278ea1024e024443a80330b0902663f8885f10f6053c0b986450c6a0d2449781b30132042c8fa9074813308b4124824d03ce2e540f586ff08e20264173919a83d73fd432e8ff283cf1bfc2794173829e1fc443d81b303ce3c54750810b02e5079e3f988fb049209340f381d30dfe11c40399191013a108422941d39fea3fcc7f8860703a62ca47fc41e7892a0b6c732841b23220e8c7f841b38dfe46720a7c7f110f6217c1278cb51d42042c0a791f502e6191431a8349125e41d20b9d193016a46620a7d1952346121c8d540c39f6e030c24787a714c5030e12786ff1f65017e02f8a56810b093c4ba82330462073c19482ed069a0b0c443405f80ae017c0428fae8123125414c85731d41021618d87f110be02148c4869501221bfc8c34091996a072c64d9184810b1fc443d843f092a0a6412d829b1cca30e46ee849a80bf0c6c537805f0dfe2d3a02fc05f0fd620a43f8887b10be093c61c8cb5039e042c14381fb0396193c00e81f9060603fc85090a7090e427a02fc7e324b21fcc45787f1121621ec24a829905b6096c750831d065e399461c86e1010a0954166405780be431453990cd21aa0c6c2c6869d1f22403c1fd83250616024486c814f00ae029c82490d11fb20bbc3ce809f04ae26fc0618bd680bf017c80a831b1eee05cc80f8a2d204240a43f188f10c42409c6ae864b090e33dc81185d703a640aa0b9ca2d20420c946ae405f80be05cc18d8fa3036644f489d848d0fe6399401a88c3227e450c22086450c6a4a6c8a441b3858a44ea0b9c17306361fcc46188fb03ce00d40dd81eb091a110473281b30c961a5c1518ce519ee175c8cc42a38d2e339438b91968367469c0d9919283d745f432586970546339467b85d703d50a8e34b918103a6294c8bc41eb8e32460a0e9c421085d06ee3f988c322fe468c24684411cca46ac2439194806b0c6c3f8885f07f61b5424a82db152a0b04732851b253a029c0dd85fb083645e4833864505de10c40fd803513be22fc51541bb8c4245fa0b9c31b0fe6230c0c6817322ee12342208e65231e46140d9c69b19c905ce0dd831a80c345f415191a480bf017c5ef913d228a018434c81ea80c345147d1831b00c2450c05a81ea80c312547328ce5227d017e0b9831b03660fec18583fb01220c940a787f10fd6000442f883f1016017c836919d1fe601848fa405f8fe20fec192814f0d3a017c305885f04ae33940e941738dfe05cc235cb4f230d0f7e210846a82e70c6c0d980011016125c24e871b1fde095c35c83df08b605cc8c2449d8d3a1264238811d090a118c00e8e731cca15e40ae8b61213d125e000880b0d3a125c12b86b907be116c0b991948937461408e8fee80bf0004405869d20e2017c24bcff7093204742428e652329017e04f825700bd06ce7db871b03663eba249c34b16fd123e20491f8816311a42388ba70a2602c422b447d8c964c22235c20708b10486317812088d318b422144618516353a220c48d185910ee4e58e4309510c6e220831b06ff45d438c917083db05c40f6404b809601ca098c15502620412026c5a101962ddc026867919950bae13e89830dd1040e1ed8103257d053e34e84710932053c22b8c7b01620c2c21d86b6829f1a7423884990026118422b8e73018a17bc0a782eb055a0dfa230c69d08e2126400984571ce617bc5de44518aea10f2220c03106362a8c390831b0062162a215c63511110f7e00382571e290c6e18d83de865b00c45a5431b80424074228832d0c8a0c6c352916c8637004c7d580070c6a093c215916906324af48b7829908820c6a215c71f22e64acc5d1916e87d71fd4750432d80420cb48b6863922e201542d5432d804210ac8b4832d22ce45ac228901d0d42093c28f916f22e21c5c8b981ff0a72) (ReplayFast.packedGroup 6 0x18f4245811f24ea1fb4200837b1c41013e1fd80b5006e078c03c863d0196072c9598a5701222bfc09f83330ab6013c165818c812302d41fd80cb03c600dc03c81cb0c7a4acc069809106660a742ae80350752020c04f818d009e334444082ff0241013e05a803700f2078c0b9855b0c7a072c959833301fa0aec027413f8c7a04740b9816b004609b41838147034a391a069c3af01a504863fe869b25660e7415f932907f9034e5f18467022212fc55040cb816a00dc03c863d07f6078c0658aff0242072c07e92b3022a2e6c199855b05760a4c2c080d30319048605a803700f218f40658aff00a20fec0f1865502e606b424382c1008a0aec0e580fd0c8206345cd83330526047c383927510ee100491f8d7d0836107c124886706f24b9c4838cf50dbe24e46284115824224ba070c47f093d032e05a803700f218f4070869b19a2032c10d8881015a0d743cc879126520bfc3dd40cb819602d401b80790c7a072c959818d066604fc2ad40e1819602d401b80790c7a078c08a81cb01fa4acc15d83330ab6034e52b804f816a00dc03c863d023e1fb4335927505264acc1fd877302ca125419084010106106c04e88c507ca038402781fb05fa034c1a586fb0cae3774627879905920b0208ac0cb016a00dc03c863d03964acc08a818d066604fe1658a56822b06ec89f41118c1a166c65840cb8396032c20d8111030202d401b80790c7a0fec95986410d4a03f45cd840124ea047c8be919b1fea1c9481340cb816a00dc03c863d01961a341a740cb816a00dc03c88c50a2e14541bc818102e6047431e81e317ba120c2d484e3022a032c3b684230cfe18bc3cb82210f75032e08a80b5006e01e41bc88c50a2e06045ee85a90c8204fc17a80ca827f04440c080b5006e01e431e92b306f2116c07e8165145a073a08ac0b5006e01e41bc88c50a2e060424184e30a2a2f74146845b022205cc31e83fb03c6105409f92c706c60f341d682810de6077497381fb01c2008c08a851b031610141f388ab1caa1f94222901e830302d401b80790c7a1a641a7413f87920bd40944111816a00dc03c8b7b039502d62018187016903ae4e5844b0951033e20c846901d502d6201813f03da033c28980b5002e04441e9843b08c102d620181b9080607b409f928d019e15e405a8cf10302185422f819683034894678413f801e07b2067c4690a26106400b8323001e044406780eb88e204fc5d340cf87a6033c0c0833f01d507b60f6840300624a7428d928d0af235746788b2306fd07b620181e303da353c289803111fa008a0f6c4030a2607b409c8d4e83db10d423383f28223144c08881eb9d824ae20f3c25f043207720f0c6ef0dee138c25c41d39a0a1c8473e41d1a122005c80a41378c7a047c24592750fda111409b8400839f40848c4802b22ed06ee11e8d79232506ce1818647040a108414f8cee834345c48ca91a909a63eda0c1c46d08ce14d42f2417784be0d6c0564173983e327c2f0821e82d7077410c8b5282cb18f40f0933b049207ec93f414f8c820fc203ec03100f902d62ac80b48007000c22c41498c320a92094c39f023b0874105411b839200ba085c019005d01e603c901081e70e8c23f817100e2089437a40b5816a3e5a03cc10b01e600bc52e807882170cdc079c03101e643da07fc6950c8e18c407f81390c3e119c17340ff8a160fbc17340f381e60304018802f0ca2191c0f981cd03fe4acc28d82d70bfe0212079c43f005e0b5a06fc0c121ed0356959859f0109032e3528284818700c40b240b38842081c3a340b18be206d2017c02f039a0c6c0179011016602c487c80c107f64af488184130e2e44140ff8601010902c601780b3063602c406040b580063f6a059c02f169502c605a81cc810b021427e4099879e3f7202fc48d073500d65608fee805f004c02f8035016200bc6ae8f772662035428090051152141404c40b1805e40840178a2c813300748054091890a2a845d0406194c63eda017c31b005e060c0484033a33a4c948d1402f806a024418d8099005e1bfc678402f81220c6c01a8099005e018401980c3032e02c44ff917f049e02cc02681ed02d502ce127827f01960c8c28986c122f23fb405993488197029c0b585a10d2a328422b84ab026a11b419584f90f6615a42b340c3a292451489d91410f3a1684191804d0d2a115c82e8fe708b619da019c099006502ce22d80b28067065c0fe80330445018601a806119e100be01a8fb71f5a3eec191804d00c21bfc053840904fe3dcc7d98257005d02661928069260e03548bf8fad2276146c83382ef0c4e45e424383bd22fa00cc8bd409181222a8c6f0809186e2024421f803501863ebc8c38099227a1ff41b08a0f050e0f048c440c38636024421f83fb018605dc0e540c38e3613c48d1409181221bfc2ae40b3849e10b440786b8812302445518de1012300d40488a0f0166030c06580f322ed032e065871f0d26037c31a8bb323022f8c08e845b144a3fe206fc0f322f1032e4ff80f322f5030e079913a816703cc7d64091806a0c6c0c680b30122030c8be84172325030e019846a812315745508be3090a11c404840b38aba037c07e40b1819611f2057c2e30731021673585cd0ba101f631a81a0805f00bc3ce8bd680c316840a48463098a04a201ac03500bf001c7bb85590146)))) (q (q (ReplayFast.packedGroup 6 0x2dc959804500c6003c80e8b9b00560d4499288f719d5017602380310066003c02e806307a209dc23f83a3089a0284039405d8122003c013850b022213fc28d805d0e6a158c07c811680bb146c07092b300ba40ac07ccc4b19d249d443d88f919d633ea070c51b234a409c29c8ce908b6129a023c0d70062011c1bf40d780220ac2023cd4f0122088c323861b004e05bc2858046809318f4024407b871e1b2a02ec6d52566045a024c04900ba00c40db405d809200e402e8005006201ec8b88717030602da03dc0050c360244070811703da4acc31791930c260e0403e843703260d14869853909ee42843f180010eae140408c807b104e208c18180d7027a03e2070c091006203840a090a1002e409c5cd83a0828300146018674826f0f6c226827081c3001495987e3046a05748158805028101760188fb71f56024438b8184809300cc0d2805d007200cc0f18d4f00c208040028641070210dc29c82350eae1d346ae83030676005c43f831703f60f24024405d8066069402e803106fd017602e8d4f0122018411182050fe621fc45788fb036501760028060807304dc0708039002a44e489d8fe700664174004805d0c7607460dc8114826f07f4070c0e11fda01740199067001218ec0c1917d16523402070c0e1002a00e2070c05d007207fc0e8813700664194004863b01c107b695981992325074602e863b00660744838906f0e2e2ca483941d180ba07b40ff8039001218ec0e88235001e409a0e8d2b3001208d40e841ff9fd618ec0ff81371fe907fe594865a83db01740f6813706fd07b631d81c19a9e2ca4111405d838201748a08fe72276117c019905d001200e400a91390c7a1ccc08a405d80ba00e40e0855d002a079e31e8113012233020e8c00f0ac5017601c81c1006618f4029805d1fda419c00481cf839e4acc68041cf830645f202ec015039e00540128063036e002431e823500b9018e31e916d233a024438b919b2566467a02ec4ed0ee6117c02e917122d61c5c24080b680bb094422f8009074e1fcc000805d0912230c481880b088e1abc03180650b6e11ec39b8586836f18f4019906520e2024438b81b6839f18f47f580911fea4acc32d41c183fa00e400a837f0c2a33c40cb81c1001e35720e0c48d0e4906962ee90748343117c214407ba3ae1f8c98d8825100a01ea0c1c63d1af105be0b7875482bb001431140db81b61522023c5350e8a03c2016c68b008e00b2088c61b0b2e064c29a874481d302b4183821681c308d4007901c80a7014c64f86891a15012617d933a807300e47d181a50c7a00cc0cf8fab00c201247d78629064a1cd47d680910309012631e871f0fe2047c0c240398c7a00cc0cf804920ba07f401c806d806203f201ccfe7227200e408a8325037244ea01cc111227a4acc8a181b922761a6464d913f00da00e40e840498066067c024818b0062060a024c033033e08d40248183064a00043f88803023e06848b7906f204e468c8be8717234a03843528641232619d400b90a081c33fd4000880b0fe6230c8cd80e9044e117c2df80650696111c0ae80e08343067c00088030fc6121c9598563022e068438b917320e6050633a814083071fc408f81128283005c85240498066067c02487f1023e088c6a786150fe221ec000880b0fe6240c46184ed25522ca434a8cf1032e0944113845f0b72316463a8065088e0a3c2ed877d0b6a0dd40a08892809300cc0c184bb0fe600043f888c31206202c43d811f03821c846c590751c1a2ca48c191a104a2089c22f852b00ca0d2c223804902bb05742bc8158838312ec8c791891c1a2ca40e991870db62ec20ddc41b0a8906e624583890e6506b6347846f03810696018818c831700c4201418386de3fea06dc82501b5015e4398056830300c48b992ab22dd05de9548d4e823b0474741417384ca05c48ed8cd115f60da20b7c60f0bda2cc20b5c24702ee090a0a1c3d507a60bd41398ab4827f05c472f8c5c82530bd498f411d9c6a4afa08bc1170e2e468c5479194822f46945479196822b450c16e92b3228d044e0e592b306650446338913c81d3466c1288ff481c3435c95990d2816b02b40a380a98352391a052c30703b9027e05286f702de12e42f98b308127047431b83ab0252045c19881dc806702d401b8033088618f418c851309f64a340dc807901261944020c5330081024e01b803101bd01060c984a307c60c9a019c0b50126010405a863d03964acc660809f0152005413d864d25ba03f42ad83330aba06342d7886701c20ccc01993250aed038600d8a56813f010405a8cc10c7a072c959819916f61a6407e922d0036116c52b833300561572027c291023e1244089402d8c7a11fc13b816315fa4ba40168228808f03840224041816a00dc5a580b50c7a072c959804115fe045407e833301221572020c0b50c7a072c959804f07f6011c07e8017013e0bfc02083330ab615740748fef230e117c59f8421001e0632074c71b1fee4674851845f0a460b42023c0b50c7a072c9598333052602442ae86990286070408881990306156c0c68421154a11aa020c69b0c7a07042368467038e04fc12f818307ba231422880e905e601040238d6c827f183c1a941218d321aa2069c01702e20974065800f07ba03aa065c47901d9027e668811d03ce0bdc97680ac8123) (q (ReplayFast.packedGroup 6 0x192c38d87172265029e89a871f2261021604292b281474b5407240918122026600c811a81230244890803108e5024688f91150122445c2ab8621001a1d2c82b4091a2421c6c88c832501131c6489240738c8210aa030c061006e062c023406180520cb4023404f82e20efc2d08130808f00a40238079009e00dc1bf404f80e600a40238079006e0224201802900f200dc0308639009e030a030c291005201e42d98547006e065c03086150ba614fc1018200811301cc0198029008e01e40448639052200a403c8037045a078c0538cf11a9e07042468b2906ce0aec160907523560bbc6104089852200dc0cb8cf1049e174c2468991040618240308705040101ce023802900f200dc6ae4047808e01cc03dc037080501ce0238029169501b601b84ba80bb00a40b44047808e0374014865080af1a5402b404780ba00cc0368039008e18b415c813880db00a407f805b0052088c14980df0a8e185202ec05d008300dc01480df2566121c31c8085032a13d4020405d80ba003c019802900e6005c036847f25be14041d1856d0c72037c03d8293006600a4051822d01122de467881b90d65022603e843d017a0abc1248309040101ee8d18fb504a641ba039c00f00da18e401480df0c2a07041bb806080db08b434f8c9b0052037c0cb82010e5e088a02ec64703e6003c02581970e260182026c4210dc5012e01481cc8093104404c402d891a22bc46185c9189500a60198029005a0122014c04b0c7a00a401981e31ae22bec17d8ac90706017448f404b805a00cc838871b009a00b4019804b20d101360268033005a41c2026c63d009a4b9c0198afd05f600b401480330e320bc483a404d809a01b4019802d00522ae434d8199193901b6019802904ce0924016906d0066419c8328fcf20de0684835404d805a00a434b803325523272016c029005a013413281c6809b00a417f806d00f60134276802d005207140e3846d08b60924648809100e6435203dcff700db1c6c026c02905fe01340368fff005a00a40e281c708da116c1248c910122438c039c6dd080501b601680291fee07d40e281c708b601ec124809121a90136026806d005200b431b869d069d01b6014802d0d3a066c1928d4e809b01348c2802d064a0802026c04d00e600a40168fef038a071c0d6845b0492461c5ab8cff12010136014802d064a01b434e81c5038e116c1248091009901ce03980888123002498b4089805a00a40d681c7038a11b4648824908b63fbc0048719231e1b7498b90cc80e700b40398325044501ee2d0813509f101ce014802d0d3a18f4192817680db0c9430540659ae22bec6d540638c7a2bfa016c02900c600b431e8aff0805018e016855d005200b431e80630806072c66c8cc080c700b4031863d080606e40894063801200d2016c029005a099401981e30c7a4b9c0c78afb123e0bec564805d8112178a027c6d5038100b60148033009e3fdc004802d04ce1a44517818f14b60902016c031009e45c47fb800922fe18f401681b9234500b6027917f1fee467422f80090c7a00a40168069004e4354280815f01b60004174880b1c624b9a027c63d005200cc027826709b6063c57e8acf05f5013e027803100c601748b380311fd600a403490c902be45b422f80330c7a009c287817d00ca2dec2d54065806245b48b7863d0066078c8b586fb03d2407400780171f5604cc09b909902321c3c4fc405d8052018c034863d0066009c280850f0a1605f402e8fed2196057c06d82e90e521c9c68092e726762dec648889b15990176031804f0c7a017401480690d36019422f80090c7a08540dc80010492434c405924680cb18f401480331fea196c2458b7b1fe206e40cf800f05060a7439e4063806230fc027806280bb3fcc02e919a80c718f467886150446017600481b8809f18f401480330d2e00b494d804f04ce136c0c78afd0cde0bec373807a809f18f401486d5009e1c5c0c0404f8c7a00a434b92a9005a01a40198d010dfa196c38b815f0012467c3f3845f101a1f9418f80650ac609240c78d02805b00a434b863d02ed00a60168029009e0c9407e404f805a07f2026c3e11ac5012e1928ab8805b18f401680330052012c83a83250981012e01985dc809300c42604039808e493a016c029005a00e40908402805b00e42018035005a044a01cc039005200c40198121249e1ad472b841b008e0dfc1118d5d0386047a023c50b009a1064238839319961adc05e82d2807300a41928d4f1c1a1854111802d8012060a014c029227600a4036802d007201240148047227101260b1827708fe012c1d1404780524054019905d0c7a00e48a081fd022a0a7402380d7227e064463681e8808f3e8c00281b8805b00a4019905d005a00a489c800f005218f47d1800503a100b60fe80298072078c014802b82c609dc016847f074602e40254029805245ec01580150c7a00e401981e301ae45e4007901f19e234040b28291256611348be82bb17420b043878390805700a40198fad20ce001431e81cf19e100a631e802b007200cc01483d102c60cf417d8383071e100c3468790805300ac0238029002a079c201402988d6100c0898a57031a4c9443387e7009e00a474340478056100c00d81e6805718f4024802b007100f601e806e8057011c06b803100ba45c48b5871722e6) (ReplayFast.packedGroup 6 0x7c00886f50046117401d84710789010e163893e8077007c00d8c5d070604fa00fc03b002e00f4011810b0022039c37a801f0b8a16740788171019204f4021856f0141010e01e801101ce1bd400f85c50b3a03c401d845d022e10ea01dc01101ce007c2ce803d07ba04aa00fc17102aa005462e83590022007c4e5833f02bd007e011803d0216004400a80e707ba069c2fa82f9027a01b200ac01101ce1bd41cc84a901ca11742e5814101e206ac0d380c707b64ae2008c01b00220f2400a8c5d06be04fa00ac0230036092400a8579003e17c4723834b0076116c2ce81d31a22102a01dc011003e183c308803d02e20f2c03892d501ca00fc01d87e0807f003c00b92b8803f05c400f86170c32170c2e289cb00e200ec0b887dd002e1f8200fc015007a006c00883c9079a09f402c835f1c8e06a40794015807a006c00883c9079a09f41e5817108ea4dcc03880c50076028a008c01b02e2010c00880b1070a0d9422a803f00d6116c0218023007a042c0b8801101620e1400d836501b6404c1a581890492445c00f857902aa04142fb80f300de040c1708015009e04cc46080fc807f021c021803d02e200440588385003605743f0803f04f9021e021803d021605c400880b1070a006c1b280db0696092430881050af2169488b801f08b601c40ae84e9183209f200fcd11221d00460218011003e021c49d8094810f00f4021801b010e00f417c809680b3006c0118058812f007c04ac10101c901662d3813e803f007c008801b007a042c0218189049205c4723815506960e141b285790b4a164c2ce80db222e016422e80f1019a443a02cce47070a006c021803d00b2021e1ed80f304f9016601e8e47070a0be2021c01700860e2c007803d003605c402c8e47081e097406583dd087501b61a080a080b3003c0b8806d02120162036c1ab02e201b406580f0809f1a4c027406d807a010c1c58515087501660438070809f01b43784043802e003c01e801b02e2040c13c847f0952006c0b88071017a0f74043825d06ca391a01ec01b02e2010c007803d18ba05540d481a301a6103a01ec03d0b3a013a01ec023007a164c201403d80b21bd402180970176025401e80230b4e03c422e82f3028e02a418340598086025c05d803d001e008c2e2863d00b2169c0948afd0169025e021800f02e201c42e28096812b010c0b880ca807b02bc0218019003605c40aa803d012a2a82057c0230b4a100a050c7510395010e0b8863d0252013c0218149012e183c2ce8c5d02aa0d7c0d380c301ca0bcc18380ad015e029204bc171012e0f7407889cb025a03aa04bc47900e213a41bc40438c7a04a410d80e906be31742c9859d0a6a0fdc14b83f48037008c00d8e4706c2100a00dc0430036008c0b880970202069c087810d01ca0f74073847904ca098496a807101420d046a48130812f006c04b804e8087272c254833f008604940af88c504d210ea021c9cb09520cfc00d80f7004605c4723815506c20d541ad83c5015a05741308479078e0e640a082d9020e090c3178686803703dc0118171001e005c021811502aa006c1e285170fb9045607b8023008605641aa8171019606ac04383dd250e10ea00dc115002e008c02180f702b20064019817101963324007801b02aa0f142d387dd0bde026c05d812f04ca08ec73b8090825f0064019801b0dea1c041f781730121045607b80230086056411b83e880871ff41b0804281db2aec97180ec8213185c2e587dc81ef03dc027c403004705c401183250b42013c1df8c5d02aa003c1d6840f012a4a82011c5130045040e08182ea819b055c80940238046050c0954023804612a417a8114804712a44e5833f02e2008c1cc86f502be13940aa83c709f5008e0b8812f0046005c0664023825e05c4011801d0199008e09789cb0062008c08484fa82af17541198b4309be21ec37987ed02661122097d33109520e2c09f858f0b3209244e5803102e2004c0078011007604bc03880f1175a0dac2718163079a055c13e8029222e01c422d90130de607f41db911e82c70d94058415f820205c41cc8141010e263495c83cd035d01be03792e100e105760b8807105be1bd20acc17118ba391c2f885a70c2e170c2e289cb00e2040401d87dc828712a44e5833f08764b5408bc383077500f608b813f0c6e00f40a141538e3244820a0c03b073100f60bc83d307920c1c17a803d03b104ae21d81710952272c1e48383127604ac058413d82e206c418b8339066a0392061c0c3257104e62d18084826f0c9488b4111804e142c088800f09fe404c28d8a92826b240447c88c9118a116c0dd40b182b202c40a941338266449c248912882671254246912c82631d4c0e540918122030487641218c3e1db42d840ef99be144c07782ce823f0924568411b81c2357208bc129027d045631e8afb1ae2110c17d40e181c200c480e40e18ac603840178115064a00c45cd81170c5a004c7bb84430dca40141cb9022822f00bc31e8bb2822b038401780f98c7a4af2070d01301b700a401b807881af14a415b40c3867e0d0c0ef40b9821628dc15682470512192c5c184648093441c02483152331016e014805a816f0c041ab83a4814f0c3427d408b99224904973406d8c96191c0368029014d01b605b86470116191c03640b78c96191c053c0a70c8e))) (q (ReplayFast.packedGroup 6 0x292032ca8f0049018e04e875280bb30d45f58ad080b71b94028c02515a101260389116802b00ec0188015227100ee028871900b600240248037007600c48b8862104461a5c0f28315040101460288009009200dc01891752356016c0048049006e00ec31087f314fa088c01682490e023572028c0510011016e0048049001a014601985dd0012012401b90748093002401481cd0036194201dc05100120124019803a8093014407f804900a30024028803719e10146004802921f1012602e8008807700ec024808d00110126004805b06fd00ee0048029018200ec0318049001a1a74004805b087e08b403980f52329012602880090d3a016c21f8029045a1c64039804880c7002401480c10076003434e805b087e08b42018073044618541eb8081040232cc238849902fe357201dc00900520fb401b81a4801300240338083007602fc031820f03be0cd475a81f7047218c2031c067007602fc13180090542020c03482ff010e028c05680a90552024431782fb00c6077a01dc08300ce02f4004801300d201940108077018608dc01d819d1a02158c0cf87e70fc61f948f78321029500ee00480c30476019c041803a8187020c034867d00cd028e0518008800731f41bd8002817f020c033800903ba07bc11f40bd8032002205dc5390ead026e2738710810718f403340758236295a034c06700120a84034801304ca00445688019131a05e404d82f3010e01d431780831a9d026e0338265001235c40ec862d0ffe1462034c09b00d2072c033863d0012193c0338021054233441b983c3055200741ad84a10769026e004801d0012019c04d8ebd00d202ec1e992c51d060ce40df81ca817700240098067013601a495f811d072a0e1c668862d0f22100a04dc06700d20bcc0048087080502465688c3506260092041c00900ce0a8412c80ac80d3019c00480690c7a0dca034c00900ce004c17f801d00ee0f241e5806901de0472034c0670012007400983c907960aa403480870106090c56881dd0c5e018e0f880628107019c00483cb010e0aa40ea80830c5e07e41898d4e8107019c004801d00260f241e582a900d200ee043803a80d318b4041824303ae0472033c10b0011018e55e8d4e804b009431b82110c8a02ac71c81212529011630f876c804b18dc0228b991c7216c2004c557006244540488025001201dc88b80630172019c27e84ff00d2128c25a82e480d313f428782b30e021a5c3c786f30d863242033c48700d20acc3808d030d2e15e42cb80bb0a36484c24286f7013602f431582b500ce053205ec2b30e02340c379809b05c209ac07640bb89f6029c28985cf0196128c04dc6f30772026c00b81508123448403b91170012014c027808880c7013c05c4053801e3e72004d1210062024488f8077222e122c03180510176014c00485fa817701dc88b848b001e08bc2fd40638e3244940318fde816f415c18c911a80ef01dc05b80b982a6449205bc0b700ee0c9488c407780ee042a05bccb90216072456980b6808b083c3228044816f22243278cbe816b044c2014039819e00e2041c08302d502c631a814e815f036c3a440a98602042a051c6970171006e018801a814300a488b409d96621da204bc061017d011e023803703f90256201892f0ab901ce0fe8d4f00e633c2046c05b0315022e15e808d041a3a52043c2a10d3602da041c263049501de041832500ed020e34e863d007501de34e863d083901c6192912480db2b8403640478052011c878406f841a0772036c01903be0af41e582fa80d74acc89540598e2e44aa027c6d500a6013c809848d0bf6003403c863d15fe00aa029d013061e415a027c13720261234027863d0dda01e2027d013223e4acc20680090fe622bc46183208083004c020404597321a0201fd11b090e447a002c043064a18f495e81870062006400e8b9b007e41bc7da90a1000a399465b91930dca469201fc045003200fa022c63d257a0c940188019173600740c390671f5a426c0028e65196e45e43729180808718f40148031222a4af48b78041006200a400991148083061c31e80290062010488a90651f5645c4002871722e6015400e86e522da42648b586fb198e475c3f18901026a209440285011ce2051439486ac8083061c01480410056006401f8fa307664172020c187064a18f40148d0122fe445c8338fad00aa0074372800522f6426c8bc86fb023210843f8800111f204d4411865f0a021c9c06c403f81c2122c31e83a90532020c04e86d5030e05b41d3887b033e3a84602861b008a09241a5808b25ce2bf43c982fb0b2e0e3403b802708f21afa01ec02b222d00ee5d98d4e80574484044818720ae448401891150c7a00ec88f848b00560d1c7ce402b805618f4013850b0a1e0d140c3910f006244541b68435223a0de422d84791fbe014c1288429223500ae88791210062445431e8153224a061c01d9057223e188400280091f3a3f7c15881110056446c37d911c80774acc63540239f6a464c83790a1234a001406b401f801a001c7c1401b8082036a00ac0612229004600d80110732039c00f80230076039400a81411c8e1b5c063803d079600fa01ec03b002203940a0839902e20054073801b003e391c36b80c7002e103a01dc01f003600ec00880e700461bd42e280f10be2391c01e80428047) (q (ReplayFast.packedGroup 6 0x22000c0070002002408580030042004c00c8075000a18f40e580b50022193c00d8017001a047c00540038002042c31e800f0032004c0018dab03960df401180fa8007000408580150002042c00c81cb0806008c001400f80260064007810b0c7a00460008a570396100c3278055000200240c680170022017c01a401b80ce042a00bc001012900560ce81ca80230004235400f80420012006c0fb0002072a004c001001e003403d8008801f00040068009005243ec006800900522972006c00101f9002e1db8c6d024d001e0008556800b00046604003821618f402a92b301f6078c004808f021618f428c82bd01160f6c0524001800a000c00080db00d100160308001800a001c000863522422a3c0444007800e007c0008003000a005c00780070002000c002804f026d001e0088015001a001c005800100623f847cf90592242016400091210ad6022200ac005002a191c00f8011039200040019013007600c48908719224a1a4c06a8085013e065409c91170b1a15e40b08541009e04ec249908e802f448438c912501aa013c88b4011800601e40148001000a00c431e91210022445c38c8717224a013c0354011800601e4000863d000a383401483251a29003e0008d148007000401d800f000600a401e4003800600040088c6e802b0004637401180060374328400f864a353c001c00301fe0012001c00100060724014802b0141000e00780030002448400f803b002a3e74875910f223a01341278a7d016d000e01d801b007d000600c801103e2004c0018017000200bc0088123005a24ec0ec40038026005c000800500ae0074325802f0022048c568816f06220c4c001801f007600c40f5817b11464b1c28c80ad027602940ec82a70b5a18b427e80e303c2238a008c02f0026061c00b8001005e008c07d8011041e146418392e712760002008c001002e0014325801112760bec1a0874e80234cec0174003802e0014000864b0022004c00184fb003200bc012802301f6009c016875307ca4cea016c311024630ea001c019000613d414a802e804b0f541398024804f00bc107820d0a320c1c012c1751319008e31b82110426059a001c0170556001400e8001003e04e4009803b003201f407d81b502b5000600c80050c9600bc122803b000600040fe4003803e065a000c02f0c7a110c01181fb0026067c30a8017000a00bc31e8e0d00021f9c40591eb0fca3574128800300fe3eb2011c01f00763a54344933a802f353c08580f9000b009c01280050392042c09b80050066009c011801f0392042c88e824f223e005c809800f0046009c00281c90216447c2278f9c802f0fac0164005800a008c00f803b01a2005c0288025064a00e200bc005004600ec0688637004a009c320892f002e006401b4017800a008c01d80d10c6e0094320892f0066005c00f803101c22e6c01c8211186a2b4402e82d500da21dc43d81df0a9e024c8f787ed24821d5c3c9851b0af23bf4224917c8073009c01bc02b222d009600f803b006e1a7c0398005003e042c568819b004900de00b8005003e00ec6a784190c8202ec058832b01e210cc1bc810b00e500ce0138005003e00ec887805b0215009e01d803100c2011a00bc0230076009c0608081002e448403880050046005c0198fdf0c6a447c013803b221e007c88e84251176110c91580968067008c00b80050076443c88f80270182448401b86350072003c88b8f9d0916001c1d34027802e00a40e4802b00e2448200bc10b000a007c37280168047008c00a8005003e00c4085863715a2019421c4023802a0014372810a802f042c10886370c8a009403781db066a02ac00b80450e21005e055809b0d0900160028015000a00ec01891710216010c61f4005804600140208023006600bc0028017003e00ec6a7864f0c7a05bc01386310a161a7c19583790836007c1008d5d0106065a020c03b0082042a019c0190047012401180330e32449401d80768093008c00f911d000a008c00b8033006e030488d83ff00a500de060901305321c6489283252026007c88b802d0fea30e488e4033a242008e0308016800b005c043803b0216088c0098004802f00ec00b80d1004600a401d910f007601040fe40238076450a00bc08d0392042c025803b0066005c0119013011200ec01b9055001a0c943109116806f1e9c187911680471c6406d803b203602bc0118495041100ce889803700c5005e01d8017001e1c640248033006e418c84b89ef1f51012600f803b22223e6c0598048811b00ec89f408780c2447a041c299032102060f1803700e5018e38c9162809700ec8a240238052007c01d822a803f00ec011801f00e500fe03081fc80470264011803f021618e4040804b004e143c285864f0dca05bc078847706f2106c221801f096e09d413783c300c6146c345819f18c9020600980228097007c6a7403f806245c400f8c3e8047007c01180b8805700ec01590ea8047012c00fc0310d1a18e4011801f01be4aa4328401f8c72008c0858325088600dc8909117003e138401380a705ca14e4635401f806e448400f8f9d002a415c177862123fa081c01f40238076008c0148077864a00f2011c63908861a3401d81bd0826059c00e80130082008c021407383fa018405c40718e320122034c03b03f9019e09492c50a32) (ReplayFast.packedGroup 0 0x100c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42638 : (runProg 6 (evenMask 217) (s42638,get4 s42638 0) p42638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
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
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h5 h9 h25 h50 h57 h67 h89 h98 h122 h127
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s42638 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3341,(R Z7024 u122 122),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z992,Z4926,Z992,Z992⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5484,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6230,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z320,Z3531,Z7282,Z320⟩,⟨Z1145,Z5091,Z1145,Z1145⟩,⟨Z1970,Z5666,Z1970,Z1970⟩,⟨Z2676,Z6402,Z2676,Z2676⟩⟩,⟨⟨(R u67 Z543 67),Z3816,(R (R Z7518 u25 25) u89 89),(R u67 Z543 67)⟩,⟨(R Z1359 u122 122),Z5235,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2136,(R Z5859 u127 127),Z2136,Z2136⟩,⟨Z2865,Z6584,Z2865,Z2865⟩⟩,⟨⟨Z721,Z4772,(R (R Z7710 u25 25) u89 89),Z721⟩,⟨(R u32 Z1535 32),Z5360,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z6068,Z2314,Z2314⟩,⟨(R u57 Z3117 57),Z6750,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3399,(R (R Z7121 u25 25) u89 89),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1036,Z4960,Z1036,Z1036⟩,⟨Z1828,Z5513,Z1828,Z1828⟩,⟨(R u112 Z2482 112),Z6272,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z356,Z3618,(R (R Z7349 u25 25) u89 89),Z356⟩,⟨Z1175,Z5138,Z1175,Z1175⟩,⟨Z2010,Z5702,Z2010,Z2010⟩,⟨Z2734,(R Z6440 u122 122),Z2734,Z2734⟩⟩,⟨⟨Z586,Z3854,(R (R (R Z7585 u25 25) u89 89) u122 122),Z586⟩,⟨(R Z1412 u89 89),Z5261,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2203,Z5946,Z2203,Z2203⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z6620 u122 122),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z749,Z4801,(R (R Z7726 u25 25) u89 89),Z749⟩,⟨(R u32 Z1578 32),Z5399,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,Z6106,Z2339,Z2339⟩,⟨Z3168,Z6811,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3451,(R Z7170 u122 122),(R u67 Z175 67)⟩,⟨(R Z1090 u81 81),Z5023,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1873,Z5548,Z1873,Z1873⟩,⟨(R u113 Z2603 113),(R (R Z6306 u25 25) u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z392,Z3668,Z7407,Z392⟩,⟨Z1200,Z5178,Z1200,Z1200⟩,⟨Z2029,(R Z5746 u127 127),Z2029,Z2029⟩,⟨Z2774,Z6480,Z2774,Z2774⟩⟩,⟨⟨Z628,Z3880,(R (R Z7638 u25 25) u89 89),Z628⟩,⟨(R u96 Z1452 96),Z5289,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,Z5996,Z2231,Z2231⟩,⟨(R u57 Z3012 57),Z6658,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4839,(R Z7816 u122 122),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),(R Z5430 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),Z6138,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3225,Z6864,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3496,Z7232,(R Z269 u5 5)⟩,⟨Z1124,Z5062,Z1124,Z1124⟩,⟨(R Z1946 u34 34),Z5581,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6350,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z501,Z3741,Z7470,Z501⟩,⟨(R u96 Z1242 96),Z5211,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),Z5794,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6512 u25 25) u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z677,Z4752,(R Z7682 u122 122),Z677⟩,⟨Z1512,Z5317,Z1512,Z1512⟩,⟨(R u48 Z2260 48),Z6030,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3077,Z6696,Z3077,Z3077⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4880,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1655 96),Z5455,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z6172,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3318,Z6962,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3359,Z7049,(R u1 Z40 1)⟩,⟨Z1014,Z4932,Z1014,Z1014⟩,⟨Z1797,Z5492,Z1797,Z1797⟩,⟨(R u48 Z2468 48),Z6244,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R u67 Z332 67),Z3564,Z7315,(R u67 Z332 67)⟩,⟨Z1151,Z5100,Z1151,Z1151⟩,⟨Z1988,(R Z5679 u127 127),Z1988,Z1988⟩,⟨Z2680,Z6414,Z2680,Z2680⟩⟩,⟨⟨(R u67 Z547 67),Z3823,Z7544,(R u67 Z547 67)⟩,⟨Z1377,Z5242,Z1377,Z1377⟩,⟨(R Z2162 u34 34),Z5864,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2872,(R Z6592 u122 122),Z2872,Z2872⟩⟩,⟨⟨Z736,Z4776,(R (R Z7714 u25 25) u89 89),Z736⟩,⟨(R u96 Z1549 96),Z5369,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z6076,Z2319,Z2319⟩,⟨Z3139,Z6758,Z3139,Z3139⟩⟩⟩,⟨⟨⟨Z153,Z3427,(R (R (R Z7125 u25 25) u89 89) u122 122),Z153⟩,⟨Z1040,Z4979,Z1040,Z1040⟩,⟨(R Z1844 u34 34),Z5529,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2487 112),Z6280,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z365,Z3644,Z7371,Z365⟩,⟨Z1185,Z5144,Z1185,Z1185⟩,⟨Z2016,Z5712,Z2016,Z2016⟩,⟨Z2754,(R (R Z6450 u25 25) u89 89),Z2754,Z2754⟩⟩,⟨⟨Z591,Z3861,Z7601,Z591⟩,⟨(R u32 Z1424 32),Z5266,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2209,Z5960,Z2209,Z2209⟩,⟨(R u57 Z2953 57),Z6628,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z764,Z4805,(R (R (R Z7730 u25 25) u89 89) u122 122),Z764⟩,⟨(R u96 Z1599 96),Z5409,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2343,Z6114,Z2343,Z2343⟩,⟨Z3182,Z6828,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z185,Z3456,(R (R Z7191 u25 25) u89 89),Z185⟩,⟨Z1095,Z5042,Z1095,Z1095⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5560,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2613 113),Z6318,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z405,Z3677,(R (R Z7435 u25 25) u89 89),Z405⟩,⟨(R u32 Z1212 32),(R Z5186 u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),(R Z5751 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2781,Z6488,Z2781,Z2781⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3884,(R (R Z7642 u25 25) u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨Z1463,Z5299,Z1463,Z1463⟩,⟨Z2237,Z6004,Z2237,Z2237⟩,⟨Z3035,Z6668,Z3035,Z3035⟩⟩,⟨⟨Z883,(R Z4848 u127 127),(R Z7824 u122 122),Z883⟩,⟨(R u96 Z1643 96),Z5434,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z6148,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3234,(R (R Z6890 u25 25) u89 89),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z288,Z3503,(R (R Z7241 u25 25) u89 89),Z288⟩,⟨Z1129,Z5066,Z1129,Z1129⟩,⟨Z1953,(R Z5586 u127 127),Z1953,Z1953⟩,⟨Z2660,(R (R Z6360 u25 25) u89 89),Z2660,Z2660⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3760,(R Z7487 u122 122),(R (R Z509 u66 66) u73 73)⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z5825,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2823,(R (R Z6520 u25 25) u89 89),Z2823,Z2823⟩⟩,⟨⟨Z692,Z4756,(R (R Z7698 u25 25) u89 89),Z692⟩,⟨Z1516,Z5330,Z1516,Z1516⟩,⟨(R u112 Z2274 112),Z6038,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3099 u122 122),(R Z6704 u122 122),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z4903 u127 127),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1749 98),Z5460,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2410 48),Z6182,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3322,Z6975,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3384,(R (R Z7084 u25 25) u89 89),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1019,Z4940,Z1019,Z1019⟩,⟨(R u67 Z1801 67),(R Z5498 u127 127),(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u112 Z2474 112),(R (R Z6252 u25 25) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z336,Z3594,(R (R Z7332 u25 25) u89 89),Z336⟩,⟨Z1160,Z5107,Z1160,Z1160⟩,⟨Z1993,(R Z5686 u127 127),Z1993,Z1993⟩,⟨(R u113 Z2714 113),Z6424,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z557,Z3827,Z7573,Z557⟩,⟨Z1395,Z5252,Z1395,Z1395⟩,⟨Z2169,(R Z5870 u127 127),Z2169,Z2169⟩,⟨Z2890,Z6600,Z2890,Z2890⟩⟩,⟨⟨Z740,Z4784,(R (R Z7718 u25 25) u89 89),Z740⟩,⟨(R u96 Z1559 96),Z5376,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,Z6088,Z2329,Z2329⟩,⟨(R (R Z3153 u121 121) u127 127),(R (R Z6782 u25 25) u89 89),(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨Z159,Z3433,(R Z7149 u122 122),Z159⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4994,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1848 98),Z5534,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6288,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨Z375,Z3653,Z7381,Z375⟩,⟨Z1189,Z5148,Z1189,Z1189⟩,⟨Z2020,Z5721,Z2020,Z2020⟩,⟨(R (R Z2759 u50 50) u53 53),Z6460,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z612,Z3866,(R Z7615 u122 122),Z612⟩,⟨(R u32 Z1431 32),Z5272,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2217,Z5968,Z2217,Z2217⟩,⟨Z2962,Z6640,Z2962,Z2962⟩⟩,⟨⟨Z773,Z4810,(R Z7788 u122 122),Z773⟩,⟨(R u96 Z1604 96),Z5415,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),Z6122,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3204,(R (R Z6833 u25 25) u89 89),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z247,Z3463,Z7211,Z247⟩,⟨Z1105,(R Z5050 u127 127),Z1105,Z1105⟩,⟨(R Z1918 u97 97),Z5564,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2617 113),Z6332,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z473,Z3706,(R (R Z7439 u25 25) u89 89),Z473⟩,⟨(R u32 Z1219 32),Z5196,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),Z5775,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2785,(R (R Z6500 u25 25) u89 89),Z2785,Z2785⟩⟩,⟨⟨Z660,Z4734,Z7667,Z660⟩,⟨(R Z1488 u25 25),Z5304,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2243 48),Z6014,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3048 u121 121) u127 127),Z6676,(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4863,(R Z7840 u122 122),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5438,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z6156,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6916,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3514,(R (R (R Z7245 u25 25) u89 89) u122 122),(R (R Z295 u66 66) u69 69)⟩,⟨Z1137,Z5070,Z1137,Z1137⟩,⟨(R u98 Z1957 98),Z5628,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2667,Z6380,Z2667,Z2667⟩⟩,⟨⟨Z518,Z3764,(R (R Z7501 u25 25) u89 89),Z518⟩,⟨Z1333,Z5224,Z1333,Z1333⟩,⟨(R u57 Z2095 57),Z5832,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2836,(R (R Z6528 u25 25) u89 89),Z2836,Z2836⟩⟩,⟨⟨Z702,Z4760,(R (R (R Z7702 u25 25) u89 89) u122 122),Z702⟩,⟨(R u32 Z1521 32),Z5337,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),Z6048,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3104 u122 122),Z6712,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u67 Z970 67),Z4910,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5464,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u112 Z2431 112),Z6198,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3326,(R (R Z6986 u25 25) u89 89),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3393,Z7114,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1028,Z4948,Z1028,Z1028⟩,⟨(R Z1812 u97 97),(R Z5505 u127 127),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2478 112),Z6266,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z346,Z3614,(R (R Z7344 u25 25) u89 89),Z346⟩,⟨Z1164,Z5127,Z1164,Z1164⟩,⟨Z1999,Z5695,Z1999,Z1999⟩,⟨(R u113 Z2724 113),Z6432,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z567,Z3831,(R (R Z7581 u25 25) u89 89),Z567⟩,⟨(R Z1408 u89 89),(R Z5257 u127 127),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2185 u122 122),Z5891,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 (R u49 Z2898 49) 57),Z6608,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z745,Z4791,(R (R Z7722 u25 25) u89 89),Z745⟩,⟨(R u32 Z1574 32),Z5391,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2334,Z6098,Z2334,Z2334⟩,⟨(R (R Z3157 u121 121) u127 127),Z6799,(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3439,(R Z7155 u122 122),(R Z165 u3 3)⟩,⟨Z1072,(R Z5001 u127 127),Z1072,Z1072⟩,⟨(R u98 Z1859 98),Z5540,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6296,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z380,Z3660,(R (R Z7400 u25 25) u89 89),Z380⟩,⟨Z1196,Z5160,Z1196,Z1196⟩,⟨Z2025,Z5733,Z2025,Z2025⟩,⟨Z2769,Z6470,Z2769,Z2769⟩⟩,⟨⟨Z617,Z3875,(R (R Z7634 u25 25) u89 89),Z617⟩,⟨(R u96 Z1445 96),Z5280,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,Z5980,Z2227,Z2227⟩,⟨Z3005,Z6648,Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4817,(R Z7805 u122 122),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z5422,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),(R (R Z6127 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3208,(R (R Z6837 u25 25) u89 89),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z263,Z3488,Z7218,Z263⟩,⟨Z1116,Z5058,Z1116,Z1116⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z5576 u127 127),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2646,(R Z6340 u122 122),Z2646,Z2646⟩⟩,⟨⟨(R Z483 u9 9),Z3719,(R (R Z7443 u25 25) u89 89),(R Z483 u9 9)⟩,⟨(R u96 Z1235 96),Z5202,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),(R Z5785 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2796,(R (R Z6504 u25 25) u89 89),Z2796,Z2796⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4743,Z7671,(R (R Z669 u69 69) u73 73)⟩,⟨Z1502,(R Z5309 u127 127),Z1502,Z1502⟩,⟨(R u48 Z2253 48),Z6022,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3052,Z6686,Z3052,Z3052⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4873,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1651 96),(R Z5442 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z6164,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6935 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z300,Z3521,(R Z7275 u122 122),Z300⟩,⟨Z1141,Z5077,Z1141,Z1141⟩,⟨(R u98 Z1963 98),Z5658,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2672,Z6394,Z2672,Z2672⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3799,(R (R Z7514 u25 25) u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1355 u89 89) u122 122),Z5230,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5837 u127 127),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2840,Z6572,Z2840,Z2840⟩⟩,⟨⟨Z714,(R Z4767 u127 127),(R (R Z7706 u25 25) u89 89),Z714⟩,⟨(R u32 Z1531 32),Z5353,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z6056,Z2295,Z2295⟩,⟨Z3109,Z6740,Z3109,Z3109⟩⟩,⟨⟨(R Z984 u81 81),Z4917,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5470,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u48 Z2456 48),Z6218,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3333,(R (R Z6990 u25 25) u89 89),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3351,(R Z7034 u122 122),(R u1 Z36 1)⟩,⟨Z993,Z4927,Z993,Z993⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5486,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),Z6238,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3533,Z7302,(R (R Z323 u3 3) u5 5)⟩,⟨Z1146,Z5092,Z1146,Z1146⟩,⟨Z1974,Z5668,Z1974,Z1974⟩,⟨Z2677,Z6404,Z2677,Z2677⟩⟩,⟨⟨Z544,Z3817,(R (R (R Z7519 u25 25) u89 89) u122 122),Z544⟩,⟨Z1360,Z5236,Z1360,Z1360⟩,⟨Z2146,Z5860,Z2146,Z2146⟩,⟨Z2866,Z6586,Z2866,Z2866⟩⟩,⟨⟨Z723,Z4773,(R (R Z7711 u25 25) u89 89),Z723⟩,⟨(R u96 Z1546 96),(R Z5362 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z6070,Z2315,Z2315⟩,⟨(R u57 Z3118 57),Z6751,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3412,(R (R Z7122 u25 25) u89 89),(R u67 Z139 67)⟩,⟨Z1037,Z4971,Z1037,Z1037⟩,⟨(R Z1839 u34 34),Z5521,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2483 112),Z6274,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z357,Z3619,(R (R (R Z7350 u25 25) u89 89) u122 122),Z357⟩,⟨Z1177,Z5139,Z1177,Z1177⟩,⟨Z2013,(R Z5704 u127 127),Z2013,Z2013⟩,⟨Z2748,Z6444,Z2748,Z2748⟩⟩,⟨⟨Z587,Z3858,(R (R Z7586 u25 25) u89 89),Z587⟩,⟨(R u32 Z1418 32),Z5263,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2204,Z5954,Z2204,Z2204⟩,⟨(R u57 (R Z2916 u25 25) 57),Z6622,(R u57 (R Z2916 u25 25) 57),(R u57 (R Z2916 u25 25) 57)⟩⟩,⟨⟨Z761,Z4802,(R (R (R Z7727 u25 25) u89 89) u122 122),Z761⟩,⟨(R u32 Z1580 32),Z5404,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2340,Z6108,Z2340,Z2340⟩,⟨Z3175,(R (R Z6818 u25 25) u89 89),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3452,(R (R Z7177 u25 25) u89 89),(R u67 Z176 67)⟩,⟨(R (R Z1091 u69 69) u81 81),Z5030,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z5550 u127 127),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2604 113),(R (R Z6308 u25 25) u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z400,Z3670,(R (R Z7412 u25 25) u89 89),Z400⟩,⟨(R u32 Z1206 32),Z5183,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2030,Z5747,Z2030,Z2030⟩,⟨Z2775,(R Z6482 u122 122),Z2775,Z2775⟩⟩,⟨⟨Z634,Z3881,(R (R Z7639 u25 25) u89 89),Z634⟩,⟨(R u96 Z1456 96),(R Z5291 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2234,Z5998,Z2234,Z2234⟩,⟨(R u57 Z3015 57),Z6660,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4840,Z7817,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1638 32),Z5431,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),Z6140,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3226,(R Z6866 u122 122),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3498,Z7237,(R Z270 u5 5)⟩,⟨Z1126,Z5063,Z1126,Z1126⟩,⟨Z1948,Z5582,Z1948,Z1948⟩,⟨(R (R Z2651 u50 50) u51 51),Z6352,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z504,Z3756,(R Z7471 u122 122),Z504⟩,⟨(R u96 Z1244 96),Z5213,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2070 112),(R Z5815 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2816,(R (R Z6514 u25 25) u89 89),Z2816,Z2816⟩⟩,⟨⟨Z678,Z4753,Z7684,Z678⟩,⟨(R Z1513 u89 89),Z5324,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2261 48),Z6032,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3078,Z6698,Z3078,Z3078⟩⟩,⟨⟨Z936,(R Z4882 u127 127),Z936,Z936⟩,⟨(R u96 Z1656 96),Z5456,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),Z6174,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3319,(R Z6968 u122 122),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3372,(R (R Z7057 u25 25) u89 89),(R u1 Z41 1)⟩,⟨Z1015,Z4933,Z1015,Z1015⟩,⟨(R u67 Z1798 67),Z5495,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2471 48),Z6246,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u67 Z333 67),Z3566,Z7316,(R u67 Z333 67)⟩,⟨Z1152,(R Z5101 u127 127),Z1152,Z1152⟩,⟨Z1989,Z5681,Z1989,Z1989⟩,⟨(R u113 Z2708 113),Z6416,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z548,Z3824,(R Z7549 u122 122),Z548⟩,⟨Z1379,Z5247,Z1379,Z1379⟩,⟨(R u98 Z2164 98),(R Z5865 u127 127),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2876,Z6594,Z2876,Z2876⟩⟩,⟨⟨Z737,Z4778,(R (R (R Z7715 u25 25) u89 89) u122 122),Z737⟩,⟨(R u96 Z1556 96),Z5370,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z6080,Z2326,Z2326⟩,⟨Z3141,(R (R Z6768 u25 25) u89 89),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z154,Z3428,(R (R Z7126 u25 25) u89 89),Z154⟩,⟨Z1041,Z4983,Z1041,Z1041⟩,⟨(R u98 Z1845 98),(R Z5531 u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2506 113),(R Z6282 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z366,Z3645,Z7372,Z366⟩,⟨Z1186,Z5145,Z1186,Z1186⟩,⟨Z2017,Z5713,Z2017,Z2017⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6451 u25 25) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z593,Z3862,Z7603,Z593⟩,⟨(R u32 Z1425 32),(R Z5267 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2210,Z5962,Z2210,Z2210⟩,⟨(R u57 Z2956 57),Z6632,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z765,Z4807,(R (R (R Z7731 u25 25) u89 89) u122 122),Z765⟩,⟨(R u96 Z1600 96),Z5412,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2344,Z6116,Z2344,Z2344⟩,⟨Z3184,(R (R Z6830 u25 25) u89 89),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z186,Z3458,Z7202,Z186⟩,⟨Z1100,Z5043,Z1100,Z1100⟩,⟨Z1899,Z5561,Z1899,Z1899⟩,⟨(R u113 Z2614 113),Z6320,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z3679,(R (R Z7436 u25 25) u89 89),Z459⟩,⟨(R u32 Z1215 32),(R Z5189 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z5764,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2782,Z6490,Z2782,Z2782⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3885,Z7656,(R (R Z644 u5 5) u9 9)⟩,⟨Z1466,Z5300,Z1466,Z1466⟩,⟨Z2238,Z6006,Z2238,Z2238⟩,⟨Z3045,Z6670,Z3045,Z3045⟩⟩,⟨⟨Z895,Z4854,Z7825,Z895⟩,⟨(R u96 Z1644 96),Z5435,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z6150,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3235,Z6893,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z289,Z3505,(R (R Z7242 u25 25) u89 89),Z289⟩,⟨Z1131,Z5067,Z1131,Z1131⟩,⟨Z1954,Z5592,Z1954,Z1954⟩,⟨Z2664,Z6368,Z2664,Z2664⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3761,(R (R Z7490 u25 25) u89 89),(R (R Z510 u66 66) u73 73)⟩,⟨Z1324,Z5220,Z1324,Z1324⟩,⟨(R u112 Z2076 112),Z5826,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2832,(R (R (R Z6522 u25 25) u89 89) u122 122),Z2832,Z2832⟩⟩,⟨⟨Z694,Z4757,(R (R Z7699 u25 25) u89 89),Z694⟩,⟨(R Z1517 u89 89),Z5332,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2275 112),Z6040,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3100 u122 122),(R Z6706 u122 122),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4904,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1750 98),Z5461,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u48 Z2411 48),Z6184,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3323,(R (R Z6983 u25 25) u89 89),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3385,(R (R Z7096 u25 25) u89 89),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1024,Z4942,Z1024,Z1024⟩,⟨Z1808,Z5499,Z1808,Z1808⟩,⟨(R u112 Z2475 112),Z6260,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u67 Z343 67),Z3595,Z7336,(R u67 Z343 67)⟩,⟨Z1161,Z5110,Z1161,Z1161⟩,⟨Z1994,(R Z5692 u127 127),Z1994,Z1994⟩,⟨(R u113 Z2718 113),Z6426,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u67 Z558 67),Z3828,Z7574,(R u67 Z558 67)⟩,⟨Z1404,Z5253,Z1404,Z1404⟩,⟨(R u98 Z2171 98),(R Z5871 u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2891,Z6602,Z2891,Z2891⟩⟩,⟨⟨Z741,Z4787,(R (R Z7719 u25 25) u89 89),Z741⟩,⟨(R u96 Z1560 96),Z5377,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2331,(R Z6090 u122 122),Z2331,Z2331⟩,⟨(R (R Z3154 u121 121) u127 127),Z6786,(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨Z160,Z3434,Z7150,Z160⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4996,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1856 98),Z5537,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2549 113),Z6290,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z377,Z3654,(R Z7389 u122 122),Z377⟩,⟨Z1190,Z5149,Z1190,Z1190⟩,⟨Z2021,Z5727,Z2021,Z2021⟩,⟨Z2762,Z6462,Z2762,Z2762⟩⟩,⟨⟨Z613,Z3868,Z7616,Z613⟩,⟨(R u32 Z1432 32),Z5274,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2218,Z5974,Z2218,Z2218⟩,⟨Z2965,(R Z6642 u122 122),Z2965,Z2965⟩⟩,⟨⟨Z774,(R Z4812 u127 127),(R Z7800 u122 122),Z774⟩,⟨(R u96 Z1606 96),(R Z5416 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z6124,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3205 u122 122),(R (R Z6834 u25 25) u89 89),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨Z258,Z3464,Z7214,Z258⟩,⟨Z1108,(R Z5053 u127 127),Z1108,Z1108⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5565 u127 127),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2626,Z6334,Z2626,Z2626⟩⟩,⟨⟨Z475,Z3708,(R (R Z7440 u25 25) u89 89),Z475⟩,⟨(R u32 Z1221 32),Z5197,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),Z5776,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2786,(R (R Z6501 u25 25) u89 89),Z2786,Z2786⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4736,Z7668,(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1489 u25 25),Z5305,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2247 48),Z6016,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3049 u121 121),(R Z6680 u122 122),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4865,(R Z7846 u122 122),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5439,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),(R Z6158 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6921 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3515,(R (R Z7246 u25 25) u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨Z1138,Z5071,Z1138,Z1138⟩,⟨Z1959,(R Z5649 u127 127),Z1959,Z1959⟩,⟨Z2669,Z6384,Z2669,Z2669⟩⟩,⟨⟨Z519,Z3793,Z7505,Z519⟩,⟨Z1347,Z5225,Z1347,Z1347⟩,⟨(R (R Z2105 u9 9) u33 33),Z5833,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2837 u127 127),(R (R Z6530 u25 25) u89 89),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z704,Z4762,(R (R Z7703 u25 25) u89 89),Z704⟩,⟨(R u32 Z1522 32),(R Z5339 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z6050,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3105,(R (R Z6720 u25 25) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u67 Z972 67),Z4912,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5467,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2432 112),Z6200,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3327,(R (R Z6987 u25 25) u89 89),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3394,Z7117,(R u67 (R u65 Z127 65) 67)⟩,⟨Z1029,Z4953,Z1029,Z1029⟩,⟨Z1818,Z5506,Z1818,Z1818⟩,⟨(R u112 Z2479 112),Z6267,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3615,(R (R Z7345 u25 25) u89 89),(R Z350 u69 69)⟩,⟨Z1165,Z5132,Z1165,Z1165⟩,⟨Z2004,Z5696,Z2004,Z2004⟩,⟨(R u113 Z2725 113),Z6434,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z568,Z3832,(R (R Z7582 u25 25) u89 89),Z568⟩,⟨(R Z1409 u89 89),Z5258,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2189,Z5903,Z2189,Z2189⟩,⟨(R u57 (R u49 Z2901 49) 57),Z6614,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z746,Z4793,(R (R Z7723 u25 25) u89 89),Z746⟩,⟨(R u32 Z1575 32),Z5393,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2335,Z6100,Z2335,Z2335⟩,⟨Z3158,Z6806,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3443,Z7156,(R u67 Z172 67)⟩,⟨Z1077,Z5007,Z1077,Z1077⟩,⟨(R u98 Z1860 98),(R Z5541 u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2555 113),Z6298,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z382,Z3661,Z7402,Z382⟩,⟨Z1197,Z5167,Z1197,Z1197⟩,⟨Z2026,Z5743,Z2026,Z2026⟩,⟨Z2770,Z6472,Z2770,Z2770⟩⟩,⟨⟨Z618,Z3876,(R (R Z7635 u25 25) u89 89),Z618⟩,⟨(R u96 Z1446 96),Z5286,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2228,Z5982,Z2228,Z2228⟩,⟨Z3006,Z6650,Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4818,Z7810,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z5423,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),(R (R Z6128 u25 25) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3210 u122 122),(R (R Z6838 u25 25) u89 89),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨Z265,Z3489,Z7221,Z265⟩,⟨Z1119,Z5059,Z1119,Z1119⟩,⟨Z1924,Z5577,Z1924,Z1924⟩,⟨Z2647,Z6342,Z2647,Z2647⟩⟩,⟨⟨(R Z484 u9 9),Z3733,Z7454,(R Z484 u9 9)⟩,⟨(R u96 Z1236 96),Z5203,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),(R Z5787 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2797,(R (R Z6506 u25 25) u89 89),Z2797,Z2797⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4745,Z7672,(R (R Z670 u69 69) u73 73)⟩,⟨Z1506,(R Z5312 u127 127),Z1506,Z1506⟩,⟨(R u48 Z2254 48),Z6024,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3054,Z6688,Z3054,Z3054⟩⟩,⟨⟨(R Z931 u81 81),(R Z4875 u127 127),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1652 96),Z5448,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z6166,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6948 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z308,Z3524,Z7276,Z308⟩,⟨Z1142,Z5078,Z1142,Z1142⟩,⟨Z1966,Z5659,Z1966,Z1966⟩,⟨Z2673,Z6396,Z2673,Z2673⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3800,(R (R Z7515 u25 25) u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1356 u89 89) u122 122),Z5231,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z5849 u127 127),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2841,Z6574,Z2841,Z2841⟩⟩,⟨⟨Z715,Z4768,(R (R Z7707 u25 25) u89 89),Z715⟩,⟨(R u32 Z1532 32),Z5355,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2304,(R (R Z6058 u25 25) u89 89),Z2304,Z2304⟩,⟨(R u57 Z3111 57),Z6741,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z989,Z4921,Z989,Z989⟩,⟨Z1765,Z5473,Z1765,Z1765⟩,⟨(R u48 Z2457 48),(R Z6224 u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3335,(R (R Z6991 u25 25) u89 89),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3352,(R (R Z7042 u25 25) u89 89),(R u1 Z37 1)⟩,⟨Z999,Z4929,Z999,Z999⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5487 u127 127),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z6240,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3536,(R (R Z7309 u25 25) u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨Z1147,Z5094,Z1147,Z1147⟩,⟨Z1977,Z5669,Z1977,Z1977⟩,⟨Z2678,(R (R Z6406 u25 25) u89 89),Z2678,Z2678⟩⟩,⟨⟨Z545,Z3820,(R (R Z7520 u25 25) u89 89),Z545⟩,⟨Z1368,Z5239,Z1368,Z1368⟩,⟨(R Z2158 u34 34),(R Z5862 u127 127),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2867,Z6588,Z2867,Z2867⟩⟩,⟨⟨Z724,Z4774,(R (R Z7712 u25 25) u89 89),Z724⟩,⟨(R u96 Z1547 96),Z5363,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2316,Z6072,Z2316,Z2316⟩,⟨Z3121,(R (R Z6753 u25 25) u89 89),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z141,Z3417,(R (R Z7123 u25 25) u89 89),Z141⟩,⟨Z1038,Z4973,Z1038,Z1038⟩,⟨(R Z1840 u34 34),Z5524,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2484 112),Z6276,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z359,Z3620,(R (R Z7351 u25 25) u89 89),Z359⟩,⟨Z1178,Z5140,Z1178,Z1178⟩,⟨Z2014,(R Z5706 u127 127),Z2014,Z2014⟩,⟨Z2749,Z6446,Z2749,Z2749⟩⟩,⟨⟨Z588,Z3859,(R (R Z7587 u25 25) u89 89),Z588⟩,⟨(R u32 Z1419 32),Z5264,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,Z5956,Z2205,Z2205⟩,⟨(R u57 Z2947 57),Z6624,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z762,Z4803,(R (R Z7728 u25 25) u89 89),Z762⟩,⟨(R u32 Z1581 32),Z5405,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2341,Z6110,Z2341,Z2341⟩,⟨Z3176,Z6822,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3454,Z7181,(R u67 Z177 67)⟩,⟨(R (R Z1093 u69 69) u81 81),Z5031,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5551,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2605 113),Z6314,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z403,Z3672,(R (R Z7423 u25 25) u89 89),Z403⟩,⟨(R u32 Z1209 32),Z5184,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),Z5748,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2776,(R Z6484 u122 122),Z2776,Z2776⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3882,(R (R (R Z7640 u25 25) u89 89) u122 122),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1457 96),Z5293,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2235,Z6000,Z2235,Z2235⟩,⟨Z3018,(R Z6664 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4843,Z7818,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1640 32),Z5432,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),Z6142,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3232,Z6867,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3500,(R (R Z7239 u25 25) u89 89),(R Z272 u5 5)⟩,⟨Z1127,Z5064,Z1127,Z1127⟩,⟨(R Z1950 u34 34),(R Z5583 u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6356,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3758,Z7472,(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1245 96),Z5214,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2071 112),(R Z5816 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2817,(R (R Z6516 u25 25) u89 89),Z2817,Z2817⟩⟩,⟨⟨Z679,Z4754,(R Z7685 u122 122),Z679⟩,⟨(R Z1514 u89 89),Z5325,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2269 112),Z6034,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3086,Z6700,Z3086,Z3086⟩⟩,⟨⟨Z941,Z4891,Z941,Z941⟩,⟨(R u96 Z1657 96),Z5458,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z6175,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3320,Z6969,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3375,Z7061,(R u1 Z43 1)⟩,⟨Z1016,(R Z4936 u127 127),Z1016,Z1016⟩,⟨Z1799,Z5496,Z1799,Z1799⟩,⟨(R u112 Z2472 112),Z6248,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z334,Z3572,(R (R Z7321 u25 25) u89 89),Z334⟩,⟨Z1155,Z5104,Z1155,Z1155⟩,⟨Z1990,Z5683,Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z6418,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u67 Z555 67),Z3825,Z7550,(R u67 Z555 67)⟩,⟨Z1380,Z5248,Z1380,Z1380⟩,⟨Z2166,Z5866,Z2166,Z2166⟩,⟨Z2887,Z6596,Z2887,Z2887⟩⟩,⟨⟨Z738,Z4779,(R (R Z7716 u25 25) u89 89),Z738⟩,⟨(R u96 Z1557 96),(R Z5372 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z6084,Z2327,Z2327⟩,⟨Z3151,Z6772,Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z156,Z3430,(R (R Z7127 u25 25) u89 89),Z156⟩,⟨Z1042,Z4985,Z1042,Z1042⟩,⟨(R u98 Z1846 98),Z5532,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2507 113),(R Z6284 u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z372,Z3649,Z7377,Z372⟩,⟨Z1187,Z5146,Z1187,Z1187⟩,⟨Z2018,Z5714,Z2018,Z2018⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6452 u25 25) u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z595,Z3863,Z7608,Z595⟩,⟨(R u32 Z1426 32),Z5269,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2212,Z5963,Z2212,Z2212⟩,⟨Z2958,Z6634,Z2958,Z2958⟩⟩,⟨⟨Z771,Z4808,(R (R Z7732 u25 25) u89 89),Z771⟩,⟨(R u96 Z1601 96),Z5413,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2345,Z6118,Z2345,Z2345⟩,⟨Z3193,(R (R Z6831 u25 25) u89 89),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z187,Z3460,(R (R Z7204 u25 25) u89 89),Z187⟩,⟨Z1101,(R Z5046 u127 127),Z1101,Z1101⟩,⟨Z1905,Z5562,Z1905,Z1905⟩,⟨(R u113 Z2615 113),Z6322,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z471,Z3680,(R (R Z7437 u25 25) u89 89),Z471⟩,⟨(R u32 Z1216 32),Z5190,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2041 48),Z5765,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2783,Z6492,Z2783,Z2783⟩⟩,⟨⟨Z647,Z3886,(R Z7657 u122 122),Z647⟩,⟨Z1480,(R Z5302 u127 127),Z1480,Z1480⟩,⟨Z2240,Z6008,Z2240,Z2240⟩,⟨(R (R Z3046 u121 121) u127 127),Z6672,(R (R Z3046 u121 121) u127 127),(R (R Z3046 u121 121) u127 127)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4859,(R Z7827 u122 122),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5436,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z6152,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3236,Z6897,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z293,Z3506,(R (R Z7243 u25 25) u89 89),Z293⟩,⟨Z1133,Z5068,Z1133,Z1133⟩,⟨(R u98 Z1955 98),(R Z5597 u127 127),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2665,Z6372,Z2665,Z2665⟩⟩,⟨⟨(R Z511 u66 66),Z3762,Z7492,(R Z511 u66 66)⟩,⟨Z1325,(R Z5221 u127 127),Z1325,Z1325⟩,⟨Z2083,(R Z5827 u127 127),Z2083,Z2083⟩,⟨(R Z2834 u127 127),(R (R (R Z6524 u25 25) u89 89) u122 122),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z695,Z4758,(R (R Z7700 u25 25) u89 89),Z695⟩,⟨(R Z1518 u89 89),Z5334,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2279 112),Z6044,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3101 u122 122),(R Z6708 u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z967,Z4906,Z967,Z967⟩,⟨(R u98 Z1752 98),Z5462,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u112 Z2428 112),Z6186,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3324,(R (R Z6984 u25 25) u89 89),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3388,(R (R Z7107 u25 25) u89 89),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1025,Z4946,Z1025,Z1025⟩,⟨(R u67 Z1809 67),Z5503,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2476 112),Z6262,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u67 Z344 67),Z3596,(R Z7340 u122 122),(R u67 Z344 67)⟩,⟨Z1162,Z5116,Z1162,Z1162⟩,⟨Z1996,Z5693,Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6428,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z561 u73 73),Z3829,(R (R Z7579 u25 25) u89 89),(R Z561 u73 73)⟩,⟨Z1406,Z5254,Z1406,Z1406⟩,⟨(R u98 Z2177 98),(R Z5872 u127 127),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2892,Z6604,Z2892,Z2892⟩⟩,⟨⟨Z742,Z4789,(R (R (R Z7720 u25 25) u89 89) u122 122),Z742⟩,⟨(R u96 Z1561 96),Z5378,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2332,(R Z6092 u122 122),Z2332,Z2332⟩,⟨(R Z3155 u127 127),Z6791,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩⟩,⟨⟨⟨Z161,Z3436,Z7152,Z161⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4998,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1857 98),Z5538,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6292,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z378,Z3656,(R Z7395 u122 122),Z378⟩,⟨Z1193,Z5152,Z1193,Z1193⟩,⟨Z2023,Z5728,Z2023,Z2023⟩,⟨Z2764,Z6464,Z2764,Z2764⟩⟩,⟨⟨Z614,Z3873,(R Z7630 u122 122),Z614⟩,⟨(R u96 Z1440 96),Z5277,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,Z5976,Z2223,Z2223⟩,⟨Z2999,(R Z6644 u122 122),Z2999,Z2999⟩⟩,⟨⟨Z775,Z4814,Z7802,Z775⟩,⟨(R Z1624 u127 127),(R Z5417 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2351 48),(R (R Z6125 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3206 u122 122),(R (R Z6835 u25 25) u89 89),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨Z261,Z3465,Z7215,Z261⟩,⟨Z1113,(R Z5056 u127 127),Z1113,Z1113⟩,⟨(R (R Z1920 u69 69) u97 97),Z5573,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2628,Z6336,Z2628,Z2628⟩⟩,⟨⟨Z478,Z3710,(R (R (R Z7441 u25 25) u89 89) u122 122),Z478⟩,⟨(R u96 Z1229 96),Z5198,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z5779,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2787,(R (R Z6502 u25 25) u89 89),Z2787,Z2787⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4737,Z7669,(R (R Z666 u69 69) u73 73)⟩,⟨Z1500,(R Z5306 u127 127),Z1500,Z1500⟩,⟨(R u48 Z2248 48),(R Z6018 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3050 u127 127),Z6682,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z920,Z4868,(R Z7849 u122 122),Z920⟩,⟨(R u96 Z1649 96),Z5440,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),(R Z6160 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6925,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3517,(R (R Z7247 u25 25) u89 89),(R (R Z298 u66 66) u69 69)⟩,⟨Z1139,(R Z5072 u127 127),Z1139,Z1139⟩,⟨Z1960,(R Z5652 u127 127),Z1960,Z1960⟩,⟨Z2670,Z6388,Z2670,Z2670⟩⟩,⟨⟨Z522,Z3794,Z7507,Z522⟩,⟨Z1350,Z5227,Z1350,Z1350⟩,⟨Z2110,(R Z5834 u127 127),Z2110,Z2110⟩,⟨(R Z2838 u127 127),(R (R Z6532 u25 25) u89 89),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z705,Z4763,(R (R Z7704 u25 25) u89 89),Z705⟩,⟨(R u32 Z1523 32),Z5345,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),Z6052,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u57 Z3106 57),Z6729,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u67 Z979 67),Z4915,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5468,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u112 Z2434 112),Z6202,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3328,(R (R Z6988 u25 25) u89 89),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3395,(R (R Z7119 u25 25) u89 89),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1030,Z4957,Z1030,Z1030⟩,⟨Z1824,(R Z5507 u127 127),Z1824,Z1824⟩,⟨(R u112 Z2480 112),Z6268,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z353,Z3616,(R (R Z7346 u25 25) u89 89),Z353⟩,⟨Z1167,Z5133,Z1167,Z1167⟩,⟨Z2006,(R Z5697 u127 127),Z2006,Z2006⟩,⟨(R u113 Z2726 113),Z6436,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z569,Z3835,(R (R Z7583 u25 25) u89 89),Z569⟩,⟨(R Z1410 u89 89),Z5259,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2192,Z5930,Z2192,Z2192⟩,⟨(R u57 (R u49 Z2904 49) 57),Z6616,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z747,Z4799,(R (R (R Z7724 u25 25) u89 89) u122 122),Z747⟩,⟨(R u32 Z1576 32),Z5394,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,Z6102,Z2337,Z2337⟩,⟨Z3163,(R (R Z6807 u25 25) u89 89),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3445,(R Z7167 u122 122),(R u67 Z173 67)⟩,⟨Z1083,Z5015,Z1083,Z1083⟩,⟨Z1869,Z5543,Z1869,Z1869⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6300,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z383,Z3663,Z7404,Z383⟩,⟨Z1198,(R Z5171 u127 127),Z1198,Z1198⟩,⟨Z2027,Z5744,Z2027,Z2027⟩,⟨Z2771,Z6476,Z2771,Z2771⟩⟩,⟨⟨Z621,Z3878,(R (R Z7636 u25 25) u89 89),Z621⟩,⟨(R u96 Z1450 96),Z5287,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z5984,Z2229,Z2229⟩,⟨Z3009,Z6652,Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4822,(R Z7812 u122 122),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1632 32),Z5427,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),Z6134,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3222,Z6857,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z267,Z3491,(R (R Z7227 u25 25) u89 89),Z267⟩,⟨Z1121,Z5060,Z1121,Z1121⟩,⟨Z1932,Z5579,Z1932,Z1932⟩,⟨Z2648,Z6346,Z2648,Z2648⟩⟩,⟨⟨Z497,Z3735,Z7468,Z497⟩,⟨(R u96 Z1238 96),Z5208,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),(R Z5788 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2807,(R (R Z6508 u25 25) u89 89),Z2807,Z2807⟩⟩,⟨⟨Z671,Z4746,(R Z7675 u122 122),Z671⟩,⟨Z1507,Z5313,Z1507,Z1507⟩,⟨(R u48 Z2255 48),Z6026,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3067,(R Z6692 u122 122),Z3067,Z3067⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4878,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1653 96),(R Z5453 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6168,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6958,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z309,Z3525,Z7279,Z309⟩,⟨Z1143,Z5083,Z1143,Z1143⟩,⟨(R u98 Z1968 98),Z5660,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2674,Z6398,Z2674,Z2674⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3810,(R (R Z7516 u25 25) u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1357 u89 89) u122 122),Z5233,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z5852 u127 127),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2861,Z6576,Z2861,Z2861⟩⟩,⟨⟨Z719,Z4769,(R (R Z7708 u25 25) u89 89),Z719⟩,⟨(R u32 Z1533 32),Z5357,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2310,(R (R Z6060 u25 25) u89 89),Z2310,Z2310⟩,⟨(R u57 Z3112 57),Z6744,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z990,Z4923,Z990,Z990⟩,⟨Z1770,Z5482,Z1770,Z1770⟩,⟨(R u48 Z2458 48),Z6226,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3337,Z7016,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3357,Z7046,(R u1 Z38 1)⟩,⟨Z1005,Z4931,Z1005,Z1005⟩,⟨Z1796,Z5491,Z1796,Z1796⟩,⟨(R u48 Z2466 48),Z6242,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u67 Z331 67),Z3540,Z7313,(R u67 Z331 67)⟩,⟨Z1148,Z5097,Z1148,Z1148⟩,⟨Z1981,(R Z5671 u127 127),Z1981,Z1981⟩,⟨Z2679,(R (R Z6408 u25 25) u89 89),Z2679,Z2679⟩⟩,⟨⟨(R u67 Z546 67),Z3821,(R (R Z7521 u25 25) u89 89),(R u67 Z546 67)⟩,⟨Z1370,Z5241,Z1370,Z1370⟩,⟨Z2159,Z5863,Z2159,Z2159⟩,⟨Z2869,(R Z6590 u122 122),Z2869,Z2869⟩⟩,⟨⟨Z735,Z4775,(R (R Z7713 u25 25) u89 89),Z735⟩,⟨(R u96 Z1548 96),Z5368,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,Z6074,Z2318,Z2318⟩,⟨(R u57 Z3124 57),Z6757,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨Z152,Z3424,(R (R Z7124 u25 25) u89 89),Z152⟩,⟨Z1039,Z4974,Z1039,Z1039⟩,⟨Z1843,Z5526,Z1843,Z1843⟩,⟨(R u112 Z2485 112),Z6278,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z360,Z3642,(R (R Z7352 u25 25) u89 89),Z360⟩,⟨Z1181,Z5143,Z1181,Z1181⟩,⟨Z2015,(R Z5707 u127 127),Z2015,Z2015⟩,⟨Z2750,Z6448,Z2750,Z2750⟩⟩,⟨⟨Z590,Z3860,Z7597,Z590⟩,⟨(R u32 Z1420 32),Z5265,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2206,Z5958,Z2206,Z2206⟩,⟨(R u57 Z2950 57),Z6626,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z763,Z4804,(R (R Z7729 u25 25) u89 89),Z763⟩,⟨(R u32 Z1582 32),Z5408,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,Z6112,Z2342,Z2342⟩,⟨Z3181,Z6823,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z184,Z3455,(R Z7185 u122 122),Z184⟩,⟨(R (R Z1094 u69 69) u81 81),(R Z5035 u127 127),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5559,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2612 113),Z6316,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z404,Z3675,Z7427,Z404⟩,⟨(R u32 Z1210 32),Z5185,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),(R Z5749 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2780,Z6486,Z2780,Z2780⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3883,(R (R Z7641 u25 25) u89 89),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5298,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,Z6002,Z2236,Z2236⟩,⟨Z3034,Z6666,Z3034,Z3034⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4846,Z7821,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),Z5433,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z6146,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3233,(R Z6871 u122 122),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z287,Z3501,(R (R Z7240 u25 25) u89 89),Z287⟩,⟨Z1128,Z5065,Z1128,Z1128⟩,⟨(R u98 Z1951 98),(R Z5585 u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2659,(R (R Z6358 u25 25) u89 89),Z2659,Z2659⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3759,(R Z7486 u122 122),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1247 96),Z5216,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),Z5824,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2820,(R (R Z6518 u25 25) u89 89),Z2820,Z2820⟩⟩,⟨⟨Z680,Z4755,(R (R Z7697 u25 25) u89 89),Z680⟩,⟨(R Z1515 u89 89),Z5329,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2273 112),Z6036,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3087,(R Z6702 u122 122),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4900 u127 127),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1658 96),Z5459,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z6178,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3321,(R (R Z6971 u25 25) u89 89),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3380,(R (R Z7071 u25 25) u89 89),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1017,Z4939,Z1017,Z1017⟩,⟨(R u67 Z1800 67),Z5497,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2473 112),(R (R Z6250 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z335,Z3589,Z7323,Z335⟩,⟨Z1159,Z5106,Z1159,Z1159⟩,⟨Z1992,Z5684,Z1992,Z1992⟩,⟨(R u113 Z2713 113),Z6420,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u67 Z556 67),Z3826,(R (R Z7567 u25 25) u89 89),(R u67 Z556 67)⟩,⟨(R Z1383 u25 25),Z5250,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u98 Z2167 98),Z5869,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2888,Z6598,Z2888,Z2888⟩⟩,⟨⟨Z739,Z4780,(R (R Z7717 u25 25) u89 89),Z739⟩,⟨(R u96 Z1558 96),Z5374,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,Z6086,Z2328,Z2328⟩,⟨(R (R Z3152 u121 121) u127 127),Z6773,(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨Z158,Z3432,(R Z7142 u122 122),Z158⟩,⟨(R (R Z1064 u17 17) u53 53),Z4992,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u98 Z1847 98),Z5533,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2511 113),Z6286,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z374,Z3651,Z7378,Z374⟩,⟨Z1188,(R Z5147 u127 127),Z1188,Z1188⟩,⟨Z2019,Z5720,Z2019,Z2019⟩,⟨(R (R Z2757 u50 50) u53 53),Z6458,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z606,Z3864,Z7613,Z606⟩,⟨(R u32 Z1430 32),Z5271,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2214,Z5964,Z2214,Z2214⟩,⟨Z2959,Z6636,Z2959,Z2959⟩⟩,⟨⟨Z772,Z4809,Z7787,Z772⟩,⟨(R u96 Z1603 96),(R Z5414 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,Z6120,Z2348,Z2348⟩,⟨Z3194,(R (R Z6832 u25 25) u89 89),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3462,Z7209,(R Z193 u66 66)⟩,⟨Z1102,Z5047,Z1102,Z1102⟩,⟨Z1911,Z5563,Z1911,Z1911⟩,⟨(R u113 Z2616 113),Z6328,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z472,Z3703,(R (R Z7438 u25 25) u89 89),Z472⟩,⟨(R u32 Z1218 32),Z5193,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),(R Z5767 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2784,(R (R Z6498 u25 25) u89 89),Z2784,Z2784⟩⟩,⟨⟨Z654,Z4733,Z7662,Z654⟩,⟨Z1486,Z5303,Z1486,Z1486⟩,⟨Z2242,Z6012,Z2242,Z2242⟩,⟨(R (R Z3047 u121 121) u127 127),Z6674,(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4860,Z7828,(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5437,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z6154,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,(R (R Z6906 u25 25) u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3510,(R (R Z7244 u25 25) u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨Z1134,Z5069,Z1134,Z1134⟩,⟨(R u98 Z1956 98),Z5603,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2666,Z6378,Z2666,Z2666⟩⟩,⟨⟨Z512,Z3763,Z7494,Z512⟩,⟨Z1327,Z5223,Z1327,Z1327⟩,⟨Z2084,(R Z5831 u127 127),Z2084,Z2084⟩,⟨(R Z2835 u127 127),(R (R Z6526 u25 25) u89 89),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z697,Z4759,(R (R Z7701 u25 25) u89 89),Z697⟩,⟨Z1519,Z5336,Z1519,Z1519⟩,⟨(R u112 Z2280 112),Z6046,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3103,Z6710,Z3103,Z3103⟩⟩,⟨⟨(R u67 Z968 67),Z4909,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u98 Z1755 98),(R Z5463 u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u112 Z2429 112),(R (R Z6190 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3325,(R (R Z6985 u25 25) u89 89),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3392,Z7111,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1027,Z4947,Z1027,Z1027⟩,⟨(R u67 Z1810 67),Z5504,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u112 Z2477 112),Z6264,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u67 Z345 67),Z3613,Z7342,(R u67 Z345 67)⟩,⟨Z1163,Z5122,Z1163,Z1163⟩,⟨Z1997,Z5694,Z1997,Z1997⟩,⟨(R u113 Z2720 113),Z6430,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z565,Z3830,(R (R Z7580 u25 25) u89 89),Z565⟩,⟨(R Z1407 u89 89),Z5255,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u98 Z2180 98),Z5879,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u57 (R u49 Z2895 49) 57),Z6606,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z743,Z4790,(R (R Z7721 u25 25) u89 89),Z743⟩,⟨(R u32 Z1573 32),(R Z5381 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,Z6094,Z2333,Z2333⟩,⟨(R Z3156 u121 121),(R (R Z6795 u25 25) u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3437,Z7153,(R Z164 u3 3)⟩,⟨Z1070,Z4999,Z1070,Z1070⟩,⟨(R u98 Z1858 98),Z5539,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2552 113),Z6294,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z379,Z3658,Z7399,Z379⟩,⟨Z1195,Z5157,Z1195,Z1195⟩,⟨Z2024,(R Z5731 u127 127),Z2024,Z2024⟩,⟨Z2768,Z6466,Z2768,Z2768⟩⟩,⟨⟨Z616,Z3874,(R Z7631 u122 122),Z616⟩,⟨(R u96 Z1444 96),Z5279,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z5978,Z2226,Z2226⟩,⟨(R u57 Z3000 57),Z6646,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z777,Z4816,Z7803,Z777⟩,⟨(R u32 Z1627 32),Z5418,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),(R (R Z6126 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3207 u122 122),(R (R (R Z6836 u25 25) u89 89) u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨Z262,Z3467,(R (R Z7216 u25 25) u89 89),Z262⟩,⟨Z1114,Z5057,Z1114,Z1114⟩,⟨(R (R Z1922 u69 69) u97 97),Z5574,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2645,(R Z6338 u122 122),Z2645,Z2645⟩⟩,⟨⟨(R Z481 u9 9),Z3716,(R (R Z7442 u25 25) u89 89),(R Z481 u9 9)⟩,⟨(R u96 Z1232 96),Z5200,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),Z5784,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2795,(R (R Z6503 u25 25) u89 89),Z2795,Z2795⟩⟩,⟨⟨(R Z668 u69 69),Z4742,(R Z7670 u122 122),(R Z668 u69 69)⟩,⟨Z1501,Z5308,Z1501,Z1501⟩,⟨(R u48 Z2249 48),(R Z6020 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3051 u121 121) u127 127),Z6684,(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩⟩,⟨⟨Z927,Z4870,Z927,Z927⟩,⟨(R u96 Z1650 96),Z5441,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,Z6162,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6927,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3519,Z7273,(R Z299 u66 66)⟩,⟨Z1140,Z5075,Z1140,Z1140⟩,⟨(R u98 Z1962 98),Z5657,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2671,(R Z6392 u122 122),Z2671,Z2671⟩⟩,⟨⟨Z531,Z3795,(R (R Z7513 u25 25) u89 89),Z531⟩,⟨(R Z1354 u89 89),Z5229,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z5836 u127 127),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z2839 u127 127),Z6570,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z706,Z4765,(R (R Z7705 u25 25) u89 89),Z706⟩,⟨(R u32 Z1530 32),Z5352,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z6054,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3108,(R (R Z6737 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u67 Z981 67),Z4916,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5469,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u112 Z2436 112),Z6212,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3331,(R (R (R Z6989 u25 25) u89 89) u122 122),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3397,(R (R Z7120 u25 25) u89 89),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1031,Z4959,Z1031,Z1031⟩,⟨Z1825,(R Z5508 u127 127),Z1825,Z1825⟩,⟨(R u112 Z2481 112),Z6270,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z354,Z3617,(R (R Z7347 u25 25) u89 89),Z354⟩,⟨Z1173,(R Z5137 u127 127),Z1173,Z1173⟩,⟨Z2007,(R Z5701 u127 127),Z2007,Z2007⟩,⟨Z2731,(R Z6438 u122 122),Z2731,Z2731⟩⟩,⟨⟨Z581,Z3839,(R (R Z7584 u25 25) u89 89),Z581⟩,⟨Z1411,Z5260,Z1411,Z1411⟩,⟨Z2199,(R Z5943 u122 122),Z2199,Z2199⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z6618 u122 122),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z748,Z4800,(R (R Z7725 u25 25) u89 89),Z748⟩,⟨(R u32 Z1577 32),(R Z5396 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,Z6104,Z2338,Z2338⟩,⟨Z3167,Z6809,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3446,Z7168,(R u67 Z174 67)⟩,⟨(R (R Z1089 u69 69) u81 81),Z5016,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1871,Z5547,Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z6304,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z391,Z3665,Z7406,Z391⟩,⟨Z1199,Z5173,Z1199,Z1199⟩,⟨Z2028,Z5745,Z2028,Z2028⟩,⟨Z2773,Z6478,Z2773,Z2773⟩⟩,⟨⟨Z622,Z3879,(R (R Z7637 u25 25) u89 89),Z622⟩,⟨(R u96 Z1451 96),Z5288,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2230,(R (R Z5986 u25 25) u89 89),Z2230,Z2230⟩,⟨(R u57 Z3011 57),Z6656,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4836,(R Z7815 u122 122),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z5429,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),Z6136,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3223,Z6863,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3495,Z7231,(R Z268 u5 5)⟩,⟨Z1122,Z5061,Z1122,Z1122⟩,⟨Z1934,(R Z5580 u127 127),Z1934,Z1934⟩,⟨(R (R Z2649 u50 50) u51 51),Z6348,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z498,Z3739,Z7469,Z498⟩,⟨(R u96 Z1241 96),Z5209,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),Z5792,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6510 u25 25) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z676,Z4751,Z7681,Z676⟩,⟨Z1508,Z5314,Z1508,Z1508⟩,⟨(R u48 Z2259 48),Z6028,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3075,Z6694,Z3075,Z3075⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4879,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1654 96),Z5454,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z6170,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3317,(R (R Z6960 u25 25) u89 89),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z310,Z3528,Z7281,Z310⟩,⟨Z1144,Z5089,Z1144,Z1144⟩,⟨(R u98 Z1969 98),Z5664,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2675,Z6400,Z2675,Z2675⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3813,(R (R Z7517 u25 25) u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1358 u89 89) u122 122),(R Z5234 u127 127),(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5857,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2864,Z6580,Z2864,Z2864⟩⟩,⟨⟨Z720,Z4770,(R (R (R Z7709 u25 25) u89 89) u122 122),Z720⟩,⟨(R u32 Z1534 32),Z5359,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z6066,Z2313,Z2313⟩,⟨Z3115,Z6746,Z3115,Z3115⟩⟩,⟨⟨Z991,Z4924,Z991,Z991⟩,⟨(R (R Z1787 u3 3) u33 33),Z5483,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2461 48),Z6228,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3339,(R Z7019 u122 122),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42638 ok42638)
