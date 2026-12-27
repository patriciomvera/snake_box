import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s12363 : Store4 := (node (node (node (node (node (lf 1122313) (lf 13826064583) (lf 2105593) (lf 134149546344456)) (node (lf 116560313417877) (lf 1744981) (lf 3457393) (lf 111063828348996)) (node (lf 1319057) (lf 14832803997) (lf 102265185058846) (lf 1319057)) (node (lf 137451705696443) (lf 139104933028021) (lf 139651802185806) (lf 137451705696443))) (node (node (lf 95118293082253) (lf 13826097355) (lf 3359007) (lf 9932423188)) (node (lf 2080612379) (lf 14967038151) (lf 3506559) (lf 2080612379)) (node (lf 25841409253391) (lf 14967038111) (lf 109962840309806) (lf 25841409253391)) (node (lf 12685058205) (lf 139654621749462) (lf 139654620758136) (lf 12685058205))) (node (node (lf 113810124972175) (lf 1695823) (lf 3547567) (lf 13556596758)) (node (lf 119859250954395) (lf 14564368537) (lf 138548129792016) (lf 119859250954395)) (node (lf 134153036562613) (lf 194621209395302) (lf 138550545711156) (lf 134153036562613)) (node (lf 12819292319) (lf 69827243696187) (lf 7822338320538517733428) (lf 12819292319))) (node (node (lf 7674638256168252850316) (lf 5436465225) (lf 3440975) (lf 13556596772)) (node (lf 86441664369572614550798358) (lf 14698504347) (lf 138548666662936) (lf 86441664369572614550798358)) (node (lf 12416639157) (lf 2080974) (lf 117660227125306) (lf 12416639157)) (node (lf 1515681) (lf 9445872513900345000124) (lf 10804871206) (lf 1515681)))) (node (node (node (lf 40134926082057) (lf 48933166964805) (lf 3482023) (lf 135249326424076)) (node (lf 47832447000599) (lf 14564368533) (lf 3252619) (lf 135253218738246)) (node (lf 1324114369164148775) (lf 8523604059) (lf 139648580960286) (lf 1324114369164148775)) (node (lf 4094124085) (lf 138555110105268) (lf 139652204838996) (lf 4094124085))) (node (node (lf 94568470151309) (lf 42336231399437) (lf 3211559) (lf 134150351650836)) (node (lf 50031738724379) (lf 5973401685) (lf 86871082516496) (lf 50031738724379)) (node (lf 7583703057) (lf 9371950412022486253726) (lf 117659421818926) (lf 7583703057)) (node (lf 16980091037) (lf 2039929) (lf 7526983229984559317008) (lf 16980091037))) (node (node (lf 113261375783055) (lf 14027448523) (lf 3211591) (lf 1107996566926999574)) (node (lf 85837127663781805736280076) (lf 9150562459341049888920) (lf 92369177608216) (lf 85837127663781805736280076)) (node (lf 65424767508519) (lf 2031816) (lf 112162400469046) (lf 65424767508519)) (node (lf 17114325151) (lf 140204713140443) (lf 10805673996) (lf 17114325151))) (node (node (lf 1220629) (lf 7583965201) (lf 3375457) (lf 13153894438)) (node (lf 122608365592731) (lf 6241869901) (lf 100066027552796) (lf 122608365592731)) (node (lf 12416622745) (lf 202318730371152) (lf 138550948364346) (lf 12416622745)) (node (lf 46734412161093) (lf 14093889002893308837950) (lf 1318954) (lf 46734412161093)))) (node (node (node (lf 109961364504713) (lf 114912455598217) (lf 3457297) (lf 9529638926)) (node (lf 47832447049751) (lf 16443416725) (lf 3219847) (lf 135256305746036)) (node (lf 11879653513) (lf 8523604047) (lf 109962706092076) (lf 11879653513)) (node (lf 8389107765) (lf 69827109511255) (lf 138552827412566) (lf 8389107765))) (node (node (lf 918828892453732493) (lf 14832738507) (lf 3244331) (lf 9224470996535902896148)) (node (lf 6107389979) (lf 5973385241) (lf 100065222246416) (lf 6107389979)) (node (lf 11879686313) (lf 1810649) (lf 102266661453876) (lf 11879686313)) (node (lf 4228309023) (lf 16712130745) (lf 6346391615862070296604) (lf 4228309023))) (node (node (lf 82209907429036952849055752) (lf 113813078204559) (lf 3424585) (lf 107762474844186)) (node (lf 103914386186381) (lf 14832853195) (lf 100065759117336) (lf 103914386186381)) (node (lf 16510288055) (lf 8255266891) (lf 119858981978166) (lf 16510288055)) (node (lf 1564849) (lf 139654890217690) (lf 1318934) (lf 1564849))) (node (node (lf 46732801187861) (lf 14027432137) (lf 3514795) (lf 16509747238)) (node (lf 999903581619609742) (lf 6241755165) (lf 113260167282716) (lf 999903581619609742)) (node (lf 16711622809) (lf 8255365235) (lf 139651399532616) (lf 16711622809)) (node (lf 117111747322053) (lf 140204578693311) (lf 13557309514) (lf 117111747322053)))) (node (node (node (lf 24740957921293) (lf 1486246156383649867) (lf 3391773) (lf 135249460641806)) (node (lf 972865490711117960) (lf 65426780905495) (lf 3506557) (lf 972865490711117960)) (node (lf 1417261) (lf 17114587355) (lf 136350985551916) (lf 1417261)) (node (lf 12685107373) (lf 69826975031351) (lf 16643981424) (lf 12685107373))) (node (node (lf 43433863553039) (lf 14027432077) (lf 3506491) (lf 135247849373718)) (node (lf 120409073901723) (lf 16711885015) (lf 113259361976336) (lf 120409073901723)) (node (lf 64324987297813) (lf 1777825) (lf 116560312827956) (lf 64324987297813)) (node (lf 12819325103) (lf 2056315) (lf 8043618171436002656284) (lf 12819325103))) (node (node (lf 114910844559503) (lf 14966972559) (lf 3293515) (lf 135250265948186)) (node (lf 8117414157133615890572) (lf 16846151899) (lf 116558433779736) (lf 8117414157133615890572)) (node (lf 3825655833) (lf 2064588) (lf 109963645616186) (lf 3825655833)) (node (lf 1548465) (lf 114852675792889672658288700) (lf 17247289380) (lf 1548465))) (node (node (lf 117110136348821) (lf 14698602709) (lf 3260771) (lf 16375513130)) (node (lf 270353) (lf 16980353243) (lf 139648446742556) (lf 270353)) (node (lf 11585104751533025091610) (lf 66528305913909) (lf 117661569302606) (lf 11585104751533025091610)) (node (lf 47834058006599) (lf 1056889) (lf 76974940848136) (lf 47834058006599))))) (node (node (node (node (lf 22541666230281) (lf 14362935495) (lf 3318163) (lf 135249057988616)) (node (lf 2080579607) (lf 64327135043605) (lf 3482023) (lf 135253084520516)) (node (lf 29140078370853) (lf 16980353181) (lf 113260301500446) (lf 29140078370853)) (node (lf 137451571470490) (lf 136905641074869) (lf 117661971955796) (lf 137451571470490))) (node (node (lf 112710479126669) (lf 14631403723) (lf 3440927) (lf 9932455956)) (node (lf 32437673631771) (lf 16577650887) (lf 3539327) (lf 32437673631771)) (node (lf 11879702671) (lf 17114587343) (lf 112161863598126) (lf 11879702671)) (node (lf 16980091061) (lf 139654621749430) (lf 7526956208386795044880) (lf 16980091061))) (node (node (lf 113811198713999) (lf 43435743043599) (lf 3178821) (lf 16375513110)) (node (lf 119859250970779) (lf 16711885001) (lf 139647641436176) (lf 119859250970779)) (node (lf 1098981675520925844) (lf 7986798663) (lf 139650057355316) (lf 1098981675520925844)) (node (lf 17114325175) (lf 69827243499579) (lf 88519813185544) (lf 17114325175))) (node (node (lf 188437) (lf 5436448841) (lf 3457359) (lf 16509747236)) (node (lf 86441664369572614550798350) (lf 16846119067) (lf 94568469331996) (lf 86441664369572614550798350)) (node (lf 12416639145) (lf 2080942) (lf 119859250413626) (lf 12416639145)) (node (lf 1450145) (lf 69827243728991) (lf 17247322150) (lf 1450145)))) (node (node (node (lf 92919001391241) (lf 40136939708425) (lf 3514795) (lf 9076680866765797359628)) (node (lf 3691241495) (lf 14832804037) (lf 3424633) (lf 137452242026566)) (node (lf 1324114369164197927) (lf 6376054863) (lf 98967321215016) (lf 1324114369164197927)) (node (lf 4094124077) (lf 136355885252788) (lf 119861129461846) (lf 4094124077))) (node (node (lf 112160656195725) (lf 12249052440094493409292) (lf 3309863) (lf 135249863294996)) (node (lf 3959676955) (lf 5973401673) (lf 94567664025616) (lf 3959676955)) (node (lf 11879702701) (lf 106390194915959185433296928) (lf 136351119769646) (lf 11879702701)) (node (lf 4228341815) (lf 113643749955258445950812216) (lf 7526974227183351070744) (lf 4228341815))) (node (node (lf 113261375897743) (lf 14027448519) (lf 3227975) (lf 10335059994)) (node (lf 85837127663781805736230924) (lf 1794139) (lf 94568200896536) (lf 85837127663781805736230924)) (node (lf 65425170161703) (lf 2031784) (lf 113261912113206) (lf 65425170161703)) (node (lf 96718788214909369626001440) (lf 140204713140411) (lf 9396297740) (lf 96718788214909369626001440))) (node (node (lf 29139004497941) (lf 14027448525) (lf 3408225) (lf 13288128550)) (node (lf 999887088878043278) (lf 6241820749) (lf 102265050841116) (lf 999887088878043278)) (node (lf 16711622837) (lf 1657395039200477232) (lf 139650460008506) (lf 16711622837)) (node (lf 178125984563269) (lf 17114816759) (lf 108862456250410) (lf 178125984563269)))) (node (node (node (lf 109962438246537) (lf 13490495625) (lf 3490065) (lf 84671925010446)) (node (lf 84628054252200188107210772) (lf 9003002018649834291348) (lf 3277179) (lf 137455463252086)) (node (lf 101166882300040) (lf 8523603999) (lf 112161729380396) (lf 101166882300040)) (node (lf 4094009373) (lf 69827109511223) (lf 139652339056726) (lf 4094009373))) (node (node (lf 1171471) (lf 13758980237) (lf 3309867) (lf 10334978070)) (node (lf 102815008792731) (lf 8120901657) (lf 102264245534736) (lf 102815008792731)) (node (lf 11879686289) (lf 1810641) (lf 109963242962996) (lf 11879686289)) (node (lf 8523341879) (lf 16712114393) (lf 6862900449926877265948) (lf 8523341879))) (node (node (lf 79724190736521) (lf 13893197967) (lf 3162443) (lf 108861986488346)) (node (lf 8117288054694580748428) (lf 16846135515) (lf 102264782405656) (lf 8117288054694580748428)) (node (lf 16510337207) (lf 8255266859) (lf 136351656640566) (lf 16510337207)) (node (lf 1564833) (lf 139654890217658) (lf 10805788698) (lf 1564833))) (node (node (lf 99516339658901) (lf 14027432081) (lf 3539297) (lf 13153894442)) (node (lf 270367) (lf 8389369885) (lf 116558702215196) (lf 270367)) (node (lf 1531963) (lf 2007157) (lf 117661435084876) (lf 1531963)) (node (lf 13691846853) (lf 9445881521099733975230) (lf 16375881844) (lf 13691846853)))) (node (node (node (lf 42333143965709) (lf 1486246157188956235) (lf 3440925) (lf 9932292116)) (node (lf 972878685320454292) (lf 12617996333166656798742) (lf 3359103) (lf 972878685320454292)) (node (lf 24741897609229) (lf 14967070879) (lf 139649520484396) (lf 24741897609229)) (node (lf 12685107357) (lf 140204444672215) (lf 16912449648) (lf 12685107357))) (node (node (lf 43433863667727) (lf 13758931085) (lf 3473729) (lf 344086)) (node (lf 102265185861787) (lf 14564384921) (lf 116557896908816) (lf 102265185861787)) (node (lf 11363716799950966136852) (lf 1712289) (lf 117659824472116) (lf 11363716799950966136852)) (node (lf 12819325087) (lf 69827377979451) (lf 7822338307344378200092) (lf 12819325087))) (node (node (lf 114908697043081) (lf 8191291231262545068174) (lf 3342667) (lf 137449289236506)) (node (lf 1302559) (lf 14967070875) (lf 117657945423896) (lf 1302559)) (node (lf 3825639449) (lf 2064556) (lf 112162668904506) (lf 3825639449)) (node (lf 1548449) (lf 14020102025498824769596) (lf 10804871204) (lf 1548449))) (node (node (lf 98966516727957) (lf 1753300) (lf 3309923) (lf 16509747242)) (node (lf 1319071) (lf 14832853149) (lf 95668115193886) (lf 1319071)) (node (lf 138001394393243) (lf 68727329169461) (lf 119860592590926) (lf 138001394393243)) (node (lf 1468229558850879559) (lf 1056881) (lf 81372987424776) (lf 1468229558850879559))))) (node (node (node (node (lf 40133852274697) (lf 14362984647) (lf 3350935) (lf 81373255860236)) (node (lf 30238650343447) (lf 14564368581) (lf 3506545) (lf 111063962566726)) (node (lf 160531650773029) (lf 1826911) (lf 117658348077086) (lf 160531650773029)) (node (lf 137451705688218) (lf 139104664330421) (lf 136353669906516) (lf 137451705688218))) (node (node (lf 112711552868493) (lf 14631420107) (lf 3490079) (lf 108861583835156)) (node (lf 50029859676187) (lf 1108007568621101254) (lf 83572547584016) (lf 50029859676187)) (node (lf 104465417232526) (lf 14966972575) (lf 113261375242286) (lf 104465417232526)) (node (lf 12684992669) (lf 136356019486902) (lf 5829873768000938803216) (lf 12684992669))) (node (node (lf 95668115996815) (lf 12322848423588720623630) (lf 3293509) (lf 16509747222)) (node (lf 85837127537679366701088780) (lf 14564270233) (lf 85772107743256) (lf 85837127537679366701088780)) (node (lf 134152768102548) (lf 7986798631) (lf 102266795671606) (lf 134152768102548)) (node (lf 12819226783) (lf 67627683373115) (lf 909815644542287880) (lf 12819226783))) (node (node (lf 221205) (lf 5436448785) (lf 3424599) (lf 16778215460)) (node (lf 86441664369572614550765582) (lf 138003407790235) (lf 95667980976156) (lf 86441664369572614550765582)) (node (lf 12416639129) (lf 1687726) (lf 12483166266) (lf 12416639129)) (node (lf 2105521) (lf 115457138711704186634616894) (lf 141300398063654) (lf 2105521)))) (node (node (node (lf 110512261243017) (lf 12101460473106039095304) (lf 3547567) (lf 9224254819355742208012)) (node (lf 5838725143) (lf 16443416773) (lf 3449251) (lf 134153975529546)) (node (lf 1384489) (lf 8523604055) (lf 98967589650476) (lf 1384489)) (node (lf 8389107771) (lf 138554908508340) (lf 14362214486) (lf 8389107771))) (node (node (lf 112161729937549) (lf 14027432139) (lf 3326247) (lf 9002893894868871446548)) (node (lf 6107160603) (lf 5973385289) (lf 95667175669776) (lf 6107160603)) (node (lf 11879702697) (lf 1827033) (lf 138550143057966) (lf 11879702697)) (node (lf 4228341791) (lf 13872528070710259286072) (lf 7527046284777389129752) (lf 4228341791))) (node (node (lf 82209907429036952849072140) (lf 114912858267791) (lf 3293511) (lf 10335076378)) (node (lf 86322065875085) (lf 67626206978123) (lf 95667712540696) (lf 86322065875085)) (node (lf 65424633159703) (lf 1638568) (lf 116560447045686) (lf 65424633159703)) (node (lf 1564861) (lf 139105067032763) (lf 88520215789582) (lf 1564861))) (node (node (lf 46731190542357) (lf 14027448521) (lf 3440993) (lf 13556596774)) (node (lf 999903581619609754) (lf 8389369941) (lf 109961632350236) (lf 999903581619609754)) (node (lf 12416524441) (lf 1657395039200477232) (lf 117661166649416) (lf 12416524441)) (node (lf 178126521434181) (lf 17114816735) (lf 13154656324) (lf 178126521434181)))) (node (node (node (lf 109962438312073) (lf 14027399305) (lf 3408153) (lf 9529769998)) (node (lf 84628054252200188107194376) (lf 1761367) (lf 3416479) (lf 84628054252200188107194376)) (node (lf 1342130966160048171) (lf 14967070935) (lf 116559775957036) (lf 1342130966160048171)) (node (lf 8389107741) (lf 66528440148023) (lf 14630649946) (lf 8389107741))) (node (node (lf 25840603766799) (lf 14027432133) (lf 3326251) (lf 294934)) (node (lf 120407194837147) (lf 14564384981) (lf 109960827043856) (lf 120407194837147)) (node (lf 11879653521) (lf 1810593) (lf 112162266251316) (lf 11879653521)) (node (lf 8523341855) (lf 16712114361) (lf 7526983236581629083676) (lf 8523341855))) (node (node (lf 114908697059469) (lf 14966972615) (lf 3195211) (lf 111061009776666)) (node (lf 8117414157133615939732) (lf 138003542139083) (lf 109961363914776) (lf 8117414157133615939732)) (node (lf 3825655861) (lf 7181262891) (lf 138550679928886) (lf 3825655861)) (node (lf 2105535) (lf 138555311210682) (lf 10335821850) (lf 2105535))) (node (node (lf 117108525703317) (lf 14027399313) (lf 3162467) (lf 13288128554)) (node (lf 270365) (lf 14832853205) (lf 117658213859356) (lf 270365)) (node (lf 67624059232299) (lf 68727597867093) (lf 13691125836) (lf 67624059232299)) (node (lf 14228717765) (lf 1056895) (lf 16778535034) (lf 14228717765)))) (node (node (node (lf 42334217707533) (lf 1486246157188972619) (lf 3473693) (lf 84672327663636)) (node (lf 972878685320454280) (lf 14564384967) (lf 3383707) (lf 972878685320454280)) (node (lf 103365905588364) (lf 14967038159) (lf 100067235512366) (lf 103365905588364)) (node (lf 16980091067) (lf 136905775308983) (lf 17046683760) (lf 16980091067))) (node (node (lf 1216014783430656015) (lf 14832738445) (lf 3506497) (lf 13153894422)) (node (lf 119857371906203) (lf 14564368585) (lf 117657408552976) (lf 119857371906203)) (node (lf 93091568025198314593222676) (lf 9445732885817342951584) (lf 119858847760436) (lf 93091568025198314593222676)) (node (lf 17114325179) (lf 68727732068443) (lf 7527046288075924013086) (lf 17114325179))) (node (node (lf 114910844559497) (lf 1712209) (lf 3457357) (lf 344100)) (node (lf 17044242358287) (lf 122610245001371) (lf 10201464856) (lf 17044242358287)) (node (lf 8120639541) (lf 1671340) (lf 113262180548666) (lf 8120639541)) (node (lf 2105533) (lf 16980599029) (lf 141300532297764) (lf 2105533))) (node (node (lf 116558702772373) (lf 1786068) (lf 3285391) (lf 16778215466)) (node (lf 1319069) (lf 14832804045) (lf 98966650126366) (lf 1319069)) (node (lf 138001528610971) (lf 13724936101522781667380) (lf 13825343566) (lf 138001528610971)) (node (lf 1468229559387750471) (lf 2105599) (lf 9127100424) (lf 1468229559387750471))))) (node (node (node (node (lf 40134926016521) (lf 1646665) (lf 3449251) (lf 882782497342275596)) (node (lf 47830836387863) (lf 16443449557) (lf 3178869) (lf 134153707094086)) (node (lf 1324114368627277863) (lf 6376087631) (lf 119857371365406) (lf 1324114368627277863)) (node (lf 1548349) (lf 138555110105300) (lf 138552693194836) (lf 1548349))) (node (node (lf 112711552966797) (lf 1679437) (lf 3309861) (lf 111060607123476)) (node (lf 6107144219) (lf 1777753) (lf 85771570872336) (lf 6107144219)) (node (lf 3288702993) (lf 17114587295) (lf 116559910174766) (lf 3288702993)) (node (lf 16980091053) (lf 139654554370230) (lf 6346391609265000529936) (lf 16980091053))) (node (node (lf 113260302041231) (lf 12322848423588720590862) (lf 3162439) (lf 16778215446)) (node (lf 85837127663781805736280084) (lf 16711884953) (lf 86871619387416) (lf 85837127663781805736280084)) (node (lf 134153036538004) (lf 6912794663) (lf 109963377180726) (lf 134153036538004)) (node (lf 17114325167) (lf 114248139091603013227069498) (lf 76974471168012) (lf 17114325167))) (node (node (lf 221207) (lf 5436416017) (lf 3318163) (lf 344102)) (node (lf 122606218076303) (lf 9224371956933029609626) (lf 98966515908636) (lf 122606218076303)) (node (lf 12416622761) (lf 17047339182) (lf 136351925076026) (lf 12416622761)) (node (lf 9445588753034933305504) (lf 14093889002893577273406) (lf 111061479538726) (lf 9445588753034933305504)))) (node (node (node (lf 92369178460297) (lf 14027399367) (lf 3211535) (lf 9076897039547911536652)) (node (lf 5838921751) (lf 14295802005) (lf 3187075) (lf 135253487173706)) (node (lf 22542605918217) (lf 6376054815) (lf 100067101294636) (lf 22542605918217)) (node (lf 4094074909) (lf 2023543) (lf 136353804124246) (lf 4094074909))) (node (node (lf 112161730035853) (lf 114912724082829) (lf 3195179) (lf 9076897043945958047764)) (node (lf 50031738740763) (lf 8120901717) (lf 98965710602256) (lf 50031738740763)) (node (lf 11879702673) (lf 1827025) (lf 100067638165556) (lf 11879702673)) (node (lf 4228309039) (lf 16712130805) (lf 7822338305145354944536) (lf 4228309039))) (node (node (lf 82209907429036952849072136) (lf 14027448463) (lf 3342663) (lf 10335109146)) (node (lf 103914386186389) (lf 67626072629275) (lf 98966247473176) (lf 103914386186389)) (node (lf 12752191671) (lf 16644636840) (lf 117659958689846) (lf 12752191671)) (node (lf 1564857) (lf 140204578660539) (lf 10805739540) (lf 1564857))) (node (node (lf 46732801155093) (lf 14027448465) (lf 3473761) (lf 16375513126)) (node (lf 8191210140627843104910) (lf 6241820701) (lf 112160655638556) (lf 8191210140627843104910)) (node (lf 16711622825) (lf 8255348851) (lf 13422690376) (lf 16711622825)) (node (lf 178126521466949) (lf 17114816703) (lf 13556596769) (lf 178126521466949)))) (node (node (node (lf 1155085) (lf 50033081294923) (lf 3424537) (lf 9529802766)) (node (lf 119307280490633) (lf 48934106488855) (lf 3441021) (lf 119307280490633)) (node (lf 1342130966965370923) (lf 14967070927) (lf 117659287601196) (lf 1342130966965370923)) (node (lf 12685107381) (lf 65428660084791) (lf 139652607492186) (lf 12685107381))) (node (node (lf 43432789811215) (lf 114912724033677) (lf 3424565) (lf 311318)) (node (lf 120409073885339) (lf 14564384969) (lf 112159850332176) (lf 120409073885339)) (node (lf 1482805) (lf 1777873) (lf 113261777895476) (lf 1482805)) (node (lf 12819325111) (lf 9445854497302812229816) (lf 8043492070646436053020) (lf 12819325111))) (node (node (lf 114908697059465) (lf 13893165199) (lf 3244363) (lf 134150754304026)) (node (lf 8117414157133615939724) (lf 14967070923) (lf 113259898847256) (lf 8117414157133615939724)) (node (lf 3825655849) (lf 16980222125) (lf 139650191573046) (lf 3825655849)) (node (lf 1548473) (lf 139654822838458) (lf 10804838436) (lf 1548473))) (node (node (lf 117110136316053) (lf 941365585509941392) (lf 3228003) (lf 13556596778)) (node (lf 270361) (lf 14832853197) (lf 10469900316) (lf 270361)) (node (lf 67623924883483) (lf 68727597867061) (lf 139651667968076) (lf 67623924883483)) (node (lf 14228750533) (lf 1056893) (lf 1157533969039278148) (lf 14228750533)))) (node (node (node (lf 42334217805837) (lf 120410416455883) (lf 3490077) (lf 9932406804)) (node (lf 1269787) (lf 16577667287) (lf 3441023) (lf 1269787)) (node (lf 1433647) (lf 17114587351) (lf 102266258800686) (lf 1433647)) (node (lf 12685058221) (lf 140204310192311) (lf 138555109113976) (lf 12685058221))) (node (node (lf 96217938927759) (lf 8117504253868195217548) (lf 3522881) (lf 13288128534)) (node (lf 981886983952629915) (lf 16711885013) (lf 136349106503696) (lf 981886983952629915)) (node (lf 103366442524820) (lf 942183) (lf 136351522422836) (lf 103366442524820)) (node (lf 12819292335) (lf 69827243696219) (lf 8043618172535514284062) (lf 12819292335))) (node (node (lf 7674566190327676371080) (lf 5436465229) (lf 3359055) (lf 13288128548)) (node (lf 86440483642843358226989070) (lf 16846119115) (lf 136349643374616) (lf 86440483642843358226989070)) (node (lf 8120639513) (lf 17114456239) (lf 116560715481146) (lf 8120639513)) (node (lf 1515697) (lf 139105067245757) (lf 111061479538724) (lf 1515697))) (node (node (lf 116560313385109) (lf 1786070) (lf 3441009) (lf 108864805060676)) (node (lf 1319065) (lf 16980353237) (lf 100066161770526) (lf 1319065)) (node (lf 104466222637210) (lf 139104933028053) (lf 138552290541646) (lf 104466222637210)) (node (lf 1468229559387799623) (lf 2105597) (lf 9127149576) (lf 1468229559387799623))))))
set_option maxRecDepth 524288 in
private def p12363 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ae617a82fd044508761aa821c8927124c111422f849208bc110445f85be117c249c49304491ad615f827a87ff1024112436b81f20daa157c0f307fd032617880c8814f03e40534195832a0aba062c2f101890f6e1fb83da817f0acc05f46ad85e61ae210cc355043116fe0e086c88b73072436045b783921ad2221c171088516ce0de86ac888307440ef814e875b04ac09240bf82be0eb2053c18b024e1102050c0bf014202c405080bf014e02fc05080fb01fa02b42d940a181fa02842dc80bf01f616da050c0fb017e0284283c0a30a0d028605f80fb014216fa1b5c12904d20daa05fc0fb01fa02fc2e942a3854609fa233c39308cd0796146827c80a3079402846cd875e0d22365c1210295064e18981928b6f02ac2db42fb85f60352364c32101d91b1e101826d04091b160d3812b02391b0e111826b04491b0619383f2892709ac20e827f092609f235fc10101fa00aa35ec3eb06c11aee08080fb04a2011a082c10f020917ae2f5820b0b851ae60ca83d88213082c08446b7802a003c15b827503cd1ad619380f08d670af415a8202886f068c21b46b184a20882077c1c9064e03ba357c3770c851ab618c83cf07e5102618a84088d5705940a7430186020362354c2fd03cd1a9e18b831d04fd1a9618c83f28d3b0b7c13f4409856e102234cc1c1064203c22fbc1bb01e11796192832706cd17760988199030917660c080ba89370c840754493856a11ae18e81e688bf0b7c111445983760c6c05c80ec80870d840218362818b006c0624447863e070c1cf83f288870b1c04d442b86ca10860e38360883b0bdc17e827c83ab075424942d383aa0b4a0bdc1d502f510260ea844688030754215433d83aa11aa0f3c1d5067906160ea81e6830705dc30e4147830607340c24145828e075c0a243ff862606d424d43fd85c602f20fdc3d101720f4a0f2c409083907760bb811682130a640a68108820f0d1c0834193836a0f9a064c0f50326007c06441d583aa081c200834883ab077434c811f08020ffc1a5810d03aa108434e835b0482089c08c81e5020a17640fd85dc83cb17dc0fd85e482970d540a5821883ab1a641fe81e503aa049412b8360809b0db4209804c83db110c0f6440b88b210ca0eec3ff08be0ffc0f281dd08151a8e16082bb04f51a8617a82e68d3f081c1a64625850209ea24ec2e304fd125e0a68610892b0b8c1eb4493833e04ac0f344918582026a0a5c14b08b5123e125820f04011236103810d0209054e2a7815182a6073c0a8448785c609f216cc34d069205bc1db42d385a60b6419e4485856e09ea206c28d04f5084e10981f48297101408a414982960524206446388c60caa241c2b9076d05f6090811482f705ec0be81e688f70b1c03f4471848607fa157c0f5055d11be0b181be812b0bbc04a43db81ea0f6a115c2eb045511ae0b38490875b0fe41d640c781ea031a062c0f501890f961fa83e487cf0fd41f343ab87f20eaa028c0f900a10da61fd836887b30fdc1ec442588e21092231c48308c51176241845c88cb12342324451891a1142234c48f090d0d0623d8340865711bc195443f88d60caa21ec4690655072e21e81ca81c303cc07040df81e6037a027c0f9009d039607980e482170d1c085443787fe10da20fc0ff083d013607c804c86db0fec1b6405f8202017a06ac0fd01a90186080806081a703f406940d781fa035a078c0fb01e103b607d80ec813303fc04c409b81fe026a1dbc401076d03ae07d80ea81df03ec07743f387fa0fca1f0c3ff07c110360e5832b081a10fa220c1cb088210fa029c053008911d623a83408893112410e4467868e119a23ec47d092507be22181ee88f30d44167821c88db11e41a04467889e042a22fc23b06b1111e13882f7067910de1c282ff07c1036607e80d888570adc18e826d067908ae0f482630455032e07a81930032032a213c1390c491046148827c81270cac2088092883f0aec04d4109868e10ac0844413890a11c4209404d825209a40264417893a117c12242af85e60abc20b43db85e606541ed441588e2107a1edc0c7055f0f6c20f4095855e03d40af806d012a1054063440b823a0d6a1edc40b09320f6a210c3fd06c103262f180c8882f065406540e38656038c21084688823105c246846c881310242084421893a108209dc4370275106603c8386820b07ac2138104882b106424a841483fb07f40f68695088d0db6094826906d9109e213844588ce111221bc437091a125a221c3410886123c23a442d8302030a215c42d085607f234ec3ff06b11a6e1fe832306791a661fe836289370cac1f2849b08d106fe0df814e8917077c239c1cf024910362068472880f101c24545e38656106424a846a8bc30cb412d449b893a126a20dc131033e047209ec13d0836123421b4491833e04c40f344898bc2178c0f3448182da0b0404ec0ff01390fa61fa83e88877125420c436b86d6072c240848308751136233844c886b048408b4405880a10d222bc355043a1a6408b444f885a07fc215c405089d103e248840e83f70d1c20083490696081c08681fb020e1134233842a8807122422b421b8806086a22cc45904391a66219845988ce1162201c4590682100c23d44498892115234bc21b03de114c34ac48f08851126248844888631224218447788ee0d02214c4910851) (ReplayFast.packedGroup 6 0x91a049c0f705de01b404944f3838e0fca251c3590d8a0d72209c2b701050db60ce8030809f0db4209804e89270a4413d43e789420f9a0b8c171058e0272247c2fd08e309c4041430b858e05c41db42478616091a134c39b0905013e134804e88b7065c0dc803088af0a1404143b180ca187a003c3b10d4e001a0b7c2c304da020a003c3b105f205bc22a840f0105000e0018007094910161da804687630ec417c8455080a020a22ac2b90d69101605386e106c10ed619086fa8763101419b832f076a073c1d8836106ca0fcc16c848b04ea011c24e80ec880b0d8419b832f07361012207c26d0699101624782a487d3029c04143ab8d4e020a003c00709a9000e001800909690c4e18f83d0860b028c319417d82fa153c042850482fb021c04484fe82e701bc03584f282bb11c40414117861e0c4c2c9410b854e0b04163854d0aa60de40ae83aa807b1a9c01e8117021605cc1f4864502fa019c16d865882fb030c18283ed02f90fa618d832701ce0f5c0be4117823e1794025410b814e0814344867b0926045c217842902161914196832f04fe0b6c080831b028e158404885008607051c0dc8302807b029c01e430587ae030c0bec67b0d26102c32c403d807a0814344403d8b5a029c30c803d04fd029e18f8360807b090c08f83050cf6124c16583190636115c10e85810a0606b422a845b07ea0fa40a8840f08521014251854b007a041c053817c8b5b0d9c18f86e08b57083c04145a9851209ea2d3c2b50b4b121c07645a38a9e07e42a3459f825a04922c3c2f90406080418e85418496020a249c3550cf511c6382827a85430a842384485857a1212244c07100de1312235c59f0b0e0de42a0445f828a05a437544538ac60294280444f84e20d2220ec13102251056381866488170b3c0bb8562881319e409c8622880304c419cc19902390bfe0b6802f005604c4005c00b02250be619c82ff05f209f2122c25f042e09121fec13902ee14c21bec1970dd1072e0e5833d882a031a19dc0190036144a19cc41d06b1013e094804e851f0a3c0f34335862e020a181c0bd03360602170c3030352035216fc5fd0c0204e42fd42d584f61a8413f42d3868e113c083428384da1af2117c22f05aa020a007c00f0d5108ee00787008473003c23541e7801e1b8a0f1c00f0925078600786f683b7003c37641d5801e08e20e9c00f08bd061600786b682f7003c204414b801e1772082c00f03a9040600782d281ff003c0bd40fd801e100207dc00f0d350286007833c8107003c0f34031830a003e050800f07fa173a007c00f05be0412007c00f0bda052c19a833b0daa08fa007c5ed001e08ec041810101fa078c01885c8810717440f180fb03a6020c07f41d3845217c207dc0fb03a503fe07e80ff0b56040407f85ad0032168a07dc10101f603f40ed85b5003216a20edc10101f603f400f801d0b49074e08080fb01fa16f42d8801b0b4d050e1dd837c8143018c2e8400f83b6074c0c085ed0bea17a41a98143020a028416580fd01fe0b7c00785f10b9201f411482810d2d050e2f6840b0be6076c19c81e1066a050c14985cf05060b8408282df001e17c411485c88817174407e80ff00c6173c148807c85bf03ec07e82de85c303f407f85c10b7601ac2d742df85c202f2007c10101fa1b54007802a8477076c0e982df014208ec0bf43fd81fa03fc147807c84af02f40bf423b81f603f40ed81d307fa176208ac40b022908ce089834c83c708cc0f181db0d7e0472119c14b03c6076c08e823b0bd9052e0ed81e3001e0472082c5d100ce174a007c00f044e08cc2e2400f8232089c0e98105075a0d94120800f0bae176c36585cc801f04640f081db03c6074c00781130296122438485c28297086422986950d3e07aa082c10101f6011c11381190482095c2ef811f0296176c00781048bbf040407d8044820b07840ed81e303a6170c24485eb0209003e08c800e8b8b04642ef85c5001f040407f800e8b8b17142ef81e103c6044c2f387098d3e041206cc30301b11c1e351809a8e0b0c5413e4077858201da381c1770c951c0615a82ff03cd1bfe1d283f28dfb05a4039809a883f01d420f46fb863609fa106c1f90419091e0fc8246834b069408e46f98262047223dc19b02fd0ebe148827d04f60ebc18a847b05491bde17a831903cd01de03b809a8deb0bdc10f82e68de70c9c07646f180e60352371c6e304f51bbe1ae8359034e0bfc1f046ed85ea0ad418a81e68dd70e1c0d1813e8dc71b8c0fa447b88f60e2a374c147030206ec05e46e7819a02f2372c31f07ad1b8e0fb840904f91b8618c827e8dbf14cc29b81f90a751aa60fa81f3056a1aa21fbc0bb063603021b5c3fb06d50abe1fa82ae832b0fdc0ca41dd86a6077236ec2dd04490ffe1ee83d084a309441ff46bb856a0e921e3c3f507ee0f1a358c3dd06b119f61ee838c87ff08041ff8204875f0ebc1c543ff8d7609441ff86b0847b19ec1b8867c82af053431540a782ae029a11cc239047912360eb809a88e3095410244498486112423840bf880e02fa007c011091a003a36dc1c501d908f611e81e68d430c5c35046d9837a0d9a36bc141034201f236ac0fd020200a2369c21500251b0e0cd80d484370b3c10d446b844a1b0c235433386660cdc14946d1838a0d9a367c02b034a00b2360c3eb0745)) (q (ReplayFast.packedGroup 6 0x12243144137850e020a097c48902e61362095c3a102a1039622e861a803f039400f8512821702d405983d681c3042c070858e8217042c2c983930a9d048e135835c82030f241e580c0803f039400f84e281cb040400c80e48203129c00e84ee81af02d406b40e5896e007e19d801f0955037625580050995002e09a800a81b70aac10640d781660f52057c12b0262103c1b24039866e0edc16c834b007209b40968364810b09bc06d836480b30914174846280a7093c1b2403b849e048c02c804880730d2c1a48215022500360298085015e0cdc06b800d000e03740a883b70c8a02b40b88215069a044401d81c706be00e201dc3ef06ca00c413583df06b100e609681130b5a049201bc03709f600e42544037807600dc256400d80a60fac07280af066e02140a880ad069605b404e800d0691015602a84a281cb035c32280dd87d6014a06bc38f015e1b1c042805302a2127434e827f04f60f241e7828101ba02b414c80e501ae194c27f8545014613a2072c07505f6075c24840dd871e03741cb8637068a18ec320835506b2089c11a81ef0c79037e135835881bb054427f854501ba152c1af826f0a3a12c402280350c21037627f81ad01be184401d80dc81bf13fc18780330b9e03942a38423055607e4232829a81bb00dc28e84b1038e036e0978124815f036c057834881b7014c17c86b507da020a057c27f090a0402056c0db02fa131a052c4fb010e1332042c05307d60ee409d80af0b1e014c09b83c9010a15842c8818d015a1414322863b0c6e18fc1a280ab059606b41dc863302f20b9421c8641084a0d5422480de810b15842c8818d02a2153c282808509b60c2c163844306e601a40528583071a0bb437e83d909ea1264051833c815f05442a780dd0276014c0c88169079202ba0b4c3a902a2153c2c881690a760e241bb816e82d3164428281510a9e021426d83a90ac201dc0b48583070e02ec27a83750146195a0c8c3a901ba04ec2b0850500a604dc1e4819102d202ec18284f4832316441d481910a7505a60d0813f0832050209bc151015e153a06ec00701ba14ec0b3834a81bb014c06e813702d2136c003858f0276014c2a7817d074a02bc1e4859103230e243574169800e163c09d805302ca05a42a783a50a7602bc1e4859107120ddc321816f8cde053434840af8ac214142c580c3015e1964319814d0c9904ee02983cf04fd03761f58150811715ac1c8856680a7014c0df808b027603720a9c23503e504ee14c81510216127413d80e10c660afc00383b70926177206ec08b00a60cd40df815101ba042c07080ad04fd042e1c883950aad03862d083990aa503760a8863f01ae036c2ab839104f6154c03b830b075e110a045c053037e022c2c982f902a2153c1c980d70b1e080c102825502dd035e31f814d0cd502b610182c30559022e34e808a814b01a41b9837f070601d42c8853b09ea05540c8813b0d59022e2c98053037e022c0a8854f07261ad42c7408b80a606fc06b81510a9e022c24b861481170ee419a859301ae02940c984a1084a014c1a181b5022e022c320863b01c20d54224809f05960fc41eb408b837e05442a7808b066902960df83350a52164c0da811705f20ee4052803b006a15e425e826f0106064c18b84a10b16109405680e10116054a06bc335037e00cc052c593036a045c1dc81510a9e022c072842507cd014e19a81bf0c8a022c0df8053093a1962029c1bf066a0aa432283fb022e0ee42ab83e5093e101c2a780db013e037430c805309d202942a883cd058a155434482f3052e0abc12e86a30201014e17c819b0de2035c0bf852f039e06e4085805301390fee2a780db07a6151424e827b0cb2028c274807505c100f601e8648858b080c16282ac87e306e42dd817e866b06fc284850502a213fc047c399011e1912156c2f90d8e0cd410242a982a206fe1d08007074e06fc2c04195855206542b641b7836e053a0eac0b708f5067e1378012832b0ab4155858282d7093c04140a988a602a4283410587f60fe42cc40a1838e06e41e9402587ba0d641c383b305f20ffc33e85db004a05ac1a682710106009c0828364804f0f5418c83d2804b0ecc1ee8359033e05ac1b980a1027e106c0348017004a075401383f107a60414260819509ca129c27885e109ed13062bf859b098214b42f0c03900990ffe13585c101f60ffa082c1b90209036e06d829502fa0244268415b81f20aac0ad45df85ee0c5404145dd80ca186a2edc3dd06b510fe16d808280ef05a403b43db808e1b6c024415b84ce10fa09ec15b031e01ac09e80c680e30dec03883da88bb04e4321438183460e02195c2b904f501b6035806d0a7108ae17582ad06561174115438182d60e040a043e5836a0f9211bc17b062a08dc00745d9856e175e15c83488ba70d1c333433f862e0c6c025428b8516020a028c12700a107f619f81fc8ba3073c0eb81808b9f09b413a80468b9b0c842fb454184aa15022e4c45b038a02ea2e2c3370bc10bd610286c7062e0bd4359808286630b141608337066207d411f45c38372052a2e0c31704d6020a2dec2bf0d7516ee0e681d9024916d613e827b05a20a7c0414473825a11cc089421b86a2086a2d8c6d700fd16be13c80bd0bee03022d6c057008d032e0e486f280a3032c00c80508b030fac1b1424784c2) (ReplayFast.packedGroup 6 0x8c411685df047103fe11a821103e503b6251836480bf0b5c02f40dd846208b404140d78ce605dc32840d58d720af404140d385820642049c2bb0bbd01e60dc836c80c30ae413985de80bf0b44041405b857a0782023c2b1012501060e885c880730a0402d403785020652017c3170de9009e17b85c0801f0af4247400d874a0c7c1d1400982b2057c2a94003800600242ed4003801a00dc007831f07d6000c0ef8038801f003c01b810b001a00bc1b3831d0085003e01b810b025a003c001802f0082010a001c0370006003417c831f07de0fac023400f821604b401b800f00d2000c00682f9004e0354030805f063e0fbc0234061806e042c1f5802f01fe001c0b186c0804f00dc0eb8061004e0fac01c400f801e017e085800d006e00bc0538042804f073402f400f801e042c001800d05f20c7c1f783eb004e077c0eb816d02ce01e404182b500fe034a013c00d07d6009c18f80250071016e076846b06ea14fa01cc2f90072020a013c0070905003e006800f00b60f3c01380af856a09f202dc10b001a003c02085d900870be40418043049e0d82021c3630372167a020c00d063a018406b80ae804f042c001800d05f20c7c1f783eb004e020a007c00d008200bc15d800f056a01f2007c00d008200bc15b83d700b6002413c81d3001d00be02d82f901ba020a007c2f9066e0ae414e810d005e003c0218028805f00bc08a802f028a046c28c816f0a19045608d8514821b0cdc12d83608083003402d82f90006042c1f783eb0082009e19b8079025a009c1b24079866e0be4023c0470b0e0a92023c0fd00f2011c092836482170034053800d069a0adc17c800901060406138835c81db0dec23540138026015e02b808481bb00240918360815f000c0068315015d035e0dc836680c301840ce805a80bf06a402f40d3890e0352057c25700b501e615b82750105016e00683150dc9002600682f900f2002407e82b704ea0fa2004c00900f202bc02d800d05f20d2415c8083014f0c7405340af869a028620e8007069101e600685d900120464001800d052a0be403c80a1023e0eb40e3842b0372090407e831d07ae161c1a682cb045e043406982d30d0a02bc33a40d38cce19b4057c3550229028600682f906ca0d8c2c080fd01f60b6413586b080f3011c12c816a80bf0f440ea83d2804f092c152400980060be4004835700c2009c02f808301be011c1b280a10759017e004835700be175c0064027806e009a02fc00d056e017a007c00f047d018600683150625009e004835705f204cc1398339004e020a02fc00d05f209c40bd8313010500de2ec800c801300342518009063a0d9201ac0370a0612e401a85248013003417c8009008317640414025856e0d22004c359034e02bc08e400380120b8c00680030935006604182bb0031002600185b700110066030805f026a0612004c003001a17341eb4003801a002419080030392169a001c003008200fc1b34009800600fc006832105f2014c04140038276003419082f902a6000c15d8083001205940b486c105490026006832105f2000c15d80830012126c12783da801300340018153057600240b88013000e044407f849480130c840e48009000b0e6c15240038006001400c81a105f201e406a8145070a035a00cc0050006068400c81cf004a050200cc00d06421692004c32105f2020c0b480f0800b000c004810b02a600340028349000e09a2002c3dd000900260018005001a0b84069807f0012072413c83d6800b000c0a98011001a0c8417c80d7000a0ad404180190712001c06983d301de00ec11940d385f206ec0b986c28033003406b801904f20f441ea81c902e5006600682b505f2034c361829307aa08dc0f940058022003417c807f071a035436181d903ae0f4c08980048007054c0018029003204c41a640c780fa0e1c0a2400382a6000c00cc0110692001c11940098d920032001c003001a0c840e880ec800b09a41a7400382a6004409d8193000e002400284d1094a13142678155031e00640d680030992044c09684dd099a06bc1b5401982a6064c004807b00220062002c1530326002403d8011000a006600c81fb07ba001c00880c7083a0d32063c0110a22143406e82de8033001c0a98101069a10741ad4009825e05141c18486800b001c00880050a66139c2578009003101ae2f180c6800b01ec00881b5035a001403584a6836b13b4035c06b0237181430f811b0c4506b62fe85ff023617e200cc0190bf1064e0a9834880b30acc1838058825f0e04003800d03f609a41c1838101ae01f2036c12f00da139a0a9c00d06420be415b808302a6083c152419180ea02620b2c00d064203ac2db85f70929054e006832105f2054a09dc00d06420be40a8813b02a70adc1418082827700342df8151073e042c0e0814f02ca058403d832105f20e7414f8083090e04ec0a9833282d30934100400d893a05a400680ed019607141b1418d803e18220bfc687084e197a0bcc14509b6137c26784d509c2135c1bb81f90d0d05ce0bf819b032e01ea004c0010012001428584af026a044a0b7c3790c5103de07c80f7094901b6097806d099d05a637d800c82770f741c4406f874a04ec03784df099e13641bc812f0c5101be0b485530a5e15341bc806f0c5d05a604486448277163c2c1853b06f2))) (q (q (ReplayFast.packedGroup 6 0xaec0b68083014a0d24040c16d04d6026c0078081019e033437c835c810302041c080de814b0c74007841f0b5d028618e82f90bae020c135826f002202841ae40a3816a09f2046c1570c35022e0db808780061742033c1d7029d019618e82f90bae05aa02fc1a30342031a024c17d015a136a01ac31906cd00be35180828033168c2a5400f8032047c1b28019001e00d404680650006051c18b802f00be09ec35185a9050e03ac0a2812302a614ec26784fd010e18dc31d81210c21003e0328253006a023417c80030032047c19f827b00ca09440a38221009202a400782730ab215742b0808303f216a414380e4806b01940468035043e006408f8364806b019404682f90032088407e83490572017c08f821f06c9006603280350116088400c82b90215006600c8003028e00d4032808b0442159c085808d006a000c18a81470032147c14f84f302a215ac2a283930cb2019c322408b8006051c00c808d006a0be418a82790abe079c14a851f00ca0904017835f01fa09242ad856b0ab2020c09781e9053a0ae4334867f0d06119c2b34035811a019417c803501160c5c12480938d6a020a045c361011a00d400181470032147c032831906be088413d82bf01b900d600181470032147c0468065006a0c641af822104f6003c1a440358006051c00c8561011a019409982f90742022c32c867b03ba10bc2198429088a00d418b8249010601862428348806b19c43318561044208142ae82270d1207e4083855903d6043c341860303e2084a00cc01906c200d40468065062e0be413d80b10492020c15f8348806b023403282f9062a00d407e82490bae020a01ac36100330234032813300060c64052827903ce035c0538221003213cc14f80dc8033019404680a502660be418c827903ce035c05382210196012c27d80610c9e185c051803509ca09cc011801880c304cc04682f900060c64052827903ce035c0538065044205ec10081150a42082c065804b0a4e05dc0ba8613006a09cc00c80610046024c29584e5012a1332053c2f9000609e4017835f01fa148c29381e90a410296046831900ca04cc054822106be029c0558177014a1a8c02f40a58a52029431940b184da0352055c64f00ca023418c80a904420d7c05380ab09f502a6046827b00ca087c00780dd0006023413d82f5022a16a4143814502a61b7a053c25301dd02360f180658266000c0a38065011a029c05482d50162194c2058674816309f415a82f90a8102a600182f9062e0b9a046c08d014f19540338640811b019417c800305aa03f418e82e704fa0ad4041826b03e609bc1408295048204cc0798147014e0d1c0ff844b0862100c23c864f0ca2087410c80b1045212cc2b28435009901960998003028e043413e8065011a02a42ae8563059e085c329855b0542003c10040a984fe09f415a800305f2045415085ab0401029e0998003028e19342058666811b000c0a3866d0d0a038c151864102a21a3c0a6854480cb043413f827d056a0a0414a808d0266000c0a382f9015202c42bd80e3048601941b783710782165c065831f010604ec20586130cae029c32c413b8006185c11e8679014f173c3664065821a023413f829504fa0a0405480b101c604cc0798003014e193c2e9821b044e019409d82910ddd029e14081330006051c205864d0d2e0d1c11381ed040e10ac3778361014e1b341f940e3826619540bb8676816304cc07983c502860d1c1a081ef089a07fc10b80b10ca902a6086827d0502023409980f30006051c2ae85630152038a079c35306a219da071c143068e0c1c099846d08ee07bc0f6847d0862097c10b82e904120f1c2f78677087a10d420b40a98006051c2b1827d050209fc14a813306de0efc1de856b0ad2032c223831f047614042a2825d036207f410480e30caa1a34054841105c213aa071c0f3060e090c16682cf0baa038a0a1c1330cda0b3c326410d80060be4086408d811a04cc001814705f21944340867308160436173809986320d82046c00305f20234086866102860b9c18a828f065a103404c414185f207d40fb82b708e104360468133051e079c142828d028a02640a0827f027605940af853d0a6e0f0c10b85430a6a0c7c11a810c813305140998003028e0be4173831b062a0264091815309fa14ec26780870c6605dc31d415382a604cc204817702b2060a0a9c003082a1972091c1450a6214042b084d3010e03fe30d845d0c6902360a9808d028604cc14781e703ca09fc09d814502be059429e85370786085c2a18535063e03fc0914165827604cc0018147027219e4205865682bf04cc00181470ac614c416781598272195a0a1c1330006051c32a867702ee0a3c0f28627028a050c346408d82a604cc001814705f20b9c18c831b062a0a3c0f382a1081a0a040a280e5011a195433b862707fa1a320a1c1390a6103960a28003028e04540bf8530811b023432780650c4502360998351028a000c0a3808d02ee060c3268657068e0dbc09c84750a8611a40a1408d828a14042b08531011a03920a9c64b051e0ec20a0c1330006051c325865d0816198209dc1330006051c30e840b0c4504ce001865b00ce191a097c5b505ae09f202fc2210446092402f412385fa115a08dc455010504662288460822b19d432981770d15043615a828a8217) (ReplayFast.packedGroup 6 0x3c0018011017a030c181819b0db20602008c01103b600240068387028a004c3148009001a00440ed8387028a004c031864280370e8c1c381450006188404685530aaa15142ab852f06ee0eec3184011801a09ec011801100920e9400d83a5001e000c2d9831901761bfc0e683008023003c045815101760e840088300804709ec00780230116054422080bb074203440e1805b0062058c1a74023801e01241d28023017616cc00d402380920024006827b001e002c102800301a2008c18c805b0dfe073c09f83890c7e002c07f86de80470e94024801b81c21912008c1c300cd0036004800f00060be4008801b016a0d24006838700fe16c40b081cf004601241d286450d4a0382011c315082500361a4800f0022006c05a82f9057a076c02d800d0105006e00d82f90042020c05785a88043003c1da80c28037003c00880cf0016000c05980b703020c0c36c4011801e000c17c807b0022020c00a801b06fa06f40748315001900561fb800e80230a2403e400980220054004802105f2020c00183f3053e008c1d2806707c1008e242829f0d460a1c1644021864e0c64010400980220be40118025004e00dc1908083056e0aec19081410746003c13e80b500fa00f4020803900fa002c10083a3001e027c00182f9071601b41f0808d030e069c2a584d10aa6155c2a685470a5e13a4287826100120fe4188837902fe0bbc023813d012a040c084862c808301f41a7804100da1882020c05f02ce04fa01ec07d0c5601f4036803980be04fc0b3834e806f09ec013c0250022008c01380e100160814001843707460be437d8083006e0af416083e1035201ec00c86890dbe19c404686910272198a01bc2f9026d0066005820500321a22012c023002a00440a780250256009e190823a804b000c17c81d702c20e2c1f0402380220be40118083004a0e840a880e10d4601243224023801e005416d8021801e000c05e80c30352060200ac0110016003c17c81cf03a200840118027010600b400a800d87420544006402d801e0c640de80c2802b0c54061807906cd003600680150092038401e402780220182011c00b03921b42010c2f9001e0084074802e8043073c0088021092200840e881cf0016003c03a80bb00f21b62010c2f9000607341f081cf0016003c1c5845f00e6010436c80ba8023009c1bf82f900220b0c0ae4011805a00441a68007001600e200ac00b0dba003a008c17105f200b4013837f070201fc00a80d90766020c008802300420d72008c00b002200dc1a6847306c900de0058404802b002c0168007006e005401cc111085600c201bc00f05f2009c1bf832b0106001c0fa8003005a0d340898135083a0744014835d030208fc16e80c0805b009c00782f90352067405d80c106360ecc0414027801e000c17c83e10352067405d80c10636046a009c039002614e200ec1d103b2060200dc003032e0602009c03908d60ddc2c2400b801609b417c83ab090a002e007809f00ca024c009834d02da002c029801b005a100401380370ada12f42c985730a2e09941fa801d062e02e405b850509ea045c06482a7008500760b6800b097a15cc00e83f504ca03e42c5830905d208ac2c18481092201d4000806900a213d201bc40102da002c01b85570aee15c4261851b04c60aac00e827f001e027c05c80b70a1213e418780910b8e032201bc401074e05b4005800f006e0e6413f80b7031900de18683f5001e027c2a384b10a92143c155826301f20074064822b0149009e00d801300060be413580370106009c192830306c500b6049834d02da003c17c802d04d600dc04d8083004e0c9437340378d46024a016c01b01260d340b6800b00ca080c00782ff005a02cc05b80cd0b86011411185c50135006e049834d02da003c01b801b05fe033438340378142024c17c826b005d006e0328625006e004c0328053074e006c2a4808f0aed006e01b8093069a05b40058013001e027c00d84b5098612cc25d82ab04c60fd41868077092201d42578069094e062407a82f100d5006e0298093069a05b4009800f013e03e404085570b1215ac03b849100ea06ac2a1806909f205540c4801b05e216742e58070810300dc009806500a60e9c049834d02da0204178808f014b153427480750921020601b830d07ea014c049834d02da003c04f80810a8e15340ad849100ea10ec03480c509d1020601b801300ca014c1d3808e806f004c0328053074e024c1a6816d0016003c04f84bd0a9e164c2b9856101f20fd40d980370b0601dc248853b00d201d40aa818909ea163417880718252072a01bc4bd0ada099c2b981f3001e027c01b82eb03d2020428b8131083604740d281a70a7613d4038859081030fd407c8003003a049c0c5860b0c0e18341f1814880a70d34009846f06c5004e04986a300ca024c19180530026073c17c8083033e0272009c00300261aac37f401385f20b1c0b880130105014e04982f900a603ec163834880a70294049816d00ca003c19b809b00a6072405d807504f5014e049816d066e026c052800306be0c8c032800f029e1bfc02980f1010201d405d40a5812605b400181bd029606040ce835a807b00f431c409386920d340328007012609ac1378011083a0d72049c2f90d4e024a050c00f062e0c940614065869a019418e82f90142)) (q (ReplayFast.packedGroup 5 0x2412e832f066e000c000800d04e209cc100800700660d840028348801b0034005836506c2071c00180570011003600580030012085413b4005800a003c02784b50972003425e400f8006002410a800104ba002c2b7857d0b1a0036123811901b5001e001800d00160064210812480070024197825d0016003c001836506c213cc1c7801308e604b400880330226001c227834904ea173c07b8015002e00ac05a801b003a0da4026847f094a02fc25f401d820a002412e800b09ba15f42cc80590b29006e2ba804d096d0056004844f0945004e005836106ca071c004801304e60154042401380160d841b281c700260eb400481010699004e004834d04e2002401d800b06ca0d840e3834b000e00c436780ec8023002419b809d02e205b41a5400d8012017408886d28013002400682f9002600442db802f065a123400d401180220034009800909161c1a009c015001a002c17c80970106004c19383608027002400e85bb05f2005400680970106004c005800f00360b6c194401d85f2005400680970106002c007801d003e00d405e401f85f2005400680970bca020a00ec2f9002a003404b8083001e033c00e80b30636008200ec00b06ce006e0078003005a0c642164015801a0be400d82c101060b04069809d010e005200dc27b0027003c17c800d0576020c19083150186002c18f800306060d9a004c00d0016003c00182f900120aec0418321062a012c18180c28013003c004800d05f21a8c04180e705b6030a004c01d0036021c00680090016003c00182f901160e94011836701c206e422d81810712066c0cc80250172039c01f8225010600a416083310026007c30740258006002c00e808b074a008c1b3800d001e0be418186a3087d008e00580030b7216cc181804a803b0034005800f00060be4163808301ce012c181800f05f20034163843e8037000c00e400d801a002c001801b030206f41b0401b801206641ad401980160d92006c00f0032030c17c800d076a020a006c019001a0ae413f40198016026417c811b001900460058366801b002400782f9001a004400c81c1029e058c0b0801b01ce020c01180250025008e1c486290046009615e834e8047003c051806c8037054434c85b707410066008800d0012003c17c8023016a0c6c04180270712009401382f90022008c18d8083001e02d422c800d0012000c2dc801903b601b400d40198712002c10280e100de0af40bc8645003202242c785910a760ddc348402785f20044011831b0106003c05a800d0012051414380c680470044011832104fd00962de801300da18a2011c2f9010602bc13f40118016) (ReplayFast.packedGroup 0 0x16))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12363 : (runProg 5 (evenMask 217) (s12363,get4 s12363 0) p12363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h89 h105 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u81 := (R (R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117) u121 121)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have good : Claims4 f s12363 := ⟨⟨⟨⟨⟨Z141,(R (R (R Z1814 u67 67) u97 97) u115 115),(R u112 (R u96 Z3309 96) 112),(R (R Z6836 u25 25) u89 89)⟩,⟨(R (R Z510 u66 66) u73 73),Z2136,Z3829,(R (R Z7689 u25 25) u89 89)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2387 112),(R u81 Z4210 81),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1514 u85 85) u89 89),Z2985,(R u81 Z4646 81),(R (R Z1514 u85 85) u89 89)⟩⟩,⟨⟨Z287,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3460,(R (R (R Z7216 u25 25) u83 83) u89 89)⟩,⟨(R u9 Z619 9),(R u105 Z2226 105),Z3885,(R u9 Z619 9)⟩,⟨Z1160,(R u112 Z2434 112),(R u81 Z4382 81),Z1160⟩,⟨(R u96 Z1557 96),(R (R Z3046 u115 115) u121 121),(R u81 Z4726 81),(R u96 Z1557 96)⟩⟩,⟨⟨Z335,Z1977,Z3620,(R (R (R Z7345 u25 25) u75 75) u89 89)⟩,⟨(R (R Z669 u69 69) u73 73),(R u112 Z2281 112),(R u81 Z4042 81),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R u81 Z4462 81),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u96 Z1604 96),Z3118,Z5618,(R u96 Z1604 96)⟩⟩,⟨⟨Z403,(R u48 Z2035 48),Z3683,(R (R (R Z7514 u25 25) u82 82) u89 89)⟩,⟨Z747,(R u105 Z2339 105),(R u81 Z4114 81),Z747⟩,⟨(R u96 Z1440 96),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),(R u81 Z4530 81),(R u96 Z1440 96)⟩,⟨(R u96 Z1653 96),Z3207,(R (R Z6402 u83 83) u85 85),(R u96 Z1653 96)⟩⟩⟩,⟨⟨⟨Z161,Z1820,Z3335,(R (R Z6990 u25 25) u89 89)⟩,⟨Z522,(R u105 Z2166 105),Z3854,(R (R Z7703 u25 25) u89 89)⟩,⟨(R (R Z960 u3 3) u17 17),(R u48 Z2404 48),(R u81 Z4250 81),(R (R Z960 u3 3) u17 17)⟩,⟨(R u32 Z1520 32),(R (R Z2994 u114 114) u121 121),(R u81 Z4670 81),(R u32 Z1520 32)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1931,Z3500,(R (R Z7245 u25 25) u89 89)⟩,⟨Z628,(R u48 Z2243 48),(R u81 Z3982 81),Z628⟩,⟨(R u32 Z1221 32),Z2453,(R u81 Z4398 81),(R u32 Z1221 32)⟩,⟨(R u96 Z1561 96),Z3052,Z4775,(R u96 Z1561 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u119 Z2006 119),Z3644,(R Z7375 u75 75)⟩,⟨Z695,Z2292,(R u81 Z4058 81),Z695⟩,⟨Z1369,(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),(R u81 Z4478 81),Z1369⟩,⟨(R u96 Z1608 96),Z3134,(R (R Z6058 u25 25) u89 89),(R u96 Z1608 96)⟩⟩,⟨⟨Z459,(R u48 Z2050 48),Z3758,(R (R (R Z7578 u25 25) u83 83) u89 89)⟩,⟨Z766,(R u48 Z2350 48),(R u81 Z4142 81),Z766⟩,⟨(R u96 Z1451 96),(R (R (R Z2861 u52 52) u54 54) u55 55),(R u81 Z4546 81),(R u96 Z1451 96)⟩,⟨Z1723,(R Z3236 u55 55),(R (R (R Z6450 u25 25) u85 85) u89 89),Z1723⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1857,Z3395,(R (R (R Z7057 u25 25) u75 75) u89 89)⟩,⟨Z531,(R u105 Z2172 105),Z3868,(R (R Z7730 u25 25) u89 89)⟩,⟨(R u116 Z1034 116),(R u48 Z2409 48),(R u81 Z4330 81),(R u116 Z1034 116)⟩,⟨(R u32 Z1532 32),Z3005,(R u81 Z4686 81),(R u32 Z1532 32)⟩⟩,⟨⟨(R Z299 u66 66),(R u118 Z1958 118),Z3521,Z7291⟩,⟨(R u9 Z637 9),(R u48 Z2255 48),(R u81 Z4002 81),(R u9 Z637 9)⟩,⟨(R u96 Z1238 96),(R u112 Z2477 112),(R u81 Z4426 81),(R u96 Z1238 96)⟩,⟨(R u32 Z1578 32),(R u116 Z3087 116),Z5058,(R u32 Z1578 32)⟩⟩,⟨⟨Z379,Z2016,Z3654,(R (R Z7434 u25 25) u89 89)⟩,⟨Z705,(R u105 Z2326 105),(R u81 Z4074 81),Z705⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R u49 Z2698 49),(R u81 Z4494 81),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u96 Z1645 96),(R (R Z3152 u117 117) u121 121),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u96 Z1645 96)⟩⟩,⟨⟨Z478,(R u112 Z2067 112),Z3763,(R (R (R Z7586 u25 25) u83 83) u89 89)⟩,⟨(R Z775 u75 75),(R u48 Z2363 48),(R u81 Z4158 81),(R Z775 u75 75)⟩,⟨(R u96 Z1458 96),(R u49 Z2904 49),(R u81 Z4586 81),(R u96 Z1458 96)⟩,⟨Z1749,Z3253,(R (R Z6502 u25 25) u89 89),Z1749⟩⟩⟩,⟨⟨⟨Z261,(R (R Z1894 u5 5) u33 33),Z3452,(R (R Z7126 u25 25) u89 89)⟩,⟨(R Z613 u75 75),Z2209,Z3878,(R Z613 u75 75)⟩,⟨Z1095,(R u112 Z2430 112),(R u81 Z4358 81),Z1095⟩,⟨(R u96 Z1547 96),Z3018,(R (R u81 Z4710 81) u120 120),(R u96 Z1547 96)⟩⟩,⟨⟨Z310,(R u118 Z1966 118),Z3595,(R (R Z7330 u75 75) u83 83)⟩,⟨Z660,(R u112 Z2274 112),(R u81 Z4018 81),Z660⟩,⟨Z1327,(R u112 Z2483 112),(R u81 Z4442 81),Z1327⟩,⟨(R u96 Z1600 96),Z3105,Z5143,(R u96 Z1600 96)⟩⟩,⟨⟨Z389,(R u119 Z2023 119),Z3668,(R (R Z7442 u25 25) u89 89)⟩,⟨Z723,(R u105 Z2333 105),(R u81 Z4094 81),Z723⟩,⟨(R u32 Z1419 32),(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),(R u81 Z4514 81),(R u32 Z1419 32)⟩,⟨(R u96 Z1649 96),Z3181,(R (R Z6352 u82 82) u83 83),(R u96 Z1649 96)⟩⟩,⟨⟨Z504,(R u105 Z2110 105),Z3771,(R (R (R Z7640 u25 25) u85 85) u89 89)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2377 112),(R u81 Z4186 81),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1489 u25 25),Z2962,(R u81 Z4626 81),(R Z1489 u25 25)⟩,⟨Z1770,(R u48 (R u32 Z3283 32) 48),(R (R Z6720 u25 25) u89 89),Z1770⟩⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3326,(R (R Z6837 u25 25) u89 89)⟩,⟨(R u9 Z513 9),Z2156,Z3830,(R (R Z7695 u25 25) u89 89)⟩,⟨Z894,(R u112 Z2390 112),(R u81 Z4222 81),Z894⟩,⟨(R (R Z1517 u85 85) u89 89),Z2988,(R u81 Z4650 81),(R (R Z1517 u85 85) u89 89)⟩⟩,⟨⟨Z288,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3463,(R (R (R Z7227 u25 25) u85 85) u89 89)⟩,⟨Z621,(R u105 Z2229 105),Z3886,Z621⟩,⟨(R u119 Z1184 119),(R u112 Z2435 112),(R u81 Z4386 81),(R u119 Z1184 119)⟩,⟨(R u96 Z1558 96),(R (R Z3047 u115 115) u121 121),Z4742,(R u96 Z1558 96)⟩⟩,⟨⟨Z336,Z1990,Z3632,(R (R (R Z7350 u25 25) u75 75) u89 89)⟩,⟨(R (R Z670 u69 69) u73 73),(R u112 Z2285 112),(R u81 Z4046 81),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1356 u89 89),(R u49 Z2589 49),(R u81 Z4466 81),(R Z1356 u89 89)⟩,⟨(R u96 Z1605 96),Z3121,(R Z5982 u85 85),(R u96 Z1605 96)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R u48 Z2041 48),Z3684,(R (R (R Z7520 u25 25) u82 82) u89 89)⟩,⟨Z748,(R u105 Z2340 105),(R u81 Z4130 81),Z748⟩,⟨(R u96 Z1444 96),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),(R u81 Z4534 81),(R u96 Z1444 96)⟩,⟨(R u96 Z1655 96),Z3223,(R (R Z6404 u83 83) u85 85),(R u96 Z1655 96)⟩⟩⟩,⟨⟨⟨Z184,Z1822,Z3337,Z6999⟩,⟨(R u9 Z524 9),(R u105 Z2167 105),Z3860,(R (R Z7704 u25 25) u89 89)⟩,⟨(R (R Z962 u3 3) u17 17),(R u48 Z2406 48),(R u81 Z4262 81),(R (R Z962 u3 3) u17 17)⟩,⟨(R u32 Z1521 32),(R (R Z2996 u114 114) u121 121),(R u81 Z4674 81),(R u32 Z1521 32)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1950 u54 54),Z3505,(R (R Z7246 u25 25) u89 89)⟩,⟨(R u9 Z630 9),(R u48 Z2247 48),(R u81 Z3990 81),(R u9 Z630 9)⟩,⟨(R u96 Z1229 96),(R u48 Z2471 48),(R u81 Z4410 81),(R u96 Z1229 96)⟩,⟨(R u32 Z1573 32),Z3075,Z4912,(R u32 Z1573 32)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u119 Z2009 119),Z3645,(R (R (R Z7400 u25 25) u82 82) u89 89)⟩,⟨Z697,Z2295,(R u81 Z4062 81),Z697⟩,⟨Z1378,(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),(R u81 Z4482 81),Z1378⟩,⟨(R u32 Z1642 32),Z3135,(R (R Z6059 u25 25) u89 89),(R u32 Z1642 32)⟩⟩,⟨⟨Z471,(R u112 Z2058 112),Z3759,(R (R (R Z7579 u25 25) u83 83) u89 89)⟩,⟨(R Z772 u75 75),(R u48 Z2359 48),(R u81 Z4146 81),(R Z772 u75 75)⟩,⟨(R u96 Z1452 96),(R (R Z2865 u52 52) u55 55),(R u81 Z4550 81),(R u96 Z1452 96)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R u119 Z3248 119),(R Z6458 u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u116 Z1860 116),Z3397,(R (R Z7071 u25 25) u89 89)⟩,⟨Z588,Z2188,Z3870,(R (R Z7732 u25 25) u89 89)⟩,⟨(R (R Z1036 u82 82) u83 83),(R u48 Z2411 48),(R u81 Z4334 81),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u32 Z1533 32),Z3006,(R u81 Z4690 81),(R u32 Z1533 32)⟩⟩,⟨⟨Z300,(R u118 Z1960 118),Z3524,(R (R (R Z7296 u25 25) u75 75) u89 89)⟩,⟨Z647,(R u48 Z2261 48),(R u81 Z4006 81),Z647⟩,⟨(R u96 Z1241 96),(R u112 Z2478 112),(R u81 Z4430 81),(R u96 Z1241 96)⟩,⟨(R u32 Z1579 32),(R u116 Z3092 116),Z5062,(R u32 Z1579 32)⟩⟩,⟨⟨Z380,(R u119 Z2019 119),Z3661,(R (R Z7435 u25 25) u89 89)⟩,⟨Z719,(R u105 Z2327 105),(R u81 Z4078 81),Z719⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R u49 Z2699 49),(R u81 Z4502 81),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u96 Z1646 96),(R (R Z3153 u117 117) u121 121),(R (R Z6306 u25 25) u89 89),(R u96 Z1646 96)⟩⟩,⟨⟨Z497,(R u112 Z2071 112),Z3764,(R (R (R Z7633 u25 25) u85 85) u89 89)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2364 48),(R u81 Z4162 81),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1466,Z2946,(R u81 Z4598 81),Z1466⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3260,(R (R Z6522 u25 25) u89 89),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨Z262,(R (R Z1896 u5 5) u33 33),Z3454,(R (R (R Z7177 u25 25) u75 75) u89 89)⟩,⟨(R Z614 u75 75),(R Z2211 u41 41),Z3880,(R Z614 u75 75)⟩,⟨Z1101,(R u112 Z2431 112),(R u81 Z4366 81),Z1101⟩,⟨(R u96 Z1548 96),Z3031,(R (R u81 Z4714 81) u120 120),(R u96 Z1548 96)⟩⟩,⟨⟨Z320,(R u118 Z1969 118),Z3617,(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89)⟩,⟨(R (R Z665 u69 69) u73 73),(R u112 Z2275 112),(R u81 Z4022 81),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1330 u25 25),(R u112 Z2485 112),(R u81 Z4446 81),(R Z1330 u25 25)⟩,⟨(R u96 Z1601 96),Z3109,Z5158,(R u96 Z1601 96)⟩⟩,⟨⟨Z392,Z2025,Z3670,(R (R Z7443 u25 25) u89 89)⟩,⟨Z724,(R u105 Z2334 105),(R u81 Z4098 81),Z724⟩,⟨(R u32 Z1425 32),(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),(R u81 Z4518 81),(R u32 Z1425 32)⟩,⟨(R u96 Z1650 96),(R Z3184 u54 54),(R (R Z6354 u82 82) u85 85),(R u96 Z1650 96)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z3773,(R (R (R Z7641 u25 25) u85 85) u89 89)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2378 112),(R u81 Z4198 81),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1502,Z2965,(R u81 Z4630 81),Z1502⟩,⟨(R (R Z1788 u3 3) u33 33),(R u48 (R u32 Z3284 32) 48),(R (R Z6753 u25 25) u89 89),(R (R Z1788 u3 3) u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3328,(R (R Z6906 u25 25) u89 89)⟩,⟨Z518,(R u105 Z2164 105),Z3831,(R (R Z7697 u25 25) u89 89)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2401,(R u81 Z4230 81),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1518 u85 85) u89 89),Z2991,(R u81 Z4662 81),(R (R Z1518 u85 85) u89 89)⟩⟩,⟨⟨Z289,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3465,(R (R Z7239 u25 25) u89 89)⟩,⟨Z622,(R Z2240 u75 75),(R u81 Z3974 81),Z622⟩,⟨(R (R Z1195 u83 83) u85 85),(R u112 Z2436 112),(R u81 Z4390 81),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u96 Z1559 96),(R (R Z3049 u115 115) u121 121),Z4751,(R u96 Z1559 96)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z2001 u55 55),Z3639,(R (R (R Z7351 u25 25) u75 75) u89 89)⟩,⟨Z693,(R u112 Z2286 112),(R u81 Z4050 81),Z693⟩,⟨(R (R Z1357 u82 82) u89 89),(R u49 Z2590 49),(R u81 Z4470 81),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u96 Z1606 96),Z3124,Z5998,(R u96 Z1606 96)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R u48 Z2045 48),Z3719,(R (R (R Z7521 u25 25) u82 82) u89 89)⟩,⟨Z749,Z2341,(R u81 Z4134 81),Z749⟩,⟨(R u96 Z1445 96),(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),(R (R u81 Z4538 81) u120 120),(R u96 Z1445 96)⟩,⟨(R u96 Z1656 96),Z3234,(R Z6412 u83 83),(R u96 Z1656 96)⟩⟩⟩,⟨⟨⟨Z187,(R Z1843 u52 52),Z3339,Z7000⟩,⟨(R u9 Z525 9),(R u105 Z2170 105),Z3861,(R (R Z7709 u25 25) u89 89)⟩,⟨Z989,(R u48 Z2407 48),(R u81 Z4318 81),Z989⟩,⟨(R u32 Z1523 32),(R (R Z2997 u114 114) u121 121),(R (R u81 Z4678 81) u120 120),(R u32 Z1523 32)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u118 Z1953 118),Z3506,Z7254⟩,⟨(R u9 Z631 9),(R u48 Z2253 48),(R u81 Z3994 81),(R u9 Z631 9)⟩,⟨(R u96 Z1232 96),(R u112 Z2473 112),(R u81 Z4414 81),(R u96 Z1232 96)⟩,⟨(R u32 Z1575 32),(R Z3077 u52 52),Z4957,(R u32 Z1575 32)⟩⟩,⟨⟨Z377,Z2010,Z3649,(R (R (R Z7412 u25 25) u83 83) u89 89)⟩,⟨Z702,Z2303,(R u81 Z4066 81),Z702⟩,⟨Z1380,(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),(R u81 Z4486 81),Z1380⟩,⟨(R u96 Z1643 96),Z3141,(R Z6114 u82 82),(R u96 Z1643 96)⟩⟩,⟨⟨Z472,(R u112 Z2061 112),Z3760,(R (R (R Z7580 u25 25) u83 83) u89 89)⟩,⟨(R Z773 u75 75),(R u48 Z2360 48),(R u81 Z4150 81),(R Z773 u75 75)⟩,⟨(R u96 Z1456 96),(R (R Z2866 u52 52) u54 54),(R u81 Z4566 81),(R u96 Z1456 96)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R u119 Z3251 119),(R (R Z6494 u25 25) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u116 Z1863 116),Z3433,(R (R (R Z7096 u25 25) u83 83) u89 89)⟩,⟨Z591,Z2189,Z3875,Z591⟩,⟨(R (R Z1065 u5 5) u17 17),(R u112 Z2428 112),(R u81 Z4342 81),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u32 Z1535 32),Z3009,(R (R u81 Z4694 81) u120 120),(R u32 Z1535 32)⟩⟩,⟨⟨Z308,(R u118 Z1962 118),Z3525,(R (R (R (R Z7309 u25 25) u75 75) u82 82) u89 89)⟩,⟨Z648,(R u112 Z2269 112),(R u81 Z4010 81),Z648⟩,⟨(R u96 Z1244 96),(R u112 Z2480 112),(R u81 Z4434 81),(R u96 Z1244 96)⟩,⟨(R u32 Z1582 32),(R u116 Z3093 116),Z5064,(R u32 Z1582 32)⟩⟩,⟨⟨Z383,(R u119 Z2020 119),Z3663,(R (R Z7436 u25 25) u89 89)⟩,⟨Z720,Z2329,(R u81 Z4082 81),Z720⟩,⟨(R u32 Z1414 32),(R u49 Z2700 49),(R u81 Z4506 81),(R u32 Z1414 32)⟩,⟨(R u96 Z1647 96),(R (R Z3156 u117 117) u121 121),(R (R Z6307 u25 25) u89 89),(R u96 Z1647 96)⟩⟩,⟨⟨Z498,(R u112 Z2074 112),Z3765,(R (R (R Z7634 u25 25) u85 85) u89 89)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2375 112),(R u81 Z4166 81),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1475,Z2958,(R (R u81 Z4606 81) u120 120),Z1475⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R u48 (R u32 Z3274 32) 48),(R (R Z6530 u25 25) u89 89),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨Z263,(R (R Z1897 u5 5) u33 33),Z3455,(R (R Z7191 u25 25) u89 89)⟩,⟨(R Z616 u75 75),(R u105 Z2217 105),Z3881,(R Z616 u75 75)⟩,⟨(R (R Z1142 u82 82) u85 85),(R u112 Z2432 112),(R u81 Z4374 81),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u96 Z1549 96),Z3035,(R (R u81 Z4718 81) u120 120),(R u96 Z1549 96)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R u118 Z1970 118),Z3618,(R (R (R Z7343 u25 25) u75 75) u89 89)⟩,⟨(R (R Z666 u69 69) u73 73),(R u112 Z2279 112),(R u81 Z4026 81),(R (R Z666 u69 69) u73 73)⟩,⟨Z1333,(R u112 Z2487 112),(R u81 Z4450 81),Z1333⟩,⟨(R u96 Z1602 96),Z3111,Z5213,(R u96 Z1602 96)⟩⟩,⟨⟨Z398,Z2030,Z3675,(R (R (R (R Z7501 u25 25) u82 82) u85 85) u89 89)⟩,⟨Z735,Z2336,(R (R u81 Z4106 81) u120 120),Z735⟩,⟨(R u32 Z1426 32),(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),(R u81 Z4522 81),(R u32 Z1426 32)⟩,⟨(R u96 Z1651 96),(R u118 Z3189 118),(R Z6368 u82 82),(R u96 Z1651 96)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z3823,(R (R (R Z7642 u25 25) u85 85) u89 89)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2385 112),(R u81 Z4202 81),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1508,(R Z2971 u50 50),(R (R u81 Z4634 81) u120 120),Z1508⟩,⟨(R (R Z1789 u3 3) u33 33),(R u112 (R u96 Z3300 96) 112),(R (R (R Z6795 u25 25) u82 82) u89 89),(R (R Z1789 u3 3) u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z1818,Z3333,(R Z6961 u83 83)⟩,⟨Z519,(R u105 Z2165 105),Z3842,(R (R Z7702 u25 25) u89 89)⟩,⟨(R (R Z959 u3 3) u17 17),(R u48 Z2403 48),(R u81 Z4234 81),(R (R Z959 u3 3) u17 17)⟩,⟨Z1519,(R (R Z2993 u114 114) u121 121),(R u81 Z4666 81),Z1519⟩⟩,⟨⟨Z293,Z1924,Z3495,(R (R Z7240 u25 25) u89 89)⟩,⟨(R u9 Z625 9),Z2242,(R u81 Z3978 81),(R u9 Z625 9)⟩,⟨(R u32 Z1215 32),(R u112 Z2437 112),(R u81 Z4394 81),(R u32 Z1215 32)⟩,⟨(R u96 Z1560 96),(R (R Z3051 u115 115) u121 121),Z4769,(R u96 Z1560 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z2002 u55 55),Z3642,(R (R (R Z7352 u25 25) u75 75) u89 89)⟩,⟨Z694,(R u112 Z2287 112),(R u81 Z4054 81),Z694⟩,⟨(R (R Z1358 u82 82) u89 89),(R u49 Z2591 49),(R u81 Z4474 81),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u96 Z1607 96),Z3127,(R Z6039 u75 75),(R u96 Z1607 96)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R u48 Z2048 48),Z3756,(R (R (R (R Z7567 u25 25) u83 83) u85 85) u89 89)⟩,⟨Z765,Z2345,(R u81 Z4138 81),Z765⟩,⟨(R u96 Z1450 96),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u81 Z4542 81),(R u96 Z1450 96)⟩,⟨(R u96 Z1658 96),(R Z3235 u55 55),(R Z6418 u83 83),(R u96 Z1658 96)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u116 Z1850 116),Z3384,Z7034⟩,⟨(R u9 Z528 9),(R u105 Z2171 105),Z3866,(R (R Z7710 u25 25) u89 89)⟩,⟨Z992,(R u48 Z2408 48),(R u81 Z4322 81),Z992⟩,⟨(R u32 Z1531 32),Z2999,(R u81 Z4682 81),(R u32 Z1531 32)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1954,Z3519,Z7290⟩,⟨Z634,(R u48 Z2254 48),(R u81 Z3998 81),Z634⟩,⟨(R u96 Z1235 96),(R u112 Z2474 112),(R u81 Z4422 81),(R u96 Z1235 96)⟩,⟨(R u32 Z1577 32),(R u116 Z3080 116),Z5022,(R u32 Z1577 32)⟩⟩,⟨⟨Z378,(R u119 Z2013 119),Z3651,(R (R (R Z7423 u25 25) u85 85) u89 89)⟩,⟨Z703,Z2315,(R u81 Z4070 81),Z703⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u81 Z4490 81),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u96 Z1644 96),Z3147,(R (R Z6190 u25 25) u89 89),(R u96 Z1644 96)⟩⟩,⟨⟨Z475,(R u112 Z2065 112),Z3761,(R (R (R Z7585 u25 25) u83 83) u89 89)⟩,⟨Z774,(R u48 Z2361 48),(R u81 Z4154 81),Z774⟩,⟨(R u96 Z1457 96),(R u49 Z2898 49),(R (R u81 Z4574 81) u120 120),(R u96 Z1457 96)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R u119 Z3252 119),(R (R Z6501 u25 25) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨Z247,Z1873,Z3434,(R (R (R Z7107 u25 25) u85 85) u89 89)⟩,⟨Z606,Z2198,Z3876,Z606⟩,⟨(R (R Z1068 u5 5) u17 17),(R u112 Z2429 112),(R u81 Z4346 81),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u96 Z1546 96),Z3015,(R u81 Z4706 81),(R u96 Z1546 96)⟩⟩,⟨⟨Z309,Z1963,Z3566,(R (R (R (R Z7321 u25 25) u75 75) u83 83) u89 89)⟩,⟨Z654,(R u112 Z2273 112),(R u81 Z4014 81),Z654⟩,⟨Z1307,(R u112 Z2481 112),(R u81 Z4438 81),Z1307⟩,⟨(R u96 Z1599 96),Z3101,Z5068,(R u96 Z1599 96)⟩⟩,⟨⟨Z386,(R u119 Z2022 119),Z3665,(R (R Z7441 u25 25) u89 89)⟩,⟨Z721,(R u105 Z2332 105),(R u81 Z4090 81),Z721⟩,⟨(R u32 Z1418 32),(R u118 Z2780 118),(R u81 Z4510 81),(R u32 Z1418 32)⟩,⟨(R u96 Z1648 96),(R (R Z3157 u117 117) u121 121),(R (R Z6350 u82 82) u83 83),(R u96 Z1648 96)⟩⟩,⟨⟨Z501,(R Z2079 u120 120),Z3769,(R (R (R Z7635 u25 25) u85 85) u89 89)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2376 112),(R (R u81 Z4174 81) u120 120),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1486,Z2959,(R u81 Z4618 81),Z1486⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R u48 (R u32 Z3280 32) 48),Z6536,(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨Z267,Z1899,Z3456,(R (R (R Z7204 u25 25) u82 82) u89 89)⟩,⟨Z618,(R u105 Z2218 105),Z3883,Z618⟩,⟨Z1148,(R u112 Z2433 112),(R u81 Z4378 81),Z1148⟩,⟨(R u96 Z1556 96),Z3044,(R u81 Z4722 81),(R u96 Z1556 96)⟩⟩,⟨⟨Z334,Z1972,Z3619,(R (R (R Z7344 u25 25) u75 75) u89 89)⟩,⟨(R Z667 u73 73),(R u112 Z2280 112),(R u81 Z4038 81),(R Z667 u73 73)⟩,⟨(R (R Z1354 u82 82) u89 89),(R u49 Z2496 49),(R u81 Z4458 81),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u96 Z1603 96),Z3117,Z5263,(R u96 Z1603 96)⟩⟩,⟨⟨Z401,(R u48 Z2032 48),Z3680,(R (R (R Z7513 u25 25) u82 82) u89 89)⟩,⟨Z745,(R u105 Z2338 105),(R u81 Z4110 81),Z745⟩,⟨(R u32 Z1432 32),(R u119 Z2833 119),(R u81 Z4526 81),(R u32 Z1432 32)⟩,⟨(R u96 Z1652 96),Z3191,(R Z6370 u82 82),(R u96 Z1652 96)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z3828,(R (R Z7688 u25 25) u89 89)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2386 112),(R u81 Z4206 81),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1513 u85 85) u89 89),Z2984,(R u81 Z4642 81),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z1791 u3 3) u33 33),(R u112 (R u96 Z3306 96) 112),(R (R (R Z6818 u25 25) u85 85) u89 89),(R (R Z1791 u3 3) u33 33)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12363 ok12363)
