import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s34050 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3260783) (lf 1098969576328986662) (lf 1204363)) (node (lf 6936768500368374268044) (lf 9371873817837565493278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028197556295) (lf 1157540562351046668) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058063) (lf 1071933684510261260) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955787) (lf 7822203192758487072784) (lf 113810124955787) (lf 113810124955787)) (node (lf 133053390684306) (lf 9371873825534146887724) (lf 133053390684306) (lf 133053390684306)) (node (lf 102762974726248130400632852) (lf 141297311350806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310192311) (lf 9224110705267177717774) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 828750302635278472) (lf 7896134288639582126104) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124085) (lf 8043744286519220420662) (lf 4094124085) (lf 4094124085)) (node (lf 6107586635) (lf 1071965573770756166) (lf 6107586635) (lf 6107586635)) (node (lf 140204578889919) (lf 1098993765584617492) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 100067236446375) (lf 9371846795140289593372) (lf 100067236446375) (lf 100067236446375)) (node (lf 1630279) (lf 9372026966613175435342) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 6051207670890045292552) (lf 1810649) (lf 1810649)) (node (lf 3162411) (lf 8781397866791225835556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 9076707904856236048426) (lf 40134926082057)) (node (lf 105015105904807) (lf 7379481348182792060968) (lf 105015105904807) (lf 105015105904807)) (node (lf 131406606491847) (lf 765700456868823054) (lf 131406606491847) (lf 131406606491847)) (node (lf 13577380161132323012656) (lf 7748380185467472363532) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072140) (lf 8043708236831480463376) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11437260579666835849238) (lf 8043618181331607306286) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65427317907479) (lf 1157540563961659428) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812229816) (lf 909805197034340366) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6241624093) (lf 6641539521041959993372) (lf 6241624093) (lf 6241624093)) (node (lf 12684992669) (lf 9298077849736501100602) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 1126010968322555978) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 6272640665065582018582) (lf 2105593) (lf 2105593))) (node (node (lf 101716168335497) (lf 9298140883638609985564) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 9150666044325327929434) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 958501) (lf 9002749773083725561864) (lf 958501) (lf 958501)) (node (lf 3522871) (lf 9002902910864219226148) (lf 3522871) (lf 3522871)))) (node (node (node (lf 909820592747806859) (lf 3506557) (lf 8781596043866528170054) (lf 909820592747806859)) (node (lf 1450033) (lf 8855274917277769089064) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 1157562552718147598) (lf 7583965257) (lf 7583965257)) (node (lf 1990867) (lf 9002956940865608237068) (lf 1990867) (lf 1990867))) (node (node (lf 46732801155093) (lf 9371648634557661675544) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 7896161322331974303790) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1157536166049300518) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578857179) (lf 891795194289242132) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 86441664369572614550765582) (lf 8043537106642709839900) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 9372026955618059157562) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 137449758998632) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 7453376400973216923670) (lf 3440913) (lf 3440913))) (node (node (lf 102815948431499) (lf 6862972508620426952734) (lf 102815948431499) (lf 102815948431499)) (node (lf 113813212455051) (lf 725162012505718792) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129453998121) (lf 7748524298456525225992) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162443) (lf 1125990074984235044) (lf 3162443) (lf 3162443)))) (node (node (node (lf 918820095555379338) (lf 5829873768000938803216) (lf 1126010965705162826) (lf 918820095555379338)) (node (lf 11879653521) (lf 9371900844932887904296) (lf 11879653521) (lf 11879653521)) (node (lf 185823505580115) (lf 141303619682324) (lf 185823505580115) (lf 185823505580115)) (node (lf 2023543) (lf 7453160223793056235534) (lf 2023543) (lf 2023543))) (node (node (lf 118208171548823) (lf 7895981166252251250712) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622837) (lf 9371864822732938641460) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 1157540564364312618) (lf 14564384981) (lf 14564384981)) (node (lf 16980599029) (lf 1107976775717404692) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319057) (lf 6862999529118679597084) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 9371927886321861476428) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 630578721601978376) (lf 14967070879) (lf 14967070879)) (node (lf 3277083) (lf 9076743922658138800150) (lf 3277083) (lf 3277083))) (node (node (lf 11068316686594672508964) (lf 9297978755151535980574) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14027432139) (lf 1157560353292206088) (lf 14027432139) (lf 14027432139)) (node (lf 16174915757) (lf 1098953083654569992) (lf 16174915757) (lf 16174915757)) (node (lf 3391829) (lf 8781541983078813581350) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 319497) (lf 3441009) (lf 9076897053841562697766) (lf 319497)) (node (lf 61026049810471) (lf 8855401012569777553438) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300615) (lf 1098966829160628236) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 7453160222693544607756) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 927828394321764490) (lf 9371729694952907980816) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11363716799950966136868) (lf 9372026947921477763116) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134705007206611) (lf 1157559254720086038) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957968232630) (lf 7748380186566983991310) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 3959676957) (lf 7896161310237346398232) (lf 3959676957) (lf 3959676957)) (node (lf 4094074909) (lf 8855419040162426601526) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139091) (lf 1107994370789785670) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099734106334) (lf 137447141605396) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 126456052433063) (lf 8043708243428550230044) (lf 126456052433063) (lf 126456052433063)) (node (lf 1468220762757857351) (lf 9298122900026426048596) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 7748308125674411048968) (lf 1777873) (lf 1777873)) (node (lf 3309867) (lf 7305676355290286866468) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 1071950177185366058) (lf 110512261243017)) (node (lf 131404458746027) (lf 8043564134837543878696) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092566125297862) (lf 909815644944941070) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194289) (lf 7305676342096147333132) (lf 16175194289) (lf 16175194289))) (node (node (lf 114908697059469) (lf 9371927853336512643088) (lf 114908697059469) (lf 114908697059469)) (node (lf 16577405111) (lf 7600959373956556062766) (lf 16577405111) (lf 16577405111)) (node (lf 119311441748119) (lf 1157555957124677668) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979483) (lf 945833994053369870) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120957017759884) (lf 7526983236581629083676) (lf 120957017759884) (lf 120957017759884)) (node (lf 1564735) (lf 8855364999165921312826) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1157555960211685458) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 8781397859094644441110) (lf 3416479) (lf 3416479))) (node (node (lf 828759099802173604) (lf 9372080982320913285148) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13490512009) (lf 9372063002007264231514) (lf 13490512009) (lf 13490512009)) (node (lf 16577781959) (lf 7305658325498614562824) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 909817291662245924) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217707533) (lf 3408255) (lf 1071965570348154950) (lf 42334217707533)) (node (lf 7583703087) (lf 7600959370658021179432) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 91270269943828) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 9003083041655174840332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1243039680132513813) (lf 7379409281792660979736) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8120639543) (lf 8043744282121173909550) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 141298385092646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372081034555501134042) (lf 1107967979624251412) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 999887088878010510) (lf 7895981168451274506268) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 17114325175) (lf 9150512912042392404040) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 1108016361022341230) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 9002902903167637831702) (lf 3178773) (lf 3178773))) (node (node (lf 129205167055019) (lf 8043564129339985739806) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 765700456466169864) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925323) (lf 7748542312855034740744) (lf 1925323) (lf 1925323)) (node (lf 3293515) (lf 9076897052742051069988) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1171471) (lf 7600761199080276983824) (lf 9224480033421971603530) (lf 1171471)) (node (lf 12282405011) (lf 8855419032465845207080) (lf 12282405011) (lf 12282405011)) (node (lf 133605361361107) (lf 738678859641421846) (lf 133605361361107) (lf 133605361361107)) (node (lf 69826975031351) (lf 9002686725987477143566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782210711) (lf 7895990173451506008088) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 9372026952319524274228) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 1098971778372239402) (lf 14564368585) (lf 14564368585)) (node (lf 16980549821) (lf 909835981346619412) (lf 16980549821) (lf 16980549821))) (node (node (lf 98967590600869) (lf 9297978754052024352796) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515697) (lf 7896161339924160348238) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 6124958618387998687240) (lf 17114587343) (lf 17114587343)) (node (lf 3473693) (lf 1107967979624923158) (lf 3473693) (lf 3473693))) (node (node (lf 97318390292645) (lf 7822257243650597011486) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738507) (lf 88520081440780) (lf 14832738507) (lf 14832738507)) (node (lf 131957100478636) (lf 9224443968341068857352) (lf 131957100478636) (lf 131957100478636)) (node (lf 3359063) (lf 7748542329347709157414) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 581647) (lf 3539313) (lf 891806191687614506) (lf 581647)) (node (lf 91276186993368266130636814) (lf 9150566932148176764958) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858267791) (lf 88520215658510) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407143362735) (lf 6125057699778824273932) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1187857) (lf 8043618164838932889616) (lf 1187857) (lf 1187857)) (node (lf 12685058213) (lf 7822230230848925761582) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269854716114) (lf 1157562553255018518) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2039929) (lf 9224119712466432475150) (lf 2039929) (lf 2039929))) (node (node (lf 155037179559964) (lf 9298122867041077215256) (lf 155037179559964) (lf 155037179559964)) (node (lf 8389107741) (lf 9372026953419035902006) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356811) (lf 111061479784522) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881518900173848766) (lf 7305649325995941199894) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57727112241189) (lf 8043735265026314502172) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023109831) (lf 9150566962934502342742) (lf 127008023109831) (lf 127008023109831)) (node (lf 1712289) (lf 9076473698983914684424) (lf 1712289) (lf 1712289)) (node (lf 3506477) (lf 8781415881189735350308) (lf 3506477) (lf 3506477)))) (node (node (node (lf 109962438312073) (lf 3277179) (lf 9003083058147849257002) (lf 109962438312073)) (node (lf 131403384938639) (lf 9371729708147047514152) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 88520216346638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 891789699013197836) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252850316) (lf 5829873772398985314328) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292311) (lf 9371846805035894243374) (lf 12819292311) (lf 12819292311)) (node (lf 135804653068499) (lf 1157560355171254308) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702429936701104218) (lf 1098956382189453326) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1302559) (lf 8043492070646436053020) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 8043744288718243676218) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1126015366369067090) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 7305676347593705472022) (lf 3547567) (lf 3547567))) (node (node (lf 828759099802157192) (lf 7895963155152276619294) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14564270217) (lf 9372081032898448162936) (lf 14564270217) (lf 14564270217)) (node (lf 8121098345) (lf 8781397851398063046664) (lf 8121098345) (lf 8121098345)) (node (lf 3547567) (lf 9224281854147646013476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95117487743115) (lf 3539327) (lf 9003083073541012045894) (lf 95117487743115)) (node (lf 7583703057) (lf 9371864816135868874792) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 108862456250388) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 747675606019375118) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47830836387863) (lf 8043492068447412797464) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 9371909855430677545006) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 1157559255793827878) (lf 5973401685) (lf 5973401685)) (node (lf 9298289549712696230074) (lf 90166933094420) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1318945) (lf 6715398554930970476572) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 9298122893429356281928) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 1157560360539963508) (lf 8523604055) (lf 8523604055)) (node (lf 3375385) (lf 909809595080851478) (lf 3375385) (lf 3375385))) (node (node (lf 1053937981860438154) (lf 8043591150937750011934) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1053962173263995018) (lf 945844441561317384) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16040943787) (lf 9076707886164538376200) (lf 16040943787) (lf 16040943787)) (node (lf 3490125) (lf 7453250308979743342630) (lf 3490125) (lf 3490125)))) (node (node (node (lf 43432789811215) (lf 6862900443329807499280) (lf 9224471030620763357266) (lf 43432789811215)) (node (lf 16308936851) (lf 9150666016837537234984) (lf 16308936851) (lf 16308936851)) (node (lf 981902380739747986) (lf 765700457405693974) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204444672231) (lf 6272631653468280750094) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 963870386419859607) (lf 7822239225953552613400) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107371) (lf 9297996782744185028662) (lf 12685107371) (lf 12685107371)) (node (lf 14564270233) (lf 1125993376136511530) (lf 14564270233) (lf 14564270233)) (node (lf 69827243728959) (lf 945866977925742612) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1368103) (lf 7822257242551085383708) (lf 1368103) (lf 1368103)) (node (lf 2105521) (lf 9298122896727891165262) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 639585920856735752) (lf 761945) (lf 761945)) (node (lf 3408159) (lf 9076897045045469675542) (lf 3408159) (lf 3408159))) (node (node (lf 11611234469) (lf 9297996769550045495326) (lf 11611234469) (lf 11611234469)) (node (lf 1810637) (lf 738678858970333196) (lf 1810637) (lf 1810637)) (node (lf 69826572574799) (lf 5534662810227242549260) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408225) (lf 9076707902657212792870) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1122313) (lf 3277175) (lf 9224263843047671382058) (lf 1122313)) (node (lf 131403519221931) (lf 9372026940224896368670) (lf 131403519221931) (lf 131403519221931)) (node (lf 113813078204559) (lf 738678859104550926) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762365821102) (lf 8781388846397831544844) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 44531361898505) (lf 9298059812248247402512) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460773) (lf 7896026214343152943150) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641470487) (lf 891802896977936420) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955258445145505848) (lf 7748524301755060109326) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946329101) (lf 9372062965723380514840) (lf 1946329101) (lf 1946329101)) (node (lf 16980091067) (lf 9150485882748046737466) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967399051474) (lf 1098989370558283850) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056889) (lf 8781388851895389683734) (lf 1056889) (lf 1056889))) (node (node (lf 97318121824421) (lf 9298122869240100470812) (lf 97318121824421) (lf 97318121824421)) (node (lf 126458200178887) (lf 9372026971011221946454) (lf 126458200178887) (lf 126458200178887)) (node (lf 1990891) (lf 7453223270889304653832) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 7453376408669798318116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624254603) (lf 3391869) (lf 9002920943954426413126) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 9297978760649094119464) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965263) (lf 1098966829294845966) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 8781559983183671934988) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 6862891440528599253016) (lf 14161207443) (lf 14161207443)) (node (lf 16577388695) (lf 8855364992568851546158) (lf 16577388695) (lf 16577388695)) (node (lf 135804116164759) (lf 1157518573862993958) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204713140411) (lf 9076897040647423164430) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 6375596047) (lf 9371657643955939688476) (lf 6375596047) (lf 6375596047)) (node (lf 8523341871) (lf 9150566947541339553850) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 134151224066152) (lf 16980353243) (lf 16980353243)) (node (lf 3260685) (lf 8781415873493153955862) (lf 3260685) (lf 3260685))) (node (node (lf 163831125213227) (lf 8043555122140730982430) (lf 163831125213227) (lf 163831125213227)) (node (lf 181424653697099) (lf 1157502079175065608) (lf 181424653697099) (lf 181424653697099)) (node (lf 8121032745) (lf 8781415865796572561416) (lf 8121032745) (lf 8121032745)) (node (lf 3424585) (lf 9076743930354720194596) (lf 3424585) (lf 3424585)))) (node (node (node (lf 112711552835723) (lf 7600743184681767469072) (lf 945866979402203210) (lf 112711552835723)) (node (lf 16174686383) (lf 9150512894450206359592) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 141301337702420) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863540) (lf 6051207674188580175886) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 47832447049751) (lf 6715371531134182948888) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 9372026949020989390894) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 1157562554328760358) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227619388) (lf 909818389160312852) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 270353) (lf 8855220867485170778140) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 9371927884122838220872) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 6124949611188743929864) (lf 8523603999) (lf 8523603999)) (node (lf 3490073) (lf 9224281846451064619030) (lf 3490073) (lf 3490073))) (node (node (lf 26941055131685) (lf 7822239229252087496734) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052440094493458444) (lf 1157555955245629448) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980467885) (lf 9002956938666584981512) (lf 16980467885) (lf 16980467885)) (node (lf 3277139) (lf 9002776811174164250662) (lf 3277139) (lf 3277139)))) (node (node (node (lf 87420906365067) (lf 8043492064049366286352) (lf 1126034055449444456) (lf 87420906365067)) (node (lf 16308986003) (lf 9297978762848117375020) (lf 16308986003) (lf 16308986003)) (node (lf 1744981) (lf 909815645481811990) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 738668411193950222) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107210772) (lf 9297978751853001097240) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001528610987) (lf 9298086854736732602422) (lf 138001528610987) (lf 138001528610987)) (node (lf 6376087635) (lf 945864784204152902) (lf 6376087635) (lf 6376087635)) (node (lf 115457138711704186097745982) (lf 1107996566926999572) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 100617059377319) (lf 9297996768450533867548) (lf 100617059377319) (lf 100617059377319)) (node (lf 14228750536) (lf 9298140911126400680014) (lf 14228750536) (lf 14228750536)) (node (lf 1827033) (lf 747672307484491784) (lf 1827033) (lf 1827033)) (node (lf 3178789) (lf 7305658340891777351716) (lf 3178789) (lf 3178789))) (node (node (lf 11879686285) (lf 7896134291938117009438) (lf 11879686285) (lf 11879686285)) (node (lf 44535523139655) (lf 765700456734605324) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648386740367253550) (lf 7305550241306580729868) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3514795) (lf 9002956955159259398182) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1196170) (lf 3285391) (lf 1107976775717945382) (lf 1196170)) (node (lf 1433647) (lf 7896161313535881281566) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 141296640262156) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192058031) (lf 1107962482066096140) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113811198697611) (lf 7895990169053459496976) (lf 113811198697611) (lf 113811198697611)) (node (lf 133053390700690) (lf 7896161321232462676012) (lf 133053390700690) (lf 133053390700690)) (node (lf 12544308438262711230484) (lf 1071945232067444758) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 135805189939383) (lf 6272640660667535507470) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 972878685320454294) (lf 8855364980474223640600) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124077) (lf 8855401025763917086774) (lf 4094124077) (lf 4094124077)) (node (lf 8255135827) (lf 1157555959406379078) (lf 8255135827) (lf 8255135827)) (node (lf 140204578824415) (lf 130849266532372) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1035927981531660455) (lf 8043699236229295472668) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 47834058006599) (lf 9372062995410194464846) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810641) (lf 6124994647185017716744) (lf 1810641) (lf 1810641)) (node (lf 3195179) (lf 9002758795676143108132) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 9224281857446180896810) (lf 92919001391241)) (node (lf 96218744414351) (lf 7600842277067709333544) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 1157518572252381198) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991730552880) (lf 747674510937079820) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 9371873810140984098832) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 8855274920576303972398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 90170758856740) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315055288) (lf 8781559984283183562766) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51131384569877) (lf 6715326497336932417564) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091053) (lf 9371864826031473524794) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 1157562556744679498) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 7305658333195195957270) (lf 2105585) (lf 2105585))) (node (node (lf 97318121808009) (lf 9371927859933582409756) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101532535098593320968) (lf 9298239996915272777818) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16577847527) (lf 9076536749378697986056) (lf 16577847527) (lf 16577847527)) (node (lf 3350935) (lf 9076689887159191650340) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3539325) (lf 9002956972751445442630) (lf 1155085)) (node (lf 3288719405) (lf 9150422822457658785832) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 141297310679060) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 9076743917160580661260) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 6198817661073102192664) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 9150539919346505515054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 945847192018108454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578791611) (lf 909809593067159572) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 105014031999119) (lf 9371702679952213475356) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325179) (lf 9298276008120105762874) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 141304022384744) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 7748524306153106620438) (lf 3457297) (lf 3457297))) (node (node (lf 129205167038635) (lf 7600842271570151194654) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 1157507576733286408) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500509225) (lf 891787499989942280) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195211) (lf 9003083054849314373668) (lf 3195211) (lf 3195211)))) (node (node (node (lf 918828891648401546) (lf 6346382602065745772560) (lf 9003083075740035301450) (lf 918828891648401546)) (node (lf 16174686377) (lf 8855401018067335692328) (lf 16174686377) (lf 16174686377)) (node (lf 185823505596499) (lf 141303753916436) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827109511255) (lf 7748308128972945932302) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782161559) (lf 6715398552731947221016) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416524441) (lf 8855364995867386429492) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 93469293740074) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245757) (lf 891806189405683732) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1351717) (lf 8043591149838238384156) (lf 1351717) (lf 1351717)) (node (lf 1548465) (lf 9372026965513663807564) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 9002641686692668473352) (lf 14967038159) (lf 14967038159)) (node (lf 3293467) (lf 9224317875248083648534) (lf 3293467) (lf 3293467))) (node (node (lf 11068316686594672508940) (lf 9371765731446508404766) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14832738507) (lf 1157562552315494408) (lf 14832738507) (lf 14832738507)) (node (lf 16980222125) (lf 1107960283043528712) (lf 16980222125) (lf 16980222125)) (node (lf 3424597) (lf 9002902911963730853926) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 581641) (lf 3457393) (lf 9224471006431507546150) (lf 581641)) (node (lf 61027123585067) (lf 9298122870339612098590) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967755) (lf 1157559254048997388) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 675616916899020812) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927837190414786698) (lf 7822239221555506102288) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11363716799950966136852) (lf 9372062976718496792620) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16443416787) (lf 1107974029086474262) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 747675610448707598) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107160605) (lf 9371900836136794882072) (lf 6107160605) (lf 6107160605)) (node (lf 8389107765) (lf 9150566945342316298294) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 1157560357452955718) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099734106302) (lf 1108016358136594452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1384489) (lf 9298086840443081441308) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 9371909876321398472788) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 675614717875765256) (lf 2105561) (lf 2105561)) (node (lf 3326251) (lf 7453250307880231714852) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92369178460297) (lf 3187075) (lf 1098971775352242218) (lf 92369178460297)) (node (lf 131403384971407) (lf 8855220874082240544808) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 1157536164438687758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16174948529) (lf 765688909446594572) (lf 16174948529) (lf 16174948529))) (node (node (lf 97316511015049) (lf 9372026932528314974224) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107859607) (lf 7896107279136445759534) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 1098968479837356068) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979451) (lf 8781596013080202592270) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120958896832669) (lf 7600770212876601507868) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228341815) (lf 9298086856935755857978) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 1098993768604794962) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 9002758787979561713686) (lf 3449251) (lf 3449251))) (node (node (lf 792726454291169416) (lf 6346436652957855711262) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912455614601) (lf 9372081016405773746266) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 7453232278088559411208) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 8781559996377811468324) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1207006483456327693) (lf 3441023) (lf 1098987168515031110) (lf 1207006483456327693)) (node (lf 3288702993) (lf 8855337967672552390696) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 141298384551956) (lf 16174948559) (lf 16174948559)) (node (lf 8389566549) (lf 9076870017950147264524) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 7600770210677578252312) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 8855401021365870575662) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 1071947981584711718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034555501134010) (lf 747687700647411732) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 999903581619609750) (lf 8043555121041219354652) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819226783) (lf 9371873840927309676616) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 1157560360137310318) (lf 8523604059) (lf 8523604059)) (node (lf 3227925) (lf 9076689879462610255894) (lf 3227925) (lf 3227925))) (node (node (lf 129205167022219) (lf 8855220868584682405918) (lf 129205167022219) (lf 129205167022219)) (node (lf 1053962173398221003) (lf 891801246032773128) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925291) (lf 909801898499457032) (lf 1925291) (lf 1925291)) (node (lf 3342667) (lf 9224471005331995918372) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2080514063) (lf 7822122127965194256400) (lf 1071972167417921618) (lf 2080514063)) (node (lf 16308953269) (lf 9150566937645734903848) (lf 16308953269) (lf 16308953269)) (node (lf 120410819158163) (lf 1157515274254319638) (lf 120410819158163) (lf 120410819158163)) (node (lf 1684415537923153974) (lf 9076473702282449567758) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 819742003801809042) (lf 8855220865286147522584) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094124075) (lf 9372080995515052818484) (lf 4094124075) (lf 4094124075)) (node (lf 16711885013) (lf 1157559256062263338) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345000124) (lf 945864778902454292) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11544101029) (lf 9371765730346996776988) (lf 11544101029) (lf 11544101029)) (node (lf 1515681) (lf 8043744299713359953998) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 6272532570977943535624) (lf 14966972575) (lf 14966972575)) (node (lf 3490077) (lf 1125982378402840598) (lf 3490077) (lf 3490077))) (node (node (lf 11879686315) (lf 8043618172535514284062) (lf 11879686315) (lf 11879686315)) (node (lf 13758980237) (lf 141296639574028) (lf 13758980237) (lf 13758980237)) (node (lf 138554170245292) (lf 9076897037348888281096) (lf 138554170245292) (lf 138554170245292)) (node (lf 3424599) (lf 909818391173873702) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 319511) (lf 3211639) (lf 8781541985277836836906) (lf 319511)) (node (lf 91277957943850287122137102) (lf 9298140884738121613342) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 141296773791758) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 7305649320498383061004) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9346855575561) (lf 7600959357463881646096) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443220149) (lf 9371756733043346669614) (lf 16443220149) (lf 16443220149)) (node (lf 1761367) (lf 747687708901818404) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 7748398200965493506062) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 155037179789340) (lf 9371909843336049639448) (lf 155037179789340) (lf 155037179789340)) (node (lf 12685107381) (lf 9372062982216054931510) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 141300801011786) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 7453223278585886048278) (lf 2105473) (lf 2105473))) (node (node (lf 57727112241161) (lf 9371900838335818137628) (lf 57727112241161) (lf 57727112241161)) (node (lf 117661570236615) (lf 9298140915524447191126) (lf 117661570236615) (lf 117661570236615)) (node (lf 9445732885817342951584) (lf 6125057697579801018376) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408175) (lf 9002776810074652622884) (lf 3408175) (lf 3408175)))) (node (node (node (lf 900812294652559497) (lf 3309947) (lf 7748542346939895201862) (lf 900812294652559497)) (node (lf 131404458745999) (lf 7822239234749645635624) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 141296774479886) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 9002902897670079692812) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252850312) (lf 6346382606463792283672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577454263) (lf 7822347324439237607470) (lf 16577454263) (lf 16577454263)) (node (lf 122609976631447) (lf 1125990077601628196) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702429936701104186) (lf 1107963581578412046) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 2080563215) (lf 8855148809891132719132) (lf 2080563215) (lf 2080563215)) (node (lf 4228309023) (lf 9298122885732774887482) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1157562557281550418) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 7453250300183650320406) (lf 3383707) (lf 3383707))) (node (node (lf 1400875) (lf 9297915704756752678942) (lf 1400875) (lf 1400875)) (node (lf 972891882211819656) (lf 90170759061540) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7584161865) (lf 9002758780282980319240) (lf 7584161865) (lf 7584161865)) (node (lf 3211591) (lf 945846088681275428) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112709673787531) (lf 5829855753602429288464) (lf 9076897071433748742214) (lf 112709673787531)) (node (lf 11879702701) (lf 7822347321140702724136) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 141300532297748) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 765690004797292558) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3691192343) (lf 8855148807692109463576) (lf 3691192343) (lf 3691192343)) (node (lf 8120639513) (lf 9298140893534214635566) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 1107976778603741222) (lf 8120901719) (lf 8120901719)) (node (lf 9372076526007534436538) (lf 1071946878649925652) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 270367) (lf 7600842270470639566876) (lf 270367) (lf 270367)) (node (lf 466993) (lf 8855419050058031251528) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 1126034058066739316) (lf 6376054815) (lf 6376054815)) (node (lf 3408153) (lf 8781559988681230073878) (lf 3408153) (lf 3408153))) (node (node (lf 1053944578930204810) (lf 6863008537417445982238) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1053962173398212746) (lf 88519813693448) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846250187) (lf 9224281838754483224584) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 7748398214159633039398) (lf 3162451) (lf 3162451)))) (node (node (node (lf 43433863553039) (lf 7600770206279531741200) (lf 1099009158747635816) (lf 43433863553039)) (node (lf 12550856851) (lf 9372026945722454507560) (lf 12550856851) (lf 12550856851)) (node (lf 1089988771796639890) (lf 1157518572789252118) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204444672183) (lf 7305649321597894688782) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 963870386419851410) (lf 7896026202248525037592) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16845873339) (lf 9371846809433940754486) (lf 16845873339) (lf 16845873339)) (node (lf 16711884953) (lf 1157562554597195818) (lf 16711884953) (lf 16711884953)) (node (lf 69827243663455) (lf 111057654333460) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 30239724216359) (lf 8043618171436002656284) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105505) (lf 9371909873022863589454) (lf 2105505) (lf 2105505)) (node (lf 729169) (lf 8781289765007005958152) (lf 729169) (lf 729169)) (node (lf 3440927) (lf 9224470997635414523926) (lf 3440927) (lf 3440927))) (node (node (lf 12684992683) (lf 9371783745845017919518) (lf 12684992683) (lf 12684992683)) (node (lf 14832738445) (lf 1157515273583230988) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574767) (lf 6051171644292049518604) (lf 69826572574767) (lf 69826572574767)) (node (lf 3440993) (lf 9224281855247157641254) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 22541666230281) (lf 3309943) (lf 909820590197129258) (lf 22541666230281)) (node (lf 97318524477583) (lf 9372080983420424912926) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491851) (lf 1157515273717448718) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762097385646) (lf 9076536751577721241612) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 44531361882121) (lf 9371846788543219826704) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675520925860) (lf 9150404811357684154414) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426781003847) (lf 891802894830452772) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 891790798524825614) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 4093878293) (lf 9372080980121890029592) (lf 4093878293) (lf 4093878293)) (node (lf 12685058221) (lf 9298059835337991585850) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967399051466) (lf 1157559258209747018) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056881) (lf 9002749780780306956310) (lf 1056881) (lf 1056881))) (node (node (lf 101716168335525) (lf 9371909845535072895004) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 9298276023513268551766) (lf 1646665) (lf 1646665)) (node (lf 16242262246) (lf 7748371176069194350600) (lf 16242262246) (lf 16242262246)) (node (lf 3359031) (lf 7748524313849688014884) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11476787339) (lf 3416479) (lf 9076707920249398837318) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 9371765736944066543656) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465169) (lf 1157559254183215118) (lf 5436465169) (lf 5436465169)) (node (lf 2023667) (lf 9002920912068589207564) (lf 2023667) (lf 2023667))) (node (node (lf 1728659) (lf 7600761203478323494936) (lf 1728659) (lf 1728659)) (node (lf 105015642742935) (lf 9150512897748741242926) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 891803996489564198) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067229371) (lf 9224470993237368012814) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 6375858207) (lf 6346436651858344083484) (lf 6375858207) (lf 6375858207)) (node (lf 8523341855) (lf 9298140900131284402234) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 141303619682408) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 9002776802378071228438) (lf 3293453) (lf 3293453))) (node (node (lf 163831125229611) (lf 9297933719155262193694) (lf 163831125229611) (lf 163831125229611)) (node (lf 181425459003467) (lf 725157614459142152) (lf 181425459003467) (lf 181425459003467)) (node (lf 7047028777) (lf 9002776794681489833992) (lf 7047028777) (lf 7047028777)) (node (lf 3457353) (lf 9224317882944665042980) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112711552868493) (lf 7822104113566684741648) (lf 9002956974950468698186) (lf 112711552868493)) (node (lf 11879686313) (lf 9298086847040151207976) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 17247830036) (lf 1728595) (lf 1728595)) (node (lf 1117027414004367540) (lf 6124994650483552600078) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 100615582834835) (lf 7895963151853741735960) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622839) (lf 9372062977818008420398) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 891806195512819754) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 945847186716147732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319071) (lf 9150368772665060474908) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 9372026963314640552008) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 7305541231908302716936) (lf 14967070935) (lf 14967070935)) (node (lf 3522841) (lf 945838392099880982) (lf 3522841) (lf 3522841))) (node (node (lf 33538124898341) (lf 8043600158137004769310) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249052440094493458444) (lf 1098966828892192776) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15772262573) (lf 9076743914961557405704) (lf 15772262573) (lf 15772262573)) (node (lf 3293523) (lf 7453376409769309945894) (lf 3293523) (lf 3293523)))) (node (node (node (lf 96216999387275) (lf 6420241635954756255760) (lf 1126035154961088616) (lf 96216999387275)) (node (lf 102266796671122) (lf 8043618180232095678508) (lf 102266796671122) (lf 102266796671122)) (node (lf 48933972369429) (lf 945844442500841494) (lf 48933972369429) (lf 48933972369429)) (node (lf 135805995245751) (lf 8781388847497343172622) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 84628054252200188107210760) (lf 9371765728147973521432) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845856939) (lf 9371873831031705026614) (lf 16845856939) (lf 16845856939)) (node (lf 6376087627) (lf 1157540566243360838) (lf 6376087627) (lf 6376087627)) (node (lf 115457138711701987074490430) (lf 1126010965704917012) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 127005338443943) (lf 9371783744745506291740) (lf 127005338443943) (lf 127005338443943)) (node (lf 1671368) (lf 9371927887421373104206) (lf 1671368) (lf 1671368)) (node (lf 1827025) (lf 945830694041583624) (lf 1827025) (lf 1827025)) (node (lf 3211559) (lf 7453232293481722200100) (lf 3211559) (lf 3211559))) (node (node (lf 12684992677) (lf 8043708244528061857822) (lf 12684992677) (lf 12684992677)) (node (lf 61028331806795) (lf 1157518572118163468) (lf 61028331806795) (lf 61028331806795)) (node (lf 1648379043718479918) (lf 7453124193896525578252) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3539297) (lf 9076743931454231822374) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 122889) (lf 3309935) (lf 1125991174495862822) (lf 122889)) (node (lf 61026184060971) (lf 8043735266125826129950) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028197556239) (lf 1071945231396356108) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 6124994649384040972300) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113811198828687) (lf 8043564121643404345360) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 9298122878036193493036) (lf 1482805) (lf 1482805)) (node (lf 14564368595) (lf 1157555956185153558) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957968363734) (lf 7305658328797149446158) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7969822190145161576584) (lf 9298086838244058185752) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 9150548930943806783542) (lf 4094124061) (lf 4094124061)) (node (lf 8255135819) (lf 1098987171535028294) (lf 8255135819) (lf 8255135819)) (node (lf 140204578824383) (lf 134148204068884) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 126455515512999) (lf 9371864809538799108124) (lf 126455515512999) (lf 126455515512999)) (node (lf 5302198343) (lf 9372081009808703979598) (lf 5302198343) (lf 5302198343)) (node (lf 2105565) (lf 7305586267904576503816) (lf 2105565) (lf 2105565)) (node (lf 3244331) (lf 9076545771971115532324) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187435657) (lf 3473785) (lf 945849387216158762) (lf 110511187435657)) (node (lf 131403384971431) (lf 7822203205952626606120) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532684431) (lf 891801246435426318) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161131920359472) (lf 9002758782482003574796) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907429036952849055752) (lf 9371900831738748370960) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639143) (lf 9297996778346138517550) (lf 12416639143) (lf 12416639143)) (node (lf 103367511432038939215052822) (lf 141298250874916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410180837560) (lf 9002920913168100835342) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85837127663781805736230924) (lf 6862900449926877265948) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 7896134307331279798330) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 115459526295634) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 7748380190965030502422) (lf 3318163) (lf 3318163))) (node (node (lf 101716168319113) (lf 9372026939125384740892) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399367) (lf 9372026973210245202010) (lf 14027399367) (lf 14027399367)) (node (lf 16040911047) (lf 9224110701968642834440) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 9224263839749136498724) (lf 3375425) (lf 3375425)))) (node (node (node (lf 24740957921293) (lf 3359103) (lf 9076743949046417866822) (lf 24740957921293)) (node (lf 3288719401) (lf 9297996775047603634216) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 90170758299668) (lf 7583965201) (lf 7583965201)) (node (lf 8389599349) (lf 1071933684510949388) (lf 8389599349) (lf 8389599349))) (node (node (lf 1243022086335823893) (lf 6420178589958019465240) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825655849) (lf 9298113871936450363438) (lf 3825655849) (lf 3825655849)) (node (lf 8191327264458147414166) (lf 1157540564095877158) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578660539) (lf 945838390622994452) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218043535) (lf 6420241642551826022428) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292335) (lf 9372062984415078187066) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 1099009161767583854) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 891795196571336726) (lf 3490065) (lf 3490065))) (node (node (lf 129204227498123) (lf 7822203200455068467230) (lf 129204227498123) (lf 129204227498123)) (node (lf 120410282221707) (lf 738678858701897736) (lf 120410282221707) (lf 120410282221707)) (node (lf 1958123) (lf 9002902895471056437256) (lf 1958123) (lf 1958123)) (node (lf 3244363) (lf 9076870031144286797860) (lf 3244363) (lf 3244363)))) (node (node (node (lf 918828892453707914) (lf 6420169578360718196752) (lf 9076897073632771997770) (lf 918828892453707914)) (node (lf 16174686353) (lf 9298122875837170237480) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 137449758998548) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511223) (lf 675618016410648590) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118208171532435) (lf 7600842268271616311320) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622825) (lf 9371873829932193398836) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 141298653528106) (lf 16711885015) (lf 16711885015)) (node (lf 16980599005) (lf 945849385739436052) (lf 16980599005) (lf 16980599005))) (node (node (lf 1315079681447624741) (lf 6863008536317934354460) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548449) (lf 9372062994310682837068) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 5534662808028219293704) (lf 17114587351) (lf 17114587351)) (node (lf 3326235) (lf 1071939182069088278) (lf 3326235) (lf 3326235))) (node (node (lf 11068316684945203691532) (lf 7527109338470707314718) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679563) (lf 725157614727577612) (lf 1679563) (lf 1679563)) (node (lf 138554573144268) (lf 1125974681821446152) (lf 138554573144268) (lf 138554573144268)) (node (lf 3490133) (lf 9076689888258703278118) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 188431) (lf 3482023) (lf 7453376411968333201450) (lf 188431)) (node (lf 61026049810447) (lf 9371909846634584522782) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300559) (lf 1125988426924900364) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485231) (lf 8781325796003048243212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 927837191354318991) (lf 9297978747454954586128) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622757) (lf 9372080991117006307372) (lf 12416622757) (lf 12416622757)) (node (lf 16443449557) (lf 1157560354231730198) (lf 16443449557) (lf 16443449557)) (node (lf 9372063017957162926262) (lf 8781397854696597929998) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6107389981) (lf 8043744270026546003992) (lf 6107389981) (lf 6107389981)) (node (lf 4094009373) (lf 9298140897932261146678) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 1157562556476244038) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099733975230) (lf 6125057705276382412822) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 26940786663461) (lf 9371873816738053865500) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007486189767) (lf 9372026969911710318676) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777825) (lf 8781325793804024987656) (lf 1777825) (lf 1777825)) (node (lf 3391789) (lf 7748398213060121411620) (lf 3391789) (lf 3391789)))) (node (node (node (lf 109961364504713) (lf 3219847) (lf 1107978974741200938) (lf 109961364504713)) (node (lf 105015105872015) (lf 9150368779262130241576) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 945844441963970574) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153054011731607728) (lf 7453376395475658784780) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 114908697059465) (lf 9372062961325334003728) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669479) (lf 8855337970971087274030) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 1157559255659610148) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727731871803) (lf 9002956941965119864846) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 990895282853224588) (lf 7822131141761518780444) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341791) (lf 9371873833230728282170) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 1157559258746617938) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 9076545764274534137878) (lf 3482023) (lf 3482023))) (node (node (lf 828755251310133384) (lf 6715371534432717832222) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119310502125705) (lf 9372063014101892137072) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 7748380183268449107976) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 9002920925262728740900) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1207006484530069517) (lf 3473791) (lf 1107994367903989830) (lf 1207006484530069517)) (node (lf 3288670225) (lf 9150485872852442087464) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 93469293232148) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 9224470992137856385036) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080579607) (lf 7822131139562495524888) (lf 2080579607) (lf 2080579607)) (node (lf 8120639541) (lf 9150548926545760272430) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 1157555957258895398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372081034555501002938) (lf 891802890870751252) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 999903581619609742) (lf 9297933718055750565916) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325167) (lf 7896161336625625464904) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 1157562559160598638) (lf 6376087583) (lf 6376087583)) (node (lf 3293461) (lf 9224263832052555104278) (lf 3293461) (lf 3293461))) (node (node (lf 837765199746654346) (lf 9371729702649489375262) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981897982156300426) (lf 909815644542287880) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16846282987) (lf 8781559980984648679432) (lf 16846282987) (lf 16846282987)) (node (lf 3391821) (lf 9224480012531250675748) (lf 3391821) (lf 3391821)))) (node (node (node (lf 3154255887) (lf 8043483056850111528976) (lf 1098993765584797778) (lf 3154255887)) (node (lf 12550840467) (lf 9298140890235679752232) (lf 12550840467) (lf 12550840467)) (node (lf 133605361377491) (lf 747686058896179222) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684412239320891446) (lf 9224047654872394416142) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 963857191877664914) (lf 7379517368183718068248) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8254890043) (lf 7896044233139708969014) (lf 8254890043) (lf 8254890043)) (node (lf 14564368537) (lf 1107978977626996778) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 108858631045140) (lf 2089087) (lf 2089087))) (node (node (lf 12080971941) (lf 7379535384781250838556) (lf 12080971941) (lf 12080971941)) (node (lf 2105529) (lf 8855401038958056620110) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 7305550239107557474312) (lf 17114587295) (lf 17114587295)) (node (lf 3522845) (lf 9003083047152732979222) (lf 3522845) (lf 3522845))) (node (node (lf 103915460059301) (lf 8855274911780210950174) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712333) (lf 725162012774154252) (lf 1712333) (lf 1712333)) (node (lf 138554572898476) (lf 9224470989938833129480) (lf 138554572898476) (lf 138554572898476)) (node (lf 3318163) (lf 8781559997477323096102) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 581655) (lf 3228023) (lf 9002902914162754109482) (lf 581655)) (node (lf 97318524510375) (lf 9371927861033094037534) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439695047) (lf 725162012908371982) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017710) (lf 7748371178268217606156) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 26939175854093) (lf 7896107262643771342864) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443154597) (lf 7600878309163263246382) (lf 16443154597) (lf 16443154597)) (node (lf 48934106587159) (lf 1157516374705487908) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950943288) (lf 765690008958222350) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 155037179789342) (lf 9371927857734559154200) (lf 155037179789342) (lf 155037179789342)) (node (lf 12685107373) (lf 9372080996614564446262) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675210) (lf 1071967772794011722) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056895) (lf 7748371183765775745046) (lf 1056895) (lf 1056895))) (node (node (lf 57727112224777) (lf 8043744272225569259548) (lf 57727112224777) (lf 57727112224777)) (node (lf 126457663258823) (lf 9371927891819419615318) (lf 126457663258823) (lf 126457663258823)) (node (lf 1925351) (lf 6272631650169745866760) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 9076563786369625047076) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597722763) (lf 3342715) (lf 909835983359918150) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 7896026211044618059816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465229) (lf 1071945231530573838) (lf 5436465229) (lf 5436465229)) (node (lf 2007283) (lf 9076689873965052117004) (lf 2007283) (lf 2007283))) (node (node (lf 7674638256168252833928) (lf 6420169582758764707864) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282290327) (lf 7896134300734210031662) (lf 12282290327) (lf 12282290327)) (node (lf 135804116164807) (lf 1157562554194542628) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702428837122097210) (lf 1125977980356329486) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 6375596055) (lf 9150296715071022415900) (lf 6375596055) (lf 6375596055)) (node (lf 8523341879) (lf 9371909862027747311674) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 130852689133672) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 7748398205363540017174) (lf 3178765) (lf 3178765))) (node (node (lf 32438747504683) (lf 6420241643651337650206) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 17247830049) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 7453250292487068925960) (lf 7584161833) (lf 7584161833)) (node (lf 3227975) (lf 8781596025174830497828) (lf 3227975) (lf 3227975)))) (node (node (node (lf 95118293049483) (lf 6420151563962208682000) (lf 9224471024023693590598) (lf 95118293049483)) (node (lf 11879702697) (lf 7896134297435675148328) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 111061479538708) (lf 16174948553) (lf 16174948553)) (node (lf 139104664330421) (lf 909805195020632078) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 9297870665461944008728) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 9371927869829187059758) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 1157560355305472038) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 1107975676205760532) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 7822203199355556839452) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 9150566955237920948296) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 1157562559563251828) (lf 8523604047) (lf 8523604047)) (node (lf 3424537) (lf 9002920917566147346454) (lf 3424537) (lf 3424537))) (node (node (lf 1053944579064422538) (lf 7379517371482252951582) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1679437) (lf 141296371826696) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 945830695518486536) (lf 16846250155) (lf 16846250155)) (node (lf 3195219) (lf 765703203097755686) (lf 3195219) (lf 3195219)))) (node (node (node (lf 3154370575) (lf 7822131135164449013776) (lf 1126030756914511976) (lf 3154370575)) (node (lf 16308986039) (lf 9372062974519473537064) (lf 16308986039) (lf 16308986039)) (node (lf 1089990970819895442) (lf 891801246972297238) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 136905775440087) (lf 7453223274187839537166) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1253401) (lf 8855256894083166552088) (lf 1253401) (lf 1253401)) (node (lf 12819325099) (lf 7822347328837284118582) (lf 12819325099) (lf 12819325099)) (node (lf 1794139) (lf 909835987185123398) (lf 1794139) (lf 1794139)) (node (lf 69827243663423) (lf 1071967769371164692) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 3154452519) (lf 8855274910680699322396) (lf 3154452519) (lf 3154452519)) (node (lf 9445588753034933305504) (lf 8855419053356566134862) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 9002650693891923230728) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490079) (lf 9224480004834669281302) (lf 3490079) (lf 3490079))) (node (node (lf 11611234445) (lf 8043699237328807100446) (lf 11611234445) (lf 11611234445)) (node (lf 1679501) (lf 747686058225090572) (lf 1679501) (lf 1679501)) (node (lf 62129856700463) (lf 6124958620587021942796) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473761) (lf 945847188192903206) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 40133852274697) (lf 3375481) (lf 8781559999676346351658) (lf 40133852274697)) (node (lf 131403519221927) (lf 8043555127638289121320) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439694991) (lf 747686058359308302) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372022478413690945710) (lf 7305658327697637818380) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 82208726765350394861289480) (lf 7822347307946563190800) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1499191) (lf 9371765740242601426990) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1157533966891794468) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554777) (lf 9002902898769591320590) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6241361941) (lf 6346391615862070296604) (lf 6241361941) (lf 6241361941)) (node (lf 12685058205) (lf 9371846811632964010042) (lf 12685058205) (lf 12685058205)) (node (lf 1126020867820241098) (lf 1107996569813041226) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105599) (lf 9076536757075279380502) (lf 2105599) (lf 2105599))) (node (node (lf 92919941079177) (lf 8855419025868775440412) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 9372062999808240975958) (lf 57729259986953) (lf 57729259986953)) (node (lf 958569) (lf 738665112659066888) (lf 958569) (lf 958569)) (node (lf 3424567) (lf 891802893152731172) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13624270987) (lf 3441021) (lf 9224281872839343685702) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 7379535391378320605224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965261) (lf 1107974028549603342) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 9076707888363561631756) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 7895909108658213191704) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322663) (lf 9298086850338686091310) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 1157533967026012198) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067163867) (lf 747680004065902612) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 34636696838159) (lf 7600815248872875294748) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325111) (lf 9371927876426256826426) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 135250735710312) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 9076563778673043652630) (lf 3326221) (lf 3326221))) (node (node (lf 102816082665643) (lf 9371720695450234617886) (lf 102816082665643) (lf 102816082665643)) (node (lf 181425459019851) (lf 88519813005320) (lf 181425459019851) (lf 181425459019851)) (node (lf 66528037642313) (lf 9076563770976462258184) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490121) (lf 1071946878650482724) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552966797) (lf 7895891089861657165840) (lf 1071967769371410506) (lf 112711552966797)) (node (lf 11879686289) (lf 9371873823335123632168) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157846528083) (lf 130852689133588) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135041812513849524) (lf 6272568603073497448462) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118207768879251) (lf 9297915701458217795608) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 9372080992216517935150) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 1157533967294447658) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227422780) (lf 91266444738580) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319069) (lf 9297942725255005323292) (lf 1319069) (lf 1319069)) (node (lf 1564833) (lf 9372062992111659581512) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 7453115184498247565320) (lf 14967070927) (lf 14967070927)) (node (lf 3162395) (lf 8781596017478249103382) (lf 3162395) (lf 3162395))) (node (node (lf 24741897609229) (lf 8855256897381701435422) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495245659191222284) (lf 1098953084527083528) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16980517069) (lf 9224317867551502254088) (lf 16980517069) (lf 16980517069)) (node (lf 3342675) (lf 7748524314949199642662) (lf 3342675) (lf 3342675)))) (node (node (node (lf 113809185431691) (lf 8043555114444149587984) (lf 113809185431691) (lf 113809185431691)) (node (lf 133053390700724) (lf 8043708252224643252268) (lf 133053390700724) (lf 133053390700724)) (node (lf 51132995624981) (lf 1157540563022135318) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204310323415) (lf 9002749776382260445198) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84628054252200188107194376) (lf 8043618169236979400728) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126004373065261226) (lf 7896161326730020814902) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8255168603) (lf 108862456528966) (lf 8255168603) (lf 8255168603)) (node (lf 140204578889967) (lf 115455700910100) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 127005875314855) (lf 7896107269240841109532) (lf 127005875314855) (lf 127005875314855)) (node (lf 1736904) (lf 9150666037728258162766) (lf 1736904) (lf 1736904)) (node (lf 2105567) (lf 74773770174472) (lf 2105567) (lf 2105567)) (node (lf 3309863) (lf 7748380198661611896868) (lf 3309863) (lf 3309863))) (node (node (lf 11611185293) (lf 8855364983772758523934) (lf 11611185293) (lf 11611185293)) (node (lf 44535523106831) (lf 891801246301208588) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648386740299874350) (lf 639588119879991308) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3211631) (lf 9224317884044176670758) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 188425) (lf 3408241) (lf 9003083055948826001446) (lf 188425)) (node (lf 25841409253391) (lf 8043744273325080887326) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 1157555955514064908) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735727) (lf 7305586270103599759372) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 783713206245908618) (lf 8855220860888101011472) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987297813) (lf 9371927868729675431980) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832804051) (lf 1098966829831716886) (lf 14832804051) (lf 14832804051)) (node (lf 9372063017957968363702) (lf 7453232281387094294542) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 972878685320454280) (lf 9371873814539030609944) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 9371909859828724056118) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 1157559257941311558) (lf 121510733439179) (lf 121510733439179)) (node (lf 140203773386943) (lf 135247849914388) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 126456052383911) (lf 7896134290838605381660) (lf 126456052383911) (lf 126456052383911)) (node (lf 5839118407) (lf 9150548947436481200212) (lf 5839118407) (lf 5839118407)) (node (lf 1810593) (lf 7453160220494521352200) (lf 1810593) (lf 1810593)) (node (lf 3260715) (lf 9224119724561060380708) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110512261177481) (lf 3506553) (lf 9002956957358282653738) (lf 110512261177481)) (node (lf 105015105904783) (lf 7895990182247599030312) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606491791) (lf 1157533965415399438) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175194321) (lf 9076545758776975998988) (lf 16175194321) (lf 16175194321))) (node (node (lf 79724190736521) (lf 9298122862643030704144) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639127) (lf 9371783754641110941742) (lf 12416639127) (lf 12416639127)) (node (lf 119311441748167) (lf 1071946882073083940) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 9076707889463073259534) (lf 2056315) (lf 2056315))) (node (node (lf 103364831715468) (lf 7379409283991684235292) (lf 103364831715468) (lf 103364831715468)) (node (lf 9298010295745849426076) (lf 8043708259921224646714) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869853) (lf 141301337882706) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 747680008495218710) (lf 3350935) (lf 3350935))) (node (node (lf 6789194545579406164104) (lf 9372062967922403770396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14564270279) (lf 9298276025712291807322) (lf 14564270279) (lf 14564270279)) (node (lf 16040911015) (lf 6272640657369000624136) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 7748542328248197529636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42333143965709) (lf 3383707) (lf 9224317901636362715206) (lf 42333143965709)) (node (lf 3288719377) (lf 9371783751342576058408) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 141298250317844) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 1098955282677825548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1243039678521868309) (lf 6862900447727854010392) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 3825655833) (lf 9371900848231422787630) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 91270270484518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138004481663163) (lf 1071939182068416532) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 855771900802154638) (lf 6862963500321660567580) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819292319) (lf 8855365006862502707272) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1157559260625666158) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 8781541974282720559126) (lf 3522833) (lf 3522833))) (node (node (lf 102816082649227) (lf 7895990176750040891422) (lf 102816082649227) (lf 102816082649227)) (node (lf 129206375243915) (lf 747686057956655112) (lf 129206375243915) (lf 129206375243915)) (node (lf 2056427) (lf 9224263824355973709832) (lf 2056427) (lf 2056427)) (node (lf 3260747) (lf 9224443983734231646244) (lf 3260747) (lf 3260747)))) (node (node (node (lf 918828892453732493) (lf 6862891436130552741904) (lf 9224471026222716846154) (lf 918828892453732493)) (node (lf 12550856885) (lf 9371909852132142661672) (lf 12550856885) (lf 12550856885)) (node (lf 118211795902611) (lf 141304022384660) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528440148023) (lf 8781325797102559870990) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782145171) (lf 7822203197156533583896) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622809) (lf 9371909858729212428340) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 1157555957527330858) (lf 14564384921) (lf 14564384921)) (node (lf 16980598973) (lf 93465468026900) (lf 16980598973) (lf 16980598973))) (node (node (lf 99517413531813) (lf 7896026204447548293148) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105533) (lf 9372081008709192351820) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 6051171642093026263048) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 1098960780235964438) (lf 3391773) (lf 3391773))) (node (node (lf 11068316686594672459788) (lf 7600896314765679738910) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13758980237) (lf 1157503178955145228) (lf 13758980237) (lf 13758980237)) (node (lf 138554573144236) (lf 9003083039456151584776) (lf 138554573144236) (lf 138554573144236)) (node (lf 3539285) (lf 9224263840848648126502) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 319503) (lf 3506545) (lf 7748524317148222898218) (lf 319503)) (node (lf 61026049777679) (lf 8855419026968287068190) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 1157562552583929868) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407411798191) (lf 9076473701182937939980) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 927837191354310794) (lf 7600896307069098344464) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16443187381) (lf 7600869301964008489006) (lf 16443187381) (lf 16443187381)) (node (lf 16443482325) (lf 1125988427595989014) (lf 16443482325) (lf 16443482325)) (node (lf 9372058511608756486326) (lf 9002758783581515202574) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6107389983) (lf 8855401009271242670104) (lf 6107389983) (lf 6107389983)) (node (lf 8389107757) (lf 9371927874227233570870) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 1157540566511796298) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099197104318) (lf 6272631657866327261206) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 22542605918217) (lf 7896161312436369653788) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 9372081013107238862932) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105553) (lf 9002686722688942260232) (lf 2105553) (lf 2105553)) (node (lf 3457325) (lf 765702103586127908) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109962438246537) (lf 3244411) (lf 1125993373519118378) (lf 109962438246537)) (node (lf 131404458746023) (lf 9297942731852075089960) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297806) (lf 1157540562485264398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 7748524300655548481548) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674566190327676371080) (lf 9372080975723843518480) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292327) (lf 9150485876150976970798) (lf 12819292327) (lf 12819292327)) (node (lf 122609976631495) (lf 1107975676944629796) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243499579) (lf 1071934784022577166) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 990895282853224588) (lf 7895918118056491204636) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341883) (lf 8043735281518988918842) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 1157560358258262098) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 9224119716864478986262) (lf 3514795) (lf 3514795))) (node (node (lf 828759099802173576) (lf 7822176178857304195102) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399305) (lf 9372081028500401651824) (lf 14027399305) (lf 14027399305)) (node (lf 1108016365720617126) (lf 747672311913824264) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522881) (lf 9076707901557701165092) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1207006484530167821) (lf 3506559) (lf 1126008766681907270) (lf 1207006484530167821)) (node (lf 7583703081) (lf 9371846801737359360040) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 141298653020180) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 738668406630416398) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 30238650343447) (lf 7895918115857467949080) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 9298122879135705120814) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 1098969579348983846) (lf 1777753) (lf 1777753)) (node (lf 9372081034554964132026) (lf 945846087204503572) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843072142) (lf 9371720694350722990108) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 8855401035659521736776) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 1108019659557224564) (lf 6376054863) (lf 6376054863)) (node (lf 3326229) (lf 7748542320551616135190) (lf 3326229) (lf 3326229))) (node (node (lf 1053944579064430763) (lf 6862999530218191224862) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1053955576194228362) (lf 1157536164036034568) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040943819) (lf 9002920909869565952008) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 7305676356389798494246) (lf 3457357) (lf 3457357)))) (node (node (node (lf 25840603766799) (lf 9371648630159615164432) (lf 1126015363751673938) (lf 25840603766799)) (node (lf 16308986037) (lf 9371927866530652176424) (lf 16308986037) (lf 16308986037)) (node (lf 1089990970954121427) (lf 1157516373765963798) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1684415537855774774) (lf 6125057700878335901710) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 963870386017198226) (lf 7600878297068635340824) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8254873643) (lf 8043618185729653817398) (lf 8254873643) (lf 8254873643)) (node (lf 16711885001) (lf 1157560355573907498) (lf 16711885001) (lf 16711885001)) (node (lf 69827243729007) (lf 1098987168514752532) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 12081004709) (lf 7527109337371195686940) (lf 12081004709) (lf 12081004709)) (node (lf 1450145) (lf 9150548944137946316878) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 7748272096877392019464) (lf 778329) (lf 778329)) (node (lf 3359007) (lf 9076870023447705403414) (lf 3359007) (lf 3359007))) (node (node (lf 95119232770189) (lf 9150422816960100646942) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432077) (lf 1157507577001721868) (lf 14027432077) (lf 14027432077)) (node (lf 1957999) (lf 9224479997138087886856) (lf 1957999) (lf 1957999)) (node (lf 3375457) (lf 9002920926362240368678) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 581671) (lf 3252619) (lf 9076689890457726533674) (lf 581671)) (node (lf 97318524510351) (lf 9298239963929923944478) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405532717255) (lf 1157507577135939598) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 738667311682322444) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26939175854089) (lf 8855337954478412857360) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 7822239238048180518958) (lf 134702591025317) (lf 134702591025317)) (node (lf 65427317907539) (lf 1157518573728776228) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445950812216) (lf 9076563774274997141518) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1286173) (lf 9372026936926361485336) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 8043681238323460374586) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867210) (lf 1157555959674814538) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1056893) (lf 738672809240461334) (lf 1056893) (lf 1056893))) (node (node (lf 89464347826477860678565896) (lf 9150548916650155622428) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 126458200129735) (lf 9150666042126304673878) (lf 126458200129735) (lf 126458200129735)) (node (lf 1990887) (lf 7305649318299359805448) (lf 1990887) (lf 1990887)) (node (lf 3522863) (lf 9224137738959569895460) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11476770955) (lf 3375485) (lf 8781560015069509140550) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 8043600163634562908200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465225) (lf 1157555955648282638) (lf 5436465225) (lf 5436465225)) (node (lf 16846348531) (lf 909804097522712588) (lf 16846348531) (lf 16846348531))) (node (node (lf 1237139) (lf 6715317487938654404632) (lf 1237139) (lf 1237139)) (node (lf 16577388711) (lf 8043708253324154880046) (lf 16577388711) (lf 16577388711)) (node (lf 118211661586583) (lf 765703206922960934) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936633724986) (lf 9003083042754686468110) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 4228112399) (lf 9297870667660967264284) (lf 4228112399) (lf 4228112399)) (node (lf 4228243487) (lf 8855419042361449857082) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 141303216980072) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 765694407004733462) (lf 3244301) (lf 3244301))) (node (node (lf 163830319906859) (lf 6862963501421172195358) (lf 163830319906859) (lf 163830319906859)) (node (lf 50033081294923) (lf 725156514947497992) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032777) (lf 765686710423339016) (lf 8121032777) (lf 8121032777)) (node (lf 3408201) (lf 9002956954059747770404) (lf 3408201) (lf 3408201)))) (node (node (node (lf 112710479093899) (lf 6715299469142098378768) (lf 9224480031222948347974) (lf 112710479093899)) (node (lf 11879702673) (lf 8855364989270316662824) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 141300800765972) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982863572) (lf 78072305057806) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5838725143) (lf 9371657641756916432920) (lf 5838725143) (lf 5838725143)) (node (lf 12416639145) (lf 9150666020136072118318) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 1125991177113255974) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619420) (lf 891803990382395412) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270361) (lf 7895990175650529263644) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 9298140907827865796680) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 1157562559697469558) (lf 6375989279) (lf 6375989279)) (node (lf 3473689) (lf 9076707893861119770646) (lf 3473689) (lf 3473689))) (node (node (lf 1417261) (lf 7600878300367170224158) (lf 1417261) (lf 1417261)) (node (lf 1495245659191222346) (lf 1071945231127920648) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 15772246187) (lf 8781596009781667708936) (lf 15772246187) (lf 15772246187)) (node (lf 3227987) (lf 8781415882289246978086) (lf 3227987) (lf 3227987)))) (node (node (node (lf 43433863667727) (lf 7895918111459421437968) (lf 1108019656671527016) (lf 43433863667727)) (node (lf 16308953235) (lf 9372080988917983051816) (lf 16308953235) (lf 16308953235)) (node (lf 1089990970954113170) (lf 1157533965952270358) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775440055) (lf 7748371179367729233934) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 13745439023113) (lf 9150404799263056248856) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845889723) (lf 7896134305132256542774) (lf 16845889723) (lf 16845889723)) (node (lf 8255152219) (lf 1157536168196784198) (lf 8255152219) (lf 8255152219)) (node (lf 115457138711704186634616894) (lf 1098989367538040852) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1324087980348211239) (lf 9150422815860589019164) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14295867593) (lf 9150566958536455831630) (lf 14295867593) (lf 14295867593)) (node (lf 1827037) (lf 738665108095533064) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 6272640672762163413028) (lf 3522847) (lf 3522847))) (node (node (lf 11879686309) (lf 7822347315643144585246) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 1157516373094875148) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 6272532573176966791180) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490145) (lf 8781596026274342125606) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 40134926016521) (lf 3408249) (lf 9002920928561263624234) (lf 40134926016521)) (node (lf 131403519221903) (lf 6715398561528040243240) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532717199) (lf 1157516373229092878) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 7453232280287582666764) (lf 1974385) (lf 1974385))) (node (node (lf 82209907356971112272592904) (lf 7896134284241535614992) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65424633159703) (lf 7600896323561772761134) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 1157536165915082788) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315284664) (lf 7748542316153569624078) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241361933) (lf 6420178592157042720796) (lf 6241361933) (lf 6241361933)) (node (lf 16980091061) (lf 8043699252721969889338) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967331868874) (lf 1157560357721391178) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105597) (lf 9224110709665224228886) (lf 2105597) (lf 2105597))) (node (node (lf 97318121824393) (lf 9150566931048665137180) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101460473106039095304) (lf 9372081014206750490710) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 860197) (lf 8781388844198808289288) (lf 860197) (lf 860197)) (node (lf 3473719) (lf 8781541981979301953572) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13624500363) (lf 3473789) (lf 945864780378947654) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 8043618178033072422952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 1157560353694859278) (lf 5436448785) (lf 5436448785)) (node (lf 2056435) (lf 945832894541742092) (lf 2056435) (lf 2056435))) (node (node (lf 46731190542357) (lf 8043483061248158040088) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 9371873826633658515502) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 909818394999078950) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067032763) (lf 765694402843820052) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 52228882882575) (lf 7895963154052764991516) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 9298239979323086733370) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 141303753916520) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 9224137731262988501014) (lf 3408145) (lf 3408145))) (node (node (lf 96218878664843) (lf 6715398556030482104350) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410416455883) (lf 141296371138568) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642281) (lf 7453376393276635529224) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539273) (lf 1107975676206317604) (lf 3539273) (lf 3539273)))) (node (node (node (lf 774704907479523466) (lf 9371630615761105649680) (lf 1098989367538286666) (lf 774704907479523466)) (node (lf 16174686381) (lf 7896161319033439420456) (lf 16174686381) (lf 16174686381)) (node (lf 185823237144659) (lf 141303216979988) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135043461982617780) (lf 7305586271203111387150) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 100615985504407) (lf 9371702677753190219800) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 8043618184630142189620) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 1157536166317735978) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025498824769596) (lf 1098969576328445972) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319065) (lf 9371729701549977747484) (lf 1319065) (lf 1319065)) (node (lf 2105535) (lf 9372081006510169096264) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 7748263089678137262088) (lf 17114587355) (lf 17114587355)) (node (lf 3244315) (lf 9002956946363166375958) (lf 3244315) (lf 3244315))) (node (node (lf 90671650296583557193433100) (lf 9150404802561591132190) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027432139) (lf 1157559253780561928) (lf 14027432139) (lf 14027432139)) (node (lf 16980517037) (lf 1071931485487693832) (lf 16980517037) (lf 16980517037)) (node (lf 3375445) (lf 891803992664358950) (lf 3375445) (lf 3375445)))) (node (node (node (lf 96217938911371) (lf 7600842263873569800208) (lf 96217938911371) (lf 96217938911371)) (node (lf 133053122248850) (lf 8855364991469339918380) (lf 133053122248850) (lf 133053122248850)) (node (lf 64327135158293) (lf 88520753217558) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310323383) (lf 9076536752677232869390) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 119307280507017) (lf 7896107267041817853976) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548349) (lf 9371900852629469298742) (lf 1548349) (lf 1548349)) (node (lf 67626072694859) (lf 141300532576326) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889951) (lf 1071972167417741332) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 127005875364007) (lf 9150485866255372320796) (lf 127005875364007) (lf 127005875364007)) (node (lf 1736908) (lf 9298239990318203011150) (lf 1736908) (lf 1736908)) (node (lf 1826977) (lf 1098953083653881864) (lf 1826977) (lf 1826977)) (node (lf 3522857) (lf 747687705076613156) (lf 3522857) (lf 3522857))) (node (node (lf 12684992653) (lf 9150512888952648220702) (lf 12684992653) (lf 12684992653)) (node (lf 52232104534087) (lf 1157536164304470028) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203907735783) (lf 8781289767206029213708) (lf 140203907735783) (lf 140203907735783)) (node (lf 3244399) (lf 1071947978162110502) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p34050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c38f8b0f0bca179c38e858506e60d9c8d38a3b00ba25aa51dd0cb0e3a1c84589872316221c7c58a87130b160dcc1b6853306221b7c8d2883906a60b441698729147623ec40381070c4a00a42208af2a34f1c743908b130e3e2c542c585850c86191c2488afea34b0c44299869b0dbe207c8d1c83b1071468626c84dd15fe0ddc579519d8e3e1c848ce919f8c6642728cec71d0e422c4c38f90cb162a466e3228d3aa3271cc43ad51918e421c7c1b8836d0b3619642d690ef82ce06a2865c71d0e422c4c39190ca961f1c743908b130e462c442c2837306e20db41b3835f0b2a172c2e2919123362c3c2df85bd14762bcc0d881a9004e062411d8035025643ba587d1910b96171c2e487210b321c7c8c986570916344c6a1871d0b0a15f428a8d2709fe2c3a8cdc7210b321c7c2e585c72322464c32b85c90e3a2c4c3918b110b0a15f41b88367040217b41bb848b15e614542de8b0f2333350c68984ff1a4d464638e872116261c7c58a864523214656631869318b546468c887230e3e46528c8d0b12321465e17e8282a32b07f41fa85eca3270db41b3835f0536186e17e827c8c33186c2ca8618a3231c741b3858506e604bc4b58c0b231f0464630518d8076000a8c5c58506e60d9c09651899a1a10046a650b18c6a42c28c3c7230e3e17142f251858a2e1b228c1c7230e3e1c742e686130b2e1b2a8c0c5a5073145fe3c287d6a2fb13fc230517b8e461c7c2e585e4a2f31c742b48592a2ef0d040a6494d84b644a24a3c947060e0c0c4a64947928e0c3c4bc517586be15f40a6517383fa05aa8b8c4e106f945be2ba86f7108a1fba8b6c31d22d705742a0812aa2d309540bc81aea2cf0c5c8b2c15d0255453e8a78516a2c718fc13f516180e601c4462515f8c62166a8aec4e909211a36224855d188e1a342c983bf22b713a41bf51598afa15fc1ba4c478a6a14dc1bf4c45988e31141ba51578ba218528aac8cb00de23928a9c7a706a9454606c88ee8d1b11243468592a29f11c4239863d0a3545168a283548293056c0a4468d874e10aa344c6890b2e1a328a6c7310ff5452e3958820a2930f9c215514782ba151402ec05d02591fde41d87e08fa31cbc3fb85748f2314bc0f383dd0f221fe43e851458f4a21164238844a2870efc28b51419f7614047d8513f90761e6289ec4ef0d4544ee08a91398fae1d7e40b875ea26f0bdc31f82af04f944d62e385eaa2670bdc15791318c7e0a0a897c29102dd44b62e385e897e3096c18d816717e62fc41ba512b84b60c6c0b38200996732cc65a8374a253059c0d851278c6e166a892c5d50b354476276911ca24716b42cd51218636096c1ba410182be04020a3c15b028d447e2e3859aa23b13c41be511b8e5e1eb2625cc4918960dd288cc15b02be230a88bccb719720dd288ac19b02d9444e2e69104a2231d844018786989f31346278374a15b0ee485681b8a21f17342d390d0820b057c082510d82b60d040a3510ba1a61f5a884c763220f1fb441951058b4a166a881c5d70b3544062e8859aa1ff174487b50fd8b9e43ee31d90f6a1f3175c1e94499893212542ba50f78b46166a879c5d521e543d625a8476a1e70bec0ea50f18b9a166a877c3f500c11bee38a86faa1db0d54405880d0f5543ae0fe816ea1d31f5c417c817105d439e31d859a8fd3211c3f450e58c761a2a871d0ad0775438601c83e700c1308e391871f0e3a2e142f98b7e948708241078c22948316142be80bb0a3128f63918721148628f42de8a40a1bf167c64b50dd87660df286ac7230e424352393c7270f15436e2ce8d2ca13f427c31f801721b6169486e8cfe8e4b1c941de50dd8b3a341c858859f1939436e00b909f0b9a1c7c38e863f0d960bec17486c909ea05c4391837106be184c30a83f7040608d420f842519ee337486cc3bd215a06ea86bc47906fd43562e085c3172d434e40b87c4a13f1c7c38e85c7213e18fc36450d18c7e166a867c3e706fd1e063eb84608ef31de43c050c38e461c7c861475d8eba1d264158748a19b046408950cb8b622c423edc7ed0fb543261df837ea18f06f42f350c590061f62861c1f10bcd427e84f85c70b0a15f485f8516a18308240db50bf8e461c7c1f285e4a17b352c2008d0aa13f171c38f871d0c7a1b2c28982fb213d11ae23580028193046406450bb800607040b750b9801e005c613477990561de2859c82b0e69427e17484f50e461c7c84f8ce72166179285bc0a7006a022a859cd170e461c7c1ea83bb0e4b1f2439287890372075c2f3509f8e461c7c2f282e9216613d41ea90870f121c943e483bb0e421c7c689859d213d42d63348adaa1671c8438f8ce50b3a427467550b18e421c7c14a8658a15f42ac1de50ad8f1242ae3f687c8a1531c8c390871d14ea29c42f98a2ca14f029c1d950a58e421c7425a8684a147163c2be80b9096e0e64079842f0102000a850c4b70731427e68d909d8916195a84dc4010bf5426605b8002a12f04640275095806a000a3d9c82d0f651e1640b8784a127345c2808d28951f1c8438f8a8f1576192455e50918d0a0ae4262508f896e11da846c013002e31da3bdc82d0ef5422e642820918e54226391871d044a1852843c20903754216390871f0e3a1a241338658a10716ac34350819a520824662507f8882093c2e08622a0fb0dc41b681790351) (ReplayFast.packedGroup 6 0x1ea41bb8b5b149e008c45584430aea0e7c24b838109862e623d4c71d0e4626141bd8047004a22aa399c05717d50276166815509be02f407c40578e3e1c743918baf0e422eb40218057122e055c26f82d30e662ba404e87a9026f16141b9836702550276391871d00ae245c09b8a1901a22e64065871f0e662ba404e858b0afa46e426380bb000600d48e580bd0266304a399c71d0e4604dc50c809d0e422eb402b891705a6137c021871f175e162c2c2857d06e60d9c8dc873321622f0c0018035236a04ac4d28533062246ac05f8b8d108e032c0688b9923a6131a423c71d0e460d9c2c2837300ae245c04e91b90e662f0c001812b134a00e432181371432211c8eb805c978702dc05d826918d6467c02e47338e3a1c8c09b8a1900ae245c8d08733000602dc1348bc319111cce38e8723026e28642c2837306ce00d401c8c3b025604cc4d287331911468604e91b90e3a1c8c09b8a1900ae245c38f8baf0e422eb42c5858506e60d9c3238b8d092202ec84a812b134a4754084810b16822e94133846500ba46845cc5195a32a31828dcc7210e3a16ac15b863b0d0d46d6391871d0b1e0dcc1b8836d003206c40598a73003622aa8d5c1572369467e38e87210e462eb42c5857d191a131c8d5508d8e421c7c8cf475590461d5209bc13718e7000c5b0c57d06e60d7c05b814a8f53269429980bd237e2d8407c41e58f520d5209bc3732371027604e90990e461c7c38e837306e20d7c01b803503ca08d48ba8ad9143201bc455805300a217b204ec71d0e46015c48b809d026e0794001871f175e1c845d6858506e60d9c6358ae90c9231cc63080bd02562692639c057013a1c743918917026e07940018c6b0e421c7c32c87230e3a162c2be836d06be18bc31982c3098e4772635c7230e3a15f41b9835f04d201740a580cf14312f0e067805c83cb1c7c38e8723175e16142be836706be00dc01a8039183e427c17e851b188206365a086ad174904de04e871d0e4615f41b9835f00d2053c0998a18813b2f0c1b8835f013a423463987230e3a31bc60b857d06e6053c50c80370e422eb402b891705a6137c0ab871306da006407d80030ea61d54394872b0f1a1ea40f28c6b026e478c1aa818d035229ca8f1c71f0e3a1c8c5d7830b060e2ba41368b40813b4234639871d0e421c8c5d68057122e0b4c26f815700860dc41b680691786006405380fb115600ac3aa872b03521d040f7809d04962a225e1cbc318de1c8c38e837106da32040d791e2a2af1c8c38e85a522ad31ce63787230e3a31cc8f08c1723ca2b6484584250c3147966378c7323c2305c38e872306e20db41af8237084a16941ca83a9190206bc5e191e3832629ca8f0c7230e3a0dc41af8069040e08d456c41e583661c7439180430e3e2ebc0b181ef15120c3c0f2508da11a31ba8efc15701fa02943aa88230e8147765cc80d500b91f9639787e480af473405b80568f431cc43d04057a39a032c391871d0e421c7c2c2857d06e6000c01a803900ae45d44d28a1923aa1ccc423805d021604245d28b410a2e099c3208658a3b7083466651d98a362e92423c3330e3a1c843918bad05921c7c5d783110a661c4c2c2857d02162e9428d86a7213e1b6c15088370f37211c3cd47338e3e1c743918baf062214cc1b991751432032c3908bad0e2616142be8c3b021604dc5d2851b0d4e427c36d8cd1106e0ad4399805d0f360b2415051d58e3a1c8c1b9917514321c7c5d78721175a162c2c286430c8e19245c68ae90922475407991d784ce04245a051d58e3a1c8c1b991751432474e23291d182162e9202bc71f0e46015a8e7cc81026630ca8e6c37306da162c08151cb934a015e02b80550bd947263fc8758a38f092431251c5807a000a8d6c5c12359470e391871d0b4e08c430a51c199fe344c2008d368ae319241668a3b0ae21a6a8dfc311024910d6391871d087a10d45c04a3b8c9228ea8d7c7230e421c7c32b85990bcd293e391871d149e16f48d74a4f8e461c745278b5aa2530dc41b691289a1f16fc68751bd8e461c7c2f347ef8ede1fba8ddc75510461fca8dcc03522e946de39687428edf211c3b751b581fa2d840924813905a204a8d9c19d02d946c6390871d09821a128d7c5c314e5293e2df8a4ea35b007c5ea49199232199c48951ab8cce2e628d4c2d32349469e39187210e3a2eb448b8a7316b6170c0108bd4a343033c3338c8ca1130b043444d0f80362f525b2c58f06e60dc40338065006a02ca5b1c5d1211129462c7837306e2009c05a49858e461c7c1b883670bda2614528917b15c342c41004a518e3e1c743908b6516ce191457089850e3e1c8c2f6871d0e422d945b18b1302ce29442df8d3a95c3261438f87230bda1c743908b6516ce2b845918649162607c42f285c70b92343c6aa4b138e3e1c8c58985ec96471c8c390871f0cb216642f249858e3e1c8c2f681f50e3a16141b983670bca171c2e48b23025626128cec36d06ce0a6a5b0c76710761d4a591c71d0b0a15f41b3835f05fa146c591810d16c1432e396880a9a1f1a9c38e871f16ce16142be836706be0bf428d8b230d5a2d82589c37106ce45ec10047bb8d360e8c412880d0f752c3e2c5837306da4264081405d961e1c743908b130e461c7c2f291a100b92c562828d0e95e70944222862494770c2c36f405da33a)) (q (ReplayFast.packedGroup 6 0x161428a858f06e20dcc058871d1806344c5ea8c331a4e350c04984ff11510a2602b87210e3a2d7445691ad14e9025602b87210e3a269c4a1886f1a1e230202bc7230e3a16141b9836700ae025409689a4849b171c367409fa2f644aa04ac71d0e46093404a8b8c813b1dac39788410dbd025604e809501961c8c38e858b0b0a15f41b9836d06be052c50c810902162d045d2851b0d8e027a126c09d012a032c38f871d0e462ebc18885330e422eb4389858b0b0a15f41b9836d06be191c26c814b1432042c5d2851b0a2e1a9c22d86db107a1cac3f18481017e0a22070c2c906620d5204ec09501961c8c38e857d06e60d7c0a58a1923a21c74391835f0afa02540658373029628641b38109168202740708b8d06a2245c05f824d0d4e037c17e4351812a032c8e640e18e3a1c8c1af857d012a032c1b9814b143204245a080e10b160db404fc09f0513040c48b409f8e3a1c8c1af857d012a032c1b9814b1432162c06880cf1732017423284c70d06027a04ec71d0e460d7c2be809501960dcc0a58a19021202745a0424d8e3e1c743918baf062214cc3908bad0e26191c26c86db107a077e39587e30905027606587230e3a162c1b9836d04e60174081809c81c30d9c1af85d70ba60bf204fc67b0b3502760678916812b1c7c38e8723175e0c442998721175a1c4c1b68367012a1ca441c809d14761b7c57486430535027604a872910721f3438f871d0e462ebc18885330e26163c2c2857d013a027c36e86a701c226142f291870b920ea42148b81086a0f5c1db91d8831b02ec00140e18e461c7438f8baf0e422eb418880950e5220e429987130dbe191c5c68377013d037e01f8002813f0df40b180950e521e6438f871d0e462ebc1888721175a037c04f80e115d219241668288813f015c391871d0e422eb4527809e81c302740b180950e5220e43c6871f0e3a1c8c5d783110a661c4c0b3819d1512063407086430dbd03862c58585092202ec0708002831b1c7c38e8723175e0c4402b858f06e60dc405888ab008a092c5fb81df17ce06cc8f040e18e3e1c743918baf062214cc38985850afa0d9c1af803b007a179c36e85c70a360bf40c640df8e3a1c8c3908bad049a190c390871d0b1616146218491232a12e415c8688813b0254394871d0e46037c04e80e116b5027602b871d0e46163c1b88373016a22ac38f8baf0a66055404a87290ece037c8df8047130a02741bb8b8c81bf1c8c38e809d171a163c1b8837300ae02d445587cd0e3e2ebc29980df06ee2614023843f07b90936391871d012a1ca441c871f175e0c4429987130dbd037e38e872306e60db42c58107122e02f4574858f06e2015c05a88ab16b6469c06f8167008a2a22070c71d0e46163c1b8837300ae02d4455858b06da041c5df801d122d027638e87230fc21c7c5d785330e422eb432384d909061c8c38e858b06e60db405f809c81bf1c74391858f06e20dcc02b80b51156162c1b68bb9003a02760838916812b1c7c38e8723175e0c440aa80570e422eb42c7837306e21d4c04a8ae9013a245c26f82d301f603e400c80bf016a2e34455801b003a29cc5ad80df02c6059c544804504960ddc4c2843f0f21037e1b8836d036102762c5837306da040c02b871d0e421c8c5d6858f06e60dc404e88ab06a202d204ec71d0e421c8c5d6809d1732025457480e101be0b441268a7281bf1c74391809515d202745cc87a702aa1c7c38e8723175e0c4438980e106aa1fc4126837306da162c0838091005e2c3c38e87210e462eb4269871f175e14cc0aa87130b1e15f406f8a190aa60cdc2ba8ad9087e10ec4c28b8101060f041d4842a81bf1c8c38e857d06e6037c02e832b06622d0456c807f22ed09361b9836d0b16041c00c871d0e421c8c5d684d30fe21cfc38f8baf0a660554389802916b6110c2ba80a30aa601a48ba8a1881c3015c391871d049a092c1238a7315122b6489581bf161d027638e87230f4e1c7c5d7831102aa1c845d6871301c203740718a1900ba0b2419983550e3a1c8c04a8ae900ae1c845d6858b06e60db4083809d11560d463d4810598b6027e08c8c02813b015c391871d049a092c1238a7315122b648958097837e000a04ac7a70ee21d4c38f871d0e462ebc188815500ae1c845d687130b1e0dcc1b882cd013a245c04f856f09a613745cc8b5b239a03840718a1900ba0ccc1aa814100d202c445580970e461c742c5836d06a2093404a8a73028200a450c80e10209025e38e87230e422eb404f84dd16b6134c5cc856f0ea6027448b82cd0f4e1dc438f8baf0622055402b871317de03840718a1900ba0ccc1aa8141049a025c53980291771027e38e87230e422eb43a9809d122e0b3438f8baf0c920a1440f873f02aa1c4c2c5837306da1a5c34d839f0186041c0818b8d0032125c00187330f5222ac3db809f01491ede391871d087e110c4c2837716b5027e00c80570e461c741b8836706be0934125824714e62a2456c8029037e2d6c10084432366027c03482348f53008c0128a4e8e6704641cf44978e3a1c84391849717590e7e38e87210e462eb4166871f175e1924389881f0d2e1a6c3a9809d122e0a14399839f18c1125e06e80db1732199c02e439f8e3e1c8432f837306da162c08380190cc21fc43db871d0e462ebc2998155175a1c4c2be848b18b2) (ReplayFast.packedGroup 6 0xdcc2c2836d06ce04bc14d89a9017a2baa0cbc531049e015c38f871d0e260dcc2c7857d06e230cc67f865f032e188c2228439087a22bc5c28b67229202c20cbc531059a34ec12780190e3e1c743908bb106da0d9c4058811101a1ec43bf8499123600a453b82d1032e058c34acc5b05360a1c57544998eae20945da8cff0e3e1c743908bb10e26162c2be82d309be1a6407d86610946032c24c424f80ae1c7c38e824f04a229dc01388ae8a63006438f871d0e422ec402b871316be110426e8531123630cc67f83a30f7a1fe4407865f0c4641fc1288a77004622ba32fc71f0e3a163c2be85ef080e10c45c244f98b1e15f41b8835f09f114c629880570e3e1c745af844100321c845d884dd0196055c16980fb0eb61ec43df83a28a631c7c38e857d06be0dcc0a791cf143513e6218823d0e3e1c745c2805715ba17d438f871d170a1c8c56e861900e630da250c7f90e8902861288445014112662658b9e859b0dcc2c2836702560b321eccd0f14ed0b3638e871f059a2bac4d481550c861c845d880570e2642341ec8b5f088216f426e8c5b0932006439583a306a60b4416987b914ee246c41180230e8222bc08c80a48933015c38f871d0e422ec42de8d2706e6163c2c585850afa0dc41b6810717aa246c010801d14ee22bc89480b516ca0f9c68985170a022eaa1ecd08d0e3a1c7c1668aeb1352055432187211762015c38983730b1e162c2c2857d06da126408383b31236021416984df008612845b38b65087a14c48948a770b7e349c34d881f104220ec41187cd0fe60f642ba83b509f2145c5d544a1a11a1c8438f871d0b0a15f41bb83e7171e195c05f863118b2319c62b851509fe2eaa24cc71f0e3a1c845d8849905a20b4c53b8029123512661d48019211a190c38f871d0e422ec402b87130b1615f434a891b09be12642df8a77004e22bc12884450e521a5c33084c3173e12845b38377171e02fc62c865f18a512860aa8531008e02943a387430f6220343fd87570aea128407d472980ae1114128871f0e3a1c845d884df02aa208441388230ff21d043ac80a501fa011c05f8b6706ee2e3a24cc71f0e3a1c845d886951236137c1d48019211a055432180570e26162c2be8c5b1a4e1a6c05f8821104e2e3c41187f906ee1fcc3ac8b6701f610f429880cb093213145cf46958752006484681550c861c7c38e87211762015c3898025005222bc53b8251088a16fc6938cff0cbe34fc34a862f1042195c41183770e822d9c02380a48cbf1c7c38e858b0afa198424d84c3173d0b3638f871d1352190c3908bb100ae1c4c1b9858b06da0a14166865f0e52246c08380190e562d7c1bb8b228e5711042de84dd0f751ca6390871f0e3a2ec402b80bd0b62316a367ca77235a2d7a366c3a9036102760aa83110a6602748df4647896e03b22b7c3a906f511ae317859a878f0ea401842c98e421c7448c41c58e461c7c2ca85e681c316b488f4085810a18d407087210e3e196404ac26d000502162c2836706e604b4070871d038a0f1c16480950b2e16640ea808505130a244d1897b021e24e2042c57d06e60d7c0a59175010a0e64072800285131cac4f9810b167902560e285cb038a0384390871f03a6195c8c881f10b0a0d9c1b9812d0b1e0dc45898377161e00c405a80950512293c08243c78e3e1c7431885d50d950b262c2857d01c2146431987210e3e11ac32b41c5838a161407087210e3e1c742be863505921b2c2e9865708d6145a164c5850afa423428c41c58b0a0d9c1b9812d01c21c740e282c9167a25ec0858c7313e50b261b390b10b0a0dcc09680e10e3a0b244d18c730e550b261b3837104021c7c38e836d06be04344d4894f0d5a33cc60781dd1965071638f871d0c621b32070c37106ce071401d8ae101c1093638f871d0499078638f871d0b0a15f428d85170b8e18f436541b58e621dda070c1c5007a00ec034858506ce0dcc09686430e461c8438f871d0afa0d7c8de85950b32195c2f685c706ee146c17e908d072a0e5c03e808101060e7c0f082c901c22ffc5fd8c01036a140459e40e180ae1c8438f871d0e26162c1b9836d01c2041c02288ad115e226c42f85bd09ba46a2164c71d137a042c54340e182aa015c12487210e3e1c74389858b06e60db400c802d0206038c02e82c9088a01140518a8d15161d14188911b01c10b2602b87210e3e1c7438988ad115e226c16485bd09ba46920f0c71d129e07840da897a838b1c8c38f81c50ade18941e385e68c4b1c8c38f85ec8adf0104391871f0b96179a0f0c0570e421c7c38e871306e20db44d3886f129e25ec49c894702b21114128832d0ade250c3238839107e1ca439687a7100e1e3c1aa862503c20b4c2de8163118206c401489808c8f1c7c38e89a90e2616142be86df0db21494353851b134515be2df82d106a343b431241c586e6163c1b880b10b0a0d9c09680570e421c7c38e857d06da15bc01f81c50382191c0f8908d0352145c367873f06a21ccc4d385bf12851cfe1d4802e8e6716142be851706e645d438e83510e561cbe02b87210e3a2d142df8a468e5704340848a148c8f15bc01f857d0b1e06fc8ab842f06e20db42d68395030a0ea40f881b08adf0104269c5c9217d0e7e38e839f12bd125e66c8cb9086b0bbc0dc43dd8b4a184a1cfc71d15aa043455343518afa))) (q (q (ReplayFast.packedGroup 6 0x15c2fa8ad48eb300fc2be803b0b1e10bc2c2851b06e645d41b38037025a0dc4058871f0e3a1d646038c371a9a14145bc898916f622844fd86ab008a01bc5938a7d037a2ada3acc03f0b0a15f428d8373007645d41b38037025a0dc42c780b10eb231040e281bf03821d6c3b3888f021221a23b3c75b00de254c0858ab68eb71c8c38e8a0113fa17cc4e147598a0a1c8c38f871d16ea2de45bd85f30d562adc0e38b268e8f1654391871f0e8617941f280410e461c7c2ca85e507ca337c3a28ce70e860dc41b383d517f6165c38e858f0afa0db41af8747197216b42d58cdd085233bc20083b90f8e200c3b08759027a1b2417484f5219a313a3acccdf0e3a16142be8cf30a3614143778b7a8e8f16141b383730e8604b4391871f0b2a17941f28cdf0e8a339c2be837106be05c484f823719e60bf428d85050e8e1bbc67785a90eaf005c66e47478e3a015c1cf82890bea02045bd47458e461c7c2ca85e507ca337c1ea85970e420dc41b6836706be169c6729117213e33cc28283bb0f8a205c3eb859d19d6423432b8ce108f211823a1c5950e461c7c1fa85e48e8316542c7857d0e621694215473f95522d2c2f98b468e6716b411b47318e461c741b8835f0c32184c2d382348c9b19342cd472d84ba02c2395c5fb077242ac40247298abe1c4236eca9b216a2b32367c2b105060d040754699889e14dc2c9469588ae02c232fc6550a7e1baa097c15d025d189631d8623817611da298c3110db9136627185630892164a24cc5c50c3910f62d685a504790b462ba87ef028104960aa830d008a0492166c575237603e2127c039079904de2738102820b34dc1048cc8803b0074034871f0e3a1c845d8805706e6163c2c5858506ce04dc1688b8f09b204142de85bf16be29dc1d980270052006412788af1236056422280a305a61d0c406875701fa02fc09589a8820b316c38e871f05a22e3c1668d3b020a11fc0c68d2685a3041400182cd0b16161405d8490820b04dc00e80690e3e1c743908bb100ae0dcc2c7858b0b0a0d9c01a812d1352055408285bd0b7e2d7c53b83b3004e00641278029115e246c22282d309be028c3a1880d0eae03f405f80bd05a22e3c575837702ce1892082c71f0e3a161400e803506ce0dcc0824137803a1c7c38e87211762015c1b9858506ce04dc5af85bd087a4254082c12d020a26a221ec137059a162c2c280bb07b312441be41e18446075209ec1e1049904de38e871f0e422ec402b81370b7e29dc1d482cd06e6162c2c2836707b2000405d8b0f092204f4095891b171e02fc4d443d987520db438e871f0e422ec402b81370b7e29dc00e83730b1616141b39095025a26a4083813d123602fc05e8b8f07b22baa09bc3a90e3e1c741b8836d026e29dc0d785ad17aa007438f871d06e6162c1b68c5b020e246c07b8c81016e0ad400180eb00fe062209bc137003a0b3438f871d0e422ec402b83730b1e16141b8818b02d610f448d8d0f115e02d402d909506fe02ec8ae443d86e6162c1b68106826f1c7c38e87211762015c1b8836d036229dc2df843c824716a409b401d89320074091871f0e3a1c845d8805706e20db421e85bf0d9a29da27cc5a11949126600e871f0e3a1c845d8805716be16f421ec2cd1a76329438f871d06da0d9c34a43d986ee44a431243a18b96430a0cbc5d7217d007609182cd0e3e1c741b9858f0b1616141b8801d115e02cc05883a906fa0dec248805303190076091801d07521c7c38e83670b0a0dcc00e8197025e26a402b872117622d7c2de8104832f006402b844504a2056409183810e3e1c743908bb1008602943a387b10f7e065c5af85bd09ba0e820cbc3a90245007638f871d06e6162c1b681071236065c00e8bbf003629dc09ec2cd0e3e1c743908bb106e20db48ca91b9035d04de31c90a4803b1c7c38e8043003a2d7c1b9836d0b16041c48d80910e422ec402b8137027a0f6200ec71d0e3e0dcc1b6858b020e246c3908bb1003a015a0cbc71d0e3e0dcc1b6858b020e246c0b180570b0a0d9c097843d135202fc05e8b8f15d6065c0228047151a2d9c0b383770d9d065e38f871d0e422ec402b836d06be2ee400e801b16be29dc1bb8bf10c49048e2c781230b160ecc0cb871d0e3e163c1b88373024602cc45787211762015c5af85bd18662f540498c02887b2fac5df80931825065e38f871d0086163c1b88373024602cc45787211762015c2c5836d020e246c00e83b316bd007626f844504a205642de801d014a0e8c3a387b10f7d04fe1b9917482471c7c38e87211762015c1b9858506ce00640cb85bd0b7e2d7c53b824f0052009c48d88af02ae0b4c26f8445087a02948ef87450e8e1d0c3fc87b1101a1eb43fd875701f6048c095813d859a1c7c38e836d06ce26a405f80bd171e2bac1bb829b02ce019a091c71f0e3a15f41af83730196053c50d87130b0a0d9c5f3812f027a04fc4d48355024615d221ec71d0e3e015c3908bb1032e16f45af85bf14ee009c45780291236093c00c83730b0a0d9c021843d033a13e42f78499025e26a402280bd151a059c575449980ae111438f871d0e422ec448d84df05a6055c38980fd0eb21fe44078620887b010c02b871d0e3e1c845d881970b7a2d7c2df8a770052246c1b8836d03520b44166871f0e3a1c845d891b923290b46166871f0e3a) (ReplayFast.packedGroup 6 0x256656b8a2b0b862ab24a7c7210e3a015c5ce85bf14cd24665668a270b7e2b2a096c7b9025922ae2d485970e421c742c5857d0d1222ac141478b8f161adc3d18834915b200c2f3878703ae06e2455c0b701761312454c59d0b3e33ac8588c96913716cc526488f80aa4262444ca350b7e2c12443c71f0e3a2afc55e86ab0d524362442ca5714b216f4524485f8e421c745278a74908f082466c45fd8dde17f2333c7210e3a199a41cc7230e422aec55c85bd155120b62be858b09961c8c38e8d4d1aae34348c48c9109461b765b985f316d9199e36e86670cca198c54c46678e3a1c8436e805d0cce2b423fec82d0ff920ae37787329043167c659480b9aa24234697480597261aac5ca47fb8b3a346c2cf90b1193d1efe02a80028f531654391871f0bca179c1ea81d721591dae38f805d15de1aa457847458d5e1ab400e47338e421c7402b85b50b6229d2096c5850afa0dc41b3835f05fa146c096873319e6337c282874519ce1dac2d685a9046e1ea4677476b99ce337c38f871d0b1e15f466e842908021d6e09e8b7b0d562de2399c5850afa146c1b3835f05fa1c7c3ad87331a460bbc689876b0f7e1d1a3b5cd1706e20d7c11b817b0b561dac39747338b2a1c8c38f87fb0e651ea637787468e671d6c1b3835f05fa1654391871f06e217942f383d5228e075c0db87890fda1f241dc87a90e6646223adc5a70b4a20842ca87230e3e1d6c3fdc5e50bce0f540eb81b70f121fb43e487bb8a0a0eea3adc5a50b4e336400b8d0c8eb335543abd0b1196504b62c2857d0a360d9c1af82fd025a33cc66f85050e8a339c3db87590eae2c9a3accce70e421c742c7857d085216a41c68cef0dde2d645d485b719c91d5e3db871d18461aac5bd47418eae445a096c20306ce0d7c17e85950e461c7c1b8812d0e8217942f383d5228e075c3d487c90fda1e240dc87fb21621d0e3a182008e8316142be851b1a46345c17782090f6e330441c813d8e3e1c745938b2d0d522caa096c74304061c8c38e861907ee165438f85e50bce0f540eb812d215a20aa096c37106ce1654391871f0bce201410040558b2e1654391871f0e3a0154364874100aa427c096813d198216b40088cf68e8f1c7400e8ad50d5a2a9a398c7210e3a00743228ada80ab1654391871f00aa179a1e0c5f1110e01c44e54055825a01a43ac85950e461c7c02a83c10f7501563ad859500aa0e7e1f283ca80ab0d9c3ac835f05fa0dc409680690e6208ec09e87471a2e010402a839e8eb71654391871f0b0a15f428d8741878a1792398c12d00d21d642ca87230e3e1d041e087308e4b16746a3413d825a01a43ac83b50e8204f43a385970b2a1c8c38f871d092e427c36586c905d213d43928405080633342d68d02892f0dc4034835f04760ed42c2857d06ce0bf428d84970eb62a7c593820d0f4d1d6e1da85850afa146c1b9806922ea10143d389eb00ee2a8224bc3b50b0a15f428d837300d245d43cc820d080a1d6c0878ab6825b125c09e880b007a20e4660909f025920e62c7857d0b4e16b4214412d901600f401a858f0b0a1d641b38497027a0dcc09680810e3a15f41af82fd0a36348c144882b1a2e10a437785a91a3d20ae2d385a51043330400b8cf69017125c09e85950e461c7c61583c18782179209ec3f70eb20ed43dd80350b2a1c8c38f85e70eb21d1c1da85950e461c7c1b8836703ae08042f283d507721f243f6878903720ba409e8805a1621fee17787ef9a861f862ce8d548f77163c2be8741085d125e2ca87230e3e125c3dd85e7007a00d43ac837106ce08048588d130f8b167468d439f9a460bbc2c2857d0a361c7c1cf86ef1a3e16ac66082090f7f2a843548aa4873f1c7402b839f0bea2cb23ddc49718561ee62ca90be892f1654391871f092e179a3c8c6a90d5e2c823c6d0b11835125e2ca87230e3e125c02cc0590bc9125e0eb87590e8e165c2ca87230e3e1c742f283d50f22125c36586c905d213d439ad0e30371125e391871f0b2a0dc43ac85e507aa1e340eb874706be125c1018237036e16b43c487ed0f920eec1dc85052311125e2c2857d06ce1d641af82fd06e604b4391871f0b2a17941ea878d03ae1d1c3d487c90f821fb441587890e6a06e424b814b011a024402682ef181d1ea61da85850afa146c1dd83b90f4e1ea43dbc5f70bea015a3d4c723073e17c4551810d12b11e9e2828d4c892f0d9c3ac835f05fa1d1c0008597036e06e414182b5092e08243ccc2ef1a991e463ac83b500811e360eb87590e8e165c2ca87230e3e1c7430c8203036e17943c483d50fda1f241dd84f50d9214142808d430eff34cc2ce908d1aa91d663ac871d0b2e165438f86cb038207123bbcccd033a2f623acc03b0b1e00fc2ca87230e3e1c742be87590b4a10ac30c8767837e179a3acc03f0b0a15f428d8373007645d41b38037025a0dc42c780b10e3a0d7c21787591a4630ac68b8767038e08f414485ab0ed71bbc68f47678e461c743b3876b1982083c443887f0be222223b5c71d0b5a16ac67b8d1f080e1bbc45147678e461c743b3807100e6272c2f889cc8eb300fc2c2857d0a360dcc01d9175006e0dc42c780b106be1d643b584050806353468185050b5a08f43b8c77110f201dc442477180e201cc4e4476b8e3a0dc41af8c37188210042828c270b5a16a411e8c3f0dde)) (q (ReplayFast.packedGroup 6 0x126c66241c599c2126c66e412b825a07142c5857d09860db41af82c30256427c0088cbc825729342cb83730b0a0d9c3cf8283148204ac1648b0112ce0434576479f86be0d9c17e4795880a101c67b430b8b2e165438f871d14c507162ca90c303890b260968011197a0a7c63b41c58afa04b403480550b2a16141b8836d06be071411e86110616074c17d851921f219a41b9812d00d245d42be837106da06a42c584c305921e3605b80f2859329344c08721129e29d4444857d0b0a146439082c90cca29bc5c8430b86e20db4096806906be071411e81a90c22162c2be84c3037a460c1858669911e0b0a198c49b1a650c2e02a85970506290405b90f906161dac6a18d331a461404455430b859229bc5528a3b0cd2226c67f42c999b20a7c64842a19a06126c69442118806345a0e2c57d025a01a4391871d0b1e16bc30c87b9085504b62cb85950e3e1c740968a630fb216142be8519038a16ac2d6858b0afa130c2d3871d0b1e08446208c27186e10c461f8c2f0f1a1bbc24d8b948423071409682230f7e01542ca812d03aa07142d585ad0b1615f426185a702e206cc2cb87210e3e09cc1368b61016e19645878a4f0cce296410885f30dde29d451d8d0c84231c74389801d00ae017416482490662055c16382110f2a20343d5879f06aa0a8418580d515cd07162cb85950e3e1c740e286c9213e332451585850afa2c263dc851695e32ce42df8a3e95d70a1432c4ae98b3a3542554d0b1151b167c6584a6f8a062c520e2c1c50f7d29ae8588a378b3e32a2455c7230e422c2c58485bf146d226e390871d00ae2ea42df8a6e901716142be8518900b16142be851a8ed71dac3a2871f00ba1dac3558b0c838b22ac2d485a5025a1c742c5857d148202dc05d84c7038a310461b8c3f182e2a3461741c58b4a16a452080b70176201402a81c5083243e2402c57d0b16131c38e8cd9199a33546378a8d198907161b383730b0a04ac05d80b716c229042d485a50e3a0714402880b1a862aa469f480b8b52290405b80bb0b2e0db41af82c304fa15f42c584c71016226c6ab8c9114d634ca44dc5970b520db41af80b7058609f42ca8371154e430c0d4889b23392aa6377828891371c842cb871f0cae165439185e506ee226a553c7230e3e015c5d186ab166d202e2d285a9148202dc05d880500aa16540e985971552190c8c88aa70e8a1cbc377850310152aa6861919c900b15f42c584c71a9a352c8498c851a52127c40241c58176165c38f872104da19642c5858509222d8402a81c5037a023c1c6837c954f34cc2808d22915704b42cb85950e3e1c744558a6385f61b2a455c12d14c616142be88ab0f72146a545c7230e3e431a4fec721113627f2455c7b9154e2a2c312868311561654391871f218e163c54585a30afa10a41af8373154e189425c814b15512a9e5458aa70f7e33fc2cb87210e3e1c742c5857d016e131434482690cb22b862ce8d06954f2a9c3df473f8e461c7439f4aaf8e3e1c745b88b730d522daa554c055011d2a9e2be85850a322a2c390871d0b1602dc262868904e6005c66c89a7154b1c7c38e88050e8a2cd43548b32954734a424e8c848fff205c3ff4a9b8a022daa545ca8b0b5d2a363778503093e2e52545c36d06be1efc05b82c316c229042c5857d0fb2130c02a85970b2a1c8c390871f0e3a08ac30c81d5083e09b432c8a4f1516343465e8cfb18ee33dc27f8a6b853e127c5804a47948e2d542e08a6a9517005c00a8c6e95131bbc35b489b8b6216d444d4a879a2629a628283bc94c742e460f48058e3e1c744028b30948f1c8c3908b531742170c53449598e461c844ac4a278b7e2c62454d0c303511ea63d48a471a151ea651d8a268f1b01542ca84f509fe0f4c61546dd8e461c7436e8ab4825b04b44548ce4825b1c742cb85950e3e04b436587210b1615f43c685a90fb21efc13980b70f51295e0ee81b88f531314344478d8e3a165c2ca871f025a1b2436587210b1616142be87a90b4e16b43c687d909861efc139826d16c202dc32c8491149e29645318a8719f631dc6838c53093e295a543c5ad0b1615f426185850a2e28ec86480550e42023c0bd894f14ea17c453ecaf70cca2dba53ac7230e422e5c3328b0294c733fc00a8c8094b3162c2c284910e4234dc6818d2918be351c51d8a5788fe1a4c5c34a4f8b161614248837306da040c2be84c31a1634bc6318c8d1aa211fc24e8a0315fa033c4844a4d9476291e67d849f18ed28ee24d84a318f927f639189fc94530ad4079478d9866167461d859f0f191ea638e85970b2a1c7c09686c900aa16142be837106be28a451d82370f521f6428b8419115b31cc04747d981761efa3d4c5950e3a165c38f86cb0d9213d451d8a4705d21c8c84f8cd5197a1ea46608513198a126c23188ad0fb11ea620087a8949342c464a4a47a13e333251dc71d0b2e165438f86c909ea1b2c17487230b4a427c66a8cbd1476144c20f8cc50c32126c10184630fb2200c3c381ba94771c742cb85950e3e427c66486c90b0a15f428b8a2b8b3a42346684a29825a427c60f4a279a5e127464649fd94c643545a7485f8e421c7402b8a4f10be17045ae49cb8d6e43a423149bd8b7a2ac24d3cc6f093a331248cc7230e4224624d2c5bf0b822aba4c0ccff002e33224bdc71f0e3a28c451786a91451) (q (ReplayFast.packedGroup 6 0x253c34981a921623342150c58b0afa130c3df8d371a960a84513869314d6351a513c6a70e421c7c38e85850afa2e6c5ce86a90a322e4209ec13d0e8a1d6a43bc87700aa260631d888e9233015c391871f12311d6e38f871d0eb5246659486ab16fd21de43b88ab80aa22a6320888f8b96166a442c03b011d21de2e58876910700ec0e9487780aa166c3df87210e3a16142be87310c6a146400b8d031a1633fc6868cfb1a0e1bbc34985031751217e8618c9c906316742cf90c3195920665748d3e9017140c23047d980aa166a3dfc0550e3a1c8c2e886150b1e184c2be822b0856174485f47438c76424434347318e3e1c7431f8a628cd3140c231466787ce0f3a2e1c6930cd9170639188850b82170c2df8b468b831c8c3908b7d0b822d2202ac7d900a904b6401881881bb167c64a40db900620c202ac12d00d20dc41af80db0b4a16b42d4823d01ba124c02a87b90cd2199c0078cd48cd3036c2d485ad06da0d7c334430b87a62904001413f8e461c845118abb0b7e2ae2095c00f1991015606e849301b616b41b8836d025601540d783a90725015609f812b00aa04b403480db0b5a0d7c1b885a5047a16a42c2857d0616146487c8731041e26042028d131a46347c3778a6f11351cc66648cd5198a330466c84ff0dde226a09fc0db0b4a03742d48d4b1a52127c4478c84825701542ca812d00d2036c2d6835f06e2169411e81d106e6163c1b6838d025606a40d781ef01621d0c016412b80aa1654096806901b616b41af83710b4a08f40ea80dd092616a42cb87210e3e04ac09f820f115634fc3338267061619646a18d3b0dde1cc209fccc919aa217c37790f319b104ae06d85a501ba16a43908d4b1a5234dc42f86630616202c6a68503148d0376096806901b616a42c5857d01ba04fc513812d0b5a16943dc806906be0dc411e8883025a01a42d6835f06e2169411e871d0f722b443908acd0e462b2c2d4838d155616f46648d370f7e34fa06ec12d00d2036c2d6835f06e2169411e85a900aa16541b9858f0b1615f41b681d103aa04ac45481a9035e07bc0b380b1217604fc06e83f710ed22a648c88a890170c2c405491981b616a42be858b144d22a6095812d00d2036c2d6835f06e2169411e87230e3a22a43db8acb0be22b42454c12b025a01a406d85ad06be0dc42d2823d1a6e246403b80db0b4a34a4096806906e616142be830b1a9a14648ba8503140d04ae2ca80db0b5a0dc41b688a9025503761c784c701ba00b23a1c055161d04ae096806901b616b41af83710b4a08f42d4858b0afa04ac3a18a27911e131a3dfc6ef213e350a3a1c7230e4229545b68b6f0dba16fc69b412b825a01a42d6835f06e2169411e85a90e3a0e341c889fd199234dc69f820f15a21bbc1858d4281b704b403480550b2a0dcc2c7858b0afa0dc41af812b0b4e16ac21884c3144e08ec3df8795038a1ea4150820d0e86084420383cf1a16199c0be88ab01b60f9c0584743825a04ac2d385ab0f7e0a8451381c5041a1e541b8835f00d208ec2be858f0862165439187210e3e162c1b38ab9157620e42df83b3144606743a185e68f7f15f42c285950b1e04b4034812b0b4e10c402a858b0b56130c1b8835f144e08ec515821107a61c742cb871f0f7e1b2c28c47bf825a04ac2d3857d0b1e01a4218858b0b56130c1b8835f144e08ec51585970e421c7c51d817d0f7e2d8405b826d110619643db8a59149d28ee02a800304e60602515c5ab0b4e1c8c390871d16da2dcc5b786dd1a9634dc33285bf15ee05f452a4a278b2a15f438e85970e3e289c2c28b090d91036e2c7858b07661efc06d802a944f04ac2d58a2b0662289c2be858f025a01a42d3843100aa1c7c38e85850a3243e41088a6f0eb528ae09580550b2a289c0ea817f0b1615f42d584c30b4e161428c8a2a945b1c8c390871f0e3a2c945b68b7316de2dc452a85bf0d56350a515c57d0b1e04b4034843100aa1c8438e90f9154a08446ab8a7d16e50a861508d4a90ef220c039807710ed289e2be812b0b56163c09680690b4e10c402a85950e461c7c2c2851921f2084451390c70b1615f4261871f0e3a222455f8abd156e1aa41984a278afa161428c858b09861c8c390871d040622241988a6f16ee2dd45bd86630be6352a444c6dd11123532455c721115522163918721110907160e28cee934f1c845138a3c866334341988d5685930b2466a495983ea074a3caccff1a7e126c693412b8b1615f44ac812d0256168c3ca87b900d20d7c1b8823d0afa163c21887210e3a0dcc34482b9029e220c00789a694430d9c1af909f05f9269e4d38cbc910701a439187210e3a0dcc2c78371156a2b2c5688acd138e17c40388d37110624642de80b3004e2aaa3cac57d0b161e544acc88f09891e56096812b0b4615f42c78069086201542c2830b0b2a0d7c1b8823d03aa146487c82110b2e1c8438e8689210a256415c82670f2a2adc54789a594de35523cac7951a06083c65e4795934e083c55142118f2a084468149818afa161428c87230e422ae455d8ab7144629bc2df8d4292b315f42c7806908621c8438e8689057225643ca86dc92b30dcc0349175212632140998a06825704ac6858011025922ae4ac89a5145a16f451048898b0a15f428c8aae8f731ee4103820f19cd1ee68ed8cb88257223c09542c9997a) (ReplayFast.packedGroup 6 0x15422043a389a6163c600857d0852065c02a87210e3e0e6c6138401074620e455e8abb088333944438d430b8e457c8cd43a3984e10042c78c010afa134c214819700aa28b46118ce5020a06141d1805715c62db21d1c19719ca08141058bb5145a1c8438e87130b160db422085f30f7a2e0c4078811100e202426e87a32346452c1d1857100322b9489481071502241c18782d311112db66a180570dde46e469f4a7f8e460dc41b38cf317c608341048c4119b242dc0ce8c0f040232d40ee8a7e95c71c843918b7d032e015438f858b0afa171c2f285e722be166c1fa863d0c6e44ac2618ae316da19243318d50984f33fc611c58f180215f4269842918352b5e3db87230e421c7456b85f115b5306e39187210b6616dc56b87b716f9305e2e3915e955b1724333c0390ccd1cfe391871d0e7e1edc55685f11561304e5ec8d3703263332600c0550e461c742e2861497ff17143094bfb8b920f3a2bac2db0d450d4e0ac85750fe246dc3aa80a306a603f25fbc0b1015e09840184bf18b0215e427684e7229d2fbe29a851a847308e411d8255030d2fae1a5814c97cf00a4171810697870e9c1be4bbf811e02245d8c25701692eb60048dc0975700240098d84974709a40b44ba18ad210a25cecc8118fe0dd239ec04f0e7a1f2a5cdc63116bd2e668d19152948f291c0dc4b978296023a5c9c31b04a60dd25c8c5a507292e1e1ea856e97030ea40d74aab8c7e0a445554b7f89da040a5bcc29502d92dde8a5869a96cf112c1ca4b65a28a1be2547c16f0502075c5474b6385ba06ba5afc29504fd2d762718567098d2d6e2458b46961f2c3c3e54b5581760a0a594c00b16512d4e31e847508e6129c5994b4f881e2c2a5a5c6d10d960d243944b4981760a025a3c3d506fd2d06245837c966b06a40154b338a12143c2c94b2d89160dfa595c63d08ed2ca60028e72964b0ef4590d10b08c12c662e6915e96032c041dc442d8a0210b258ad10b07792c3e39381b6961b0ea41be4b0b874a0e52580cb010f8d2c2610681b69603431422f4af7888e0dea579c00b1b052bb61fb8131011d2b9e1be837b09c214f42c94acd88f20df2565c63f22252abe3ed90ab105b14044164aab85e60a02552c5cd1547169c8af4a9b852e4452547c2e9037129f62d3821d033206121f9c3f306fd29d624d849f1e2129be2808395072e0fdc249842c94d71404531c80322160eea52cc24903c929561188184949f18fc05b8a4d856a0a0a523c1d702dd20ee3ed845e90470ea401648178c7e203605b82829007140423147f9a19615d23fac5370a310f062fb83c0892f06cc24b47f38e2e4692185c5ef061515c638c85708fdb45848aa41c5832e0712367c0b70d9d14c638b85308f7b1c6c8e347b185ba448234dc7190d351bde38a86f68df31c5437c46978e321a5a36cc7170db102960ac80a481fb055c07e40f982ae03e207dc15701f51b6e38b86da8dbf1c5c36f46d78e2e1b5a310c71b0c411e5e3d887968edb1ec43b647a38ff21ef23bac7f90ee91d963d187648e9f1e8c3a7473d8f461cf23b1c7ed0ec51d363f6874c8e771fb439d47cf901a1f3a3c7c80d0f1d1fae41187ea8fc7208c3f1479d90461e723e6c83b0f991d8640187608e6f205c39b45758fea15d23f8c7f30ae91eb63f8857486ab1eb41aa47ab8f560d52051c159014505060a981408e531c74394465f8e3e197a520c72122791cb60b0872c8d2b058434a413782be04da050c159014128f638d8af2947701548d84a2d8f6e308a05ac161016902be0b080ae8167058405940b182c202c2094c15d0251049e0ae8126829f056c0a7414b82b6052a316c7230c59041e0af81068207057c08146a58e421a92388c71d0e211a8e39086a28d431c84350469f8e421a7a0a6c15b02991c3e38e870e8e1b1c74386470b8e3a1c2a384c71d0e111bae38f86ea86e700dc1b94a2b8642451a513c03f21f1265e0cb8cdc92b3169c5b147af86aa15d48a687ae8f4b1e941aa488986aa1ec43d748778b4a10941cc485f806a029c031482d877611841ea90d68f7f126c219c4ff085b0ef48858462847f10cc2bd842c847308e41ad823e8e8704cc4e141978b96065c67f859f10bd065e2e58196838f00ec111808e832f01540cb81c7066318e42cd41e1807607820e3c19700aa1c8438e858b0afa1d0a0cbc197038d0a863498119132d071e43b82a112b2163c3df857d0852162c3988d571a460cc48c486410176071c14182b50996324441684a3156a05e4516433185421cc4513887712b2163c3df857d08522224185857d0b0a145c2c584c31a4634cc1988a9a9113162c2be84c30b1e1efc214803b044643cc691833123122222513c2a10f7e1cc46a6495999b21cc62ea8730929f18f42cd446988d20df2455c7210e3a015c5c185bd16951f2635b91070f910dce2e58958861708442008c2a854322ac15041c78176190402a858b0b0a15f428d847709960ad40c481c700050a862e580550b360a844a78373007e15f435387bf0b1e289c0ea822308620c2a513c03f0f7e01542c785850afa09d428c90f908621ea6111818886e7162c2be84c30f7e01541b9858f0852289c3d482b5016e0624079822322e9289e2c2857d0d4e145438e8aaf0802347c53786ef1729253e2c5857d098621dc1b8836d1992335416486ef144e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5c85583bd00061d141398b44827b167c390871f0e3a16142be8659211a42c41338515194232d427f86ef154e16c45d4409f8ff6344a049c29d0146013402a859b0b8e04f41fb8ad7080a0e541d4801d0c9215c404f85b10bb60ddc02b91af012515c669d8d4318661bbc01a8084803b16743228d3f1a861bbc00e413d853a028c02680550b36171c391871f0ae20f542f681d7027a16741d1830b1a86206c40a90ab0f0a0ef43a281b8827b028c2b78001053a013402a859b0b8e3004390871f0b1e16142be8649013e34ec6a18659211a42c458982670a2a4254217813c813f1c8c38f85ed0002167c3358ceb1aaa32b437781fd0e66137404f88150f0a2a3a335c59f0e421c7c32c90b1225220ac65a457187721f0c409830b0ae219266a88aa91a7d15c61b8836d06ce0d7c1fc859f09ba1bbc3ac44dd80ae16c433543f99a76350c377898507ea0212185c59d1a7e350c377801d0c8a19aa026c0550e461c7c1b883670b3217942f383f9009a06240c283f5061608040ce82b50b3a2f541a9c00719010c2e051871f0e4616642f283e500aa01340c281890bce30042c7857d06e20db40f881b107520e541cb842f0cf60d4c073918c809b0fe43ad83f90616013410483a38b4216741d18ca487f318d4185804d0f6e1c7c39185990bca0f542f383e507ea346c1dc87c12166302c0eb83d5231e013a105c83119d50136391871f0b32179405180550e421c7439f818907ea082c02b801d15b602143248d3b009a26f2105c30b07f218ec31f863509b9024e3778d54809b1c7c39185990bca0f9468d83f51816028c02a873f030a06242f381d707aa0dc41b683a914a22f7c0d883a119d606dc3c4873b215601341dc809307ee30ec105839887f318ec38f87230b32179405180550e7e062418587210b1615f431f864104d60ad42b884c7072e0ddc1fc847f0db91926324826b15251cfe38f87230b321794051873f0c7e1ddc09180a30e3a16142be83e50a2a2b548cc85bd8e421c7456d805706e20db42de47778e421c7439f8adb00ae028c1b8836d0eee16f469f47778c7e1cfc38f87230b3217941f287768b7b16fc2de8a3117022ac23bbc71d0b0a15f431a86410a2a2b544d287210e3a2b6c00e86490d262a4c6a1826f0e8d1cfe31f873e8eb71674664473f8c6a1fbc185863b0c6a1bbc40c471391ea03444ee46dd95862b143248a908ae334bc3778d32827f0dc41b6836706be290c09f911689bb35543778d50892f33cc3778cee87f3319c3778c6287470e8467243538b1615f432084c686173004164cd37042308442ce90b11a8d084651b8d36841715f41af808d01d2052a09fc20d0412307a051c4d30b1e30042be8429032e0154391871f06e20d9c0518cf71a2e04fc10585e704020b241028210859333dc689858f0b162f3c1d9839d0e7d082e26980a31802345c689858f0afa10a41058c1b0e7d082e26980a30416176c6898377235e1f12105c4d3032e028c09f8d1319ee015410581850423005c660420b8e461c7c2f6912b16461f1209fcc0109a6065c0518d1719be33dc2c7857d08521c8c38f858b07ea17941bd85c70766348c85b8c2b0616083426e40a39802028c69b81970b1e15f4269842900aa0b2461b82110746082c0c287b9027d082e60084d30422065c673858f0afa10a41058d4d110e1b743dc42c98592000460080a31a6e340c0cb8ce70b1e15f426984290e421c7c389858506ce01a484a8c07025e125c00c85710f46009c0148a370eee427c5108d4d0f4e1e6428d875b12e62ce459d88fd11220ffc1fc85330232137c1a947a399ce015439187210b0a15f40c28ccd213e28843d387990a362bc459b472587aa17b22b8c4d3032e300402a8571199a061436ec19d146d15c667387230e4216142be909f14421e9c3cc851b166e2ce42de8b16892f300405181971a6e340c2c7857d09a610a402a858b06e20db41af83b317b202d41ce808d0296125c0d782b50311125e69b8ce700aa1c8c0c28ccd1826427c5108a4b0f32269a220d0cb10990e8e61b8d371a06163c2c5837107662f64059837b073a0fd44498093180d0b2660080a31a6e134c1648c37032e339c2c7857d0852082c24b42c98b1e30042be84d3085222b2105c0550b8e457c39240a389a6300405191c10f6e10044cb84d3032e30042c2857d06ce0d7c0e291890a360bf428282ef1541071602a85c722be2b82051c58f0b1630042be84d308520e8c39f83b3032e0154391871f06e20d9c22080a30b8e17942f383f50402166c31e863709861b740e28209059208160ce8184814711042c78c010afa134c2148197014633cc67287210e3a1ef402b85b11705028e2c78c010afa134c2148441145a162c1d1873f076600640cb87210e3a082c102820d0f46009c01485710f7a015c5c180a30b6242dc61947bd86ce0d7c2f982fd12311e8e1048a2d00aa1c8c2c2857d030a041466c859d0e6633442f986a9211a14545ba40a38e421c74389858506ce015c5c188a3120e056422280a305a612841aa8311025e26322b8c209041a006438e837106ce29fc6208cd90be642dc0ce8c0f040232d40ee8a808883163c600857d09a610a4391872115722aec2d8844089bb1c7c55e871d157e0d9c1af86ab05fa2a7a220c7210b1e30042be84d308522aec38f8abd032e) (ReplayFast.packedGroup 6 0x470a02cc197003a080c391871f06e20db41b3835f046e171436e91870bce0fdc1ea81d70ae21d02026c04d09a61c8438f8d1300b24234693812319ca09342cc85c50b8e195c69b8d4308f213fc0518780849b134c0268d130246339402c908d1a4e007410180550e461c7c8de85e522be075c1ea8d43036e13fc871420ba1560eea091c05900aa024e2e5830a80b3013400e87230e3e34ec12680590b961d9a02cc04d1a7609342698d130e461c7c1b8836719ca024c24b81230b8a1b748c380590bce0fdc1ea82010e660ee2091c497009a134c689824d003a01542c2837106ce0d7c69b823b006a020c03f812f07320e5424983a917aa048c1058a6b1a4e42841a9420b809a134c68987230e3e1c741b3835f07aa0edc1bf85e50b8e350c17e820b051217c45534123809a134c6898ce50e461c7c27c87330c91024e0268ce51a76093400084d31a2600741b8836d06ce0d7c67f812301261ed433586dd047608dc03f8389092600545148b9c8cd7134c00e858f0afa020c215424d89a60134689801d04061c8c38f824d032e048c67280930f6a19ac2e28745a30e179c39fc3d503ae15c2335ccff032e1c8438e837106da0d9c1af82370712000c2498015173a02e48448794849b09340d983a2849b09341fb804d19ca125c27c866b0e67013400e820300aa1c8c390871f0e3a1f0c3e587fd0e4e06dc0eb85e702d616642e285c702f234dc6a186870d9b17f469f466b89a6013468987230e3e19261dc83d50bca171c5438d42849b00740268ce500aa0dc41af86dd07320e5411d83a90b1e15f41b8835f000609341fa80b5011203940a5424d8926013400e82030e461c7c2f6837f03ae11e423381b71a4e20ec3c44093803a080c391871f0f0a434c0db80930771048e26983f70dba4702026c59d0099025e1d0819709a6007402a858f0afa0dc41b681a90362256411183a90e65013633586490b96134c04b8123009a065c1d0805506e20db42cd862f1aaa093436685bc8c9319243354123832e048c2c2857d0a2d1cbe0bc86868cd7025c335805521cd19ae04b801d06e20d7c3354105803a0dc41af81050cd717148dc8236841716142be84650a29041631787d8812f134c38f871d0b0a15f4335845b012e171c082863123090416082866b012e1cbc2e3859d04151cce21783948e5f171c00e82030e461c7c2f385e503ae0f540db878921561c9628083ba812f025c3f0809706e20db41b3835f0b3e1d5a335c0970cd61dfa36ec0550e461c745ff466b820a19ac86d85c7003a080c391871f0e3a18c48de85e50d961b240eb81bd07aa13d46708b0f077519ae2e38055129d041604b84d31a46171c08287c48c2717142cd4571961e0ee204bc09703661a9c26988050f3e15c43098aa70b6219aa309c7230e421c7c3a286a9167e16c45a145718d4e025c0d9879f09a620142b880568b7b1b7439240598e461c7c02c85e6892f007402a87230e3a0dc41af8237046a17142128612812f007424b85cb0b7a025c8de47258e5e1d1444d46498b962a2c00e45bd892e172c00e87230e3e431c26986a7100a125c1d0801d06e20db41b9918b16c216f432486dd035241f44ac876b1a96345c33287a70cd51b7639187210e3e1b743a286a9167e2d0c2df8a448dbb1c7c553866b0b7e29b43558a3e8cd71c8438f8ba70d562ce2324c49707421bbc54645bd8e3a0a2224bc6a709a61674675846919ce125c02b88050f3e15c62d887210e3a2ea43a28b4489bb162c2be80bb016e131a234c5c500aa0c2e31a859a859301541b8835f030e08da126c01d0e461c7c2e582c90bce06f412642c98d4e134c00e80550e461c7c2c2857d0b96166c2f381bd059211a428a424d8e8a1c7c38e824c85931c7c38e8b1716b21aac5ab424d963a1aa458d421189a6347c02a87230e3a0fdc5ff90bc827f32a465885fd196904f63c581ba820b01548af404d803a1c8c38f90c70499007600e85c9009a1f6200ec04d00aa223c00e40dd8b9607d401b81d081471c8c38f878521a60ef41dd87b7036e024e0eb8724810b468c3d6405da15e1e2200ec0a3009a01542cd85c718021c8438e85850afa0dc41b6836706be00740c48687010a34dc6898ce51a7e350c66481050dde017414f8b9d2146145469384ff15a9021602a801d03121c8438e804d0d0e166c2e38093010a33bc66a820915d233546ab85850afa0dc41b6908d216214541858cb0810b024c0518055003a0624026859b0b8e0dc41b6859d010a16f43778d5519b242c465a81a9032242a43328a1e810b0074049859d18021c8402a871d009a1a1c05181890b36171c09f813d00ba021466890b101b9021614f8209211633ac05b9095010904f624b86ef108d024e6008210803b028c02680550b36171c600801d024628ec15b8093027a16142be8515013e0b24648801319b10b26164837106da34b46628ce121624204650830b835206444bd42c98e421c7c27f82c918de322484586590b7a2b4c13386ab15410b262cf80131492334209ec59d012732040098cc8803b3004164829d009a01542cd85c7013e024c09e859d061600746a1881b15ae42ac543413d813e1c8438f85850afa192409e8d3b1a86195c32c908d0dde11e413385151a4e1d1c27f87b7164904f604f829d0e421c7409e8d550dde015c26e85b11036)) (q (ReplayFast.packedGroup 6 0x14a621f85290fe12a3616b91689517003c0028da8829f02ec320814f05062a1e8868341029a12cc543414f8c8202ec1a3814f029a2a1e2b0847695030f9c1bd4a7f89d213841cb4a7184e205ba536c5770b0610ba52ac1fb03ee0dd238ec41108461c7426983a7072d294618f865e936f00f420c83ce8e3b0e2c4db837b0a7a0df230bc3990c2e18642e6871c949724745b3862c94930964304891d0f0129162d38a54948716ac8934a3b8b9e107c1e74a3785760622518c25d02d528b62d3819d0592081453e816d045e0074026c04d05be05b2026c02b0d2a0132513c34f0ada0532510c22106e9287e0f885e893fb157c362870c93e713bc275837c93bb175c1a2833d00ad26f62ad84d31373138c8b849b789b2158c1be84e109a5269e1bf83d106f613a42ae85350892134a4d2c5d71146289c1ca83991003156c400498588a602d24acc1f10bd507be2b38bea80ab07bc02a8959130a05ba4c6c4ff164903d60e981d102d605bc4bd83131319031607a80c4930b0c4c4c249978ba207424c6c33f130b09541ba497b82de0b740b54979834a05b24acc1ef00aa0b740b749238eca1f2a48ec4550c59246618f877e916f067445548ad8b4e08c40c448ab82d60c6c0b647778b9607b41b1816f063e1dda451c03f079d226e189816e910f13fc231484d888e10ba18ec31d02dd211e343868f1077139435248398ad21c3a418c31700bd20ae17180ea904306840c048198b5a0622403c03b044617442d3880703c1204624d842c901f144c595480983aa0c540e8480189c615f2096c12d10010f8e1f183a709a5201e0c281d1067a201616b87ee8ff707543f781d0829f0d1c0748567029d01662eb80588fdf096c18a83748fc3141435b474f88c21d3c3ee47d988aa0eca3e2c1850302165419e81d48f7b31a45e087b782c2057c3db47b982323122082c15b02be04123dbc19d00551ed60b0815b0f63088c04346498b5219223d3c29f11b11e8e0b0815b02be240442e8071119d1e7e32084728f330c7c2ee865f06fd1e562f385e9063e1e2e2a186ea8c13112c30482590c591e062d683948eff16543bbc5eb0bce1dae228862c8ed308942d381888ecf159c0a4475b89c2158c26947598d8a0a0a3abc51307a11d1e31f82808e8b0a5413e4741806a029c42f80610642459239fc03d0ba60f42399c4e50d451cc62708465098d1cbe18d83151692131a391c2e50d491c762b2871c8e43023438fc56701d20d1c0a5471d86921a0438646dd87ca2fea366c26501691a6627984e70d111a3631a829304f919ee27981028cd7180c316464989820e622e0c63721ed16f61fa837a8b7714dc29e84748b270194030825d0165007600e8b928b1f0074573458b803a2d4a2c2c01d166515f600e869889b3007426c44f9803a1a3226ec01d0f61134e00e859286eb00741ba449789360e22236c1eb03a111a600e81d1030a06240f582d706e904ae0958a1288cf042c4bc43f988320f4a1d1c559067645ba1d0c33b0df10e0e2ac833b0f5d0dc649780cf11790db649180d1116d0d9e31e912486bf260c4fa8109163d0d4e48e89b9021a26da185c4650a2d0936038806f0ae10846053802c838b46dc3b4419785de06ea09fc9ad146a034446c412b967604244d041238a0a0bbc86c4105856a03aa051c50108c1027e37789ca812f1aa44f94059807e074a02bc03f03a901560f7816a809b0674018401d89a6027c026801d00aa0e8c2348cea809b015c02a804d0e461c841b8836d074225640d485bb0b6e16cc538405780ae016402a84251866007467289590255007602a85c500ae01641fb801d04061c8c38f874480ab041404b805521be339202ac057012e125c8dc805700b20fdc026839b06f60f541dc87c30ffa00741018571020a0154051859b0b8e0fd409f81dd06150416026839b012e0dec00e805700aa028c2cd85db092e0e5c02c858f09a615f421780830e421c740b5800302f21a1c26e40a3809a0e6c04b837b07aa007402b8055072e124c02c858f09a615f4217808307ee080c391871f0b32179c0eb857106fa000c23c84671602338204bc05700aa01341cd801d072e134c2be87230e3e16142e583a1012e166c2f381bd0e62028c0828ca50b7a11b428a410580ae015439885cb0b3645ec1ea81b30b3e0e8c69b8d3b07f218bc69f40a386e20db41b3835f1042350a02cc04d073601541ca4057824633fc02b81c51a19015e0918cff00b2028c36e8d03032e013439187210b3a16dc2d98d0700ae2df408286ef0421048e02c80a30dba01341cd84d3024647041c18401073a2f641bd83f5049a176c51b82c9833a05aa126c01d06e2065c05186dd009a0e6c02a87230e3e162c2be83670bce166c100819d059200c44fe867b01c6132a091c01d04061c8c38f8123049a179c39f85e4849b01341cd824d0bb60dea126c5c70b32048c02c80a30dba013400e820300aa1c8c390871f0e3a17b41ea857107721f0c3fe83f506a60774126816b033a05e434384f91a6e1b346a144f987360e744558be317b21bbc5f04353809a0e6c601830b073a17045f9819d17710c2e2cf8c02849b171c2cc86dd009a0e6c00e820300aa1c8438e8ca5027e1cbc2e0412380b2028c36e8197009a0e6c00e820319ca0dec1ea8ce70b661caa051c4d30b1e15f4214842b0b8a) (ReplayFast.packedGroup 6 0x7c467845f18c8605440ae86d911122684165865112c516d60ad815d16a618941448931065a2344321815105da1e4432786511322258c16580c10517454c89f828a888311041af45b382b605744ce8109141d030e1af80c3166e11063558680818716341b586a302c2224422280c302b627ac0ae835f16a6189414485590ce619843178a110c8a16d42d98a3f162e25942ca85c90b9617c437d84410c4117c60ad815d051215fc2c8836f06ba17cc2f88aa1164e08dc214817907161a3a4b2c35f0c5e056c4f5815f11fa166c2d585a90cea19dc59880f101a219f663a801718d919161b7835d1a6a17cc550867d0b3616ac57782368187056c0ae835f16a6189414480c30b3e1a0431786450d5628442cd8b370cfb17242e5867c8d5716441b786058c5e284431640c382b605741af8b530c4a0a2406186048cfb350469a8d1119c617cc2f881228c8b0dbc2c8835f0c5e28443168b3702be23f40ad89eb06d616ac33a867703522cc40788a3f01a216d463f46258afe0d74387870d0ce2171423540c382ba25cc1b5836506de0d743278651165e2b7c0618c448c0b0dac2c6812b0d460d7c321815d12e614cc18886df106e2114421815b13d615645d9867302c222440af88fd06d605442c8836f0cc21bec65185ef0c5a2cdc12885b50be6222451f8aa1058e06a40bc867c86bf16341b583650b0e1894375835f0c0a04ac32286a50c0f259459c412b82b60574095460586be16741b285870c4a1bac30289ef1a8118161af83650b0e1894375858d06d6119c32286a512ed0d7e1b285870c4a1bac2bf815b02ba0d746a98d390b3e32ac303835f0a0a1aa468c82890b920f9438783cb0c0a1792303cd5306ca161c375857f02b605741ae82ef0f2233a414485cb03e2073c38786070bcd0d7e69c859f19560dac2c686a50c4a354c1b285870dd615fc0b0815b02ba16441b7835d02be25cc47e889116762ce418885330b62137c16986df166e20f4316914b0b8a1a5c5a1866118121c340228047051229ec2f0835e8c4b267c3558d2b0afe18941ae85c70c7e1b4c388858d0b0e12442cd837f0b4a0f945ba85011a311aae2bf862506ba171c31f86d30e22267c355859b199e169400b8d0496eb34ac6a7858d0afe056c0ae8d050986126c4ca8b310212281a577c1f115dd267e312859d133d2bbe1b7835d03a6073c01d823c93a707c40e7499f8b8e15fc1ae863f0da61c442cd85a70b4a331c00b8cfc92cb056c0ae899e8cfb056c0ae8aef13a6042c4b2462596b21bf46018d450b8e18dc0ad815f0b3616a433e867f1a0a03c46438b751a32100460086251a552dd62bf859116e9300e5ac86fd0c6e171c2bf85910b3a166c2d4867d0cfe300c6888b7596ea0f9401e84310795300e1b7836506ba0dac0ad815f01e22e7467e8b590dfa34d431b8401180218946924c01893a10b25ffc03907a12ade2d5859a90fb05840ae887d008e252a450c16102b627ec450806f156d284e31c90f49423171487b47af8b8a43ea356c36f06ba08d42d3823a8cd716441b7866a8c43094431046ab81762d542cd8477056a2b4a32fc6ef0cdd12862e483a180720fac1e843558b922dd20e2c0bb1692197c23a413b838a029209cc405041a15c204bc0970d5a1aac50a4097812e27aa09ac0bf0905047e2ac83a0814304d422282510f5e0d5408e811f09424724050813301f104d6128813b027204d41aa84a123922842339c15b13d6057419d8333051219cc577432b82b60574195832f13b619cc14446818b1a0dac35146738b1a0dac33986a28c4b02ec14186810c4927be0ad815d021e0434356893692ef056c0ae89ef021625da233c15b02ba119a463c15b02ba057c45c810b118d2846050811901f1267e4cf8109142127c60848533142523460ad815d02be234408488be8f23056c0ae86af0d5604aa354c15b02ba1aa4233c46713e10d7e0ad815d0f220d7a5fdc57f0b2200ec01f842e97e717342d390e697c70f9c33383d1136e13e41bd4be185aa0b0a5efca7f09a52f6629d916497ab0bc4140800103a52f3e3af8110977313b40834bb5844606125d4c20d0bf52e9e2b3814a9147175c4514b9385c2194c3524b8384ba02d25bec48d091e134a5bac3e507a12db62e8822b03a92d9e1cb844907312d86191825304012d6631b85c70da52d5e334850322752d4e2e386310dc21b425a2c601089618b25a1c1fd21d60fd42f487990bd52cfe1d48396889f14dc1be844f13792cce14a86350cb92c96113821706e92c8e14082d505052c761f383cc900b0cf40b7880502d91d6e223863d0b7618f4595875b08e92c6e17b82b316a92c4e27f8b0f88c243a435a4b078dba15741e84b03893e027a580c2750b352bc62cf8c689413056c0af8b031412033c4874ae982b6057c5838a0d019e244a573c16102b60222572c16102be00aa571c16102b610640444ae182c2057402f4adb82c205748704ad782c20574030464782b6057c05c86468663168c19846db86221b6a56ac19319452b4e2c6857f0b5616b42654ac38c6a09fa558c6c30e1d2aa616c8186954f0b7416a8186953f166418d831f0bd5226e2ca81a506ea07b444d81d2861714d42ad830a952700ac01884570e592a4665f829f18f12a3e16a816c899b00c401584e308ae134a264c4cd0af213223f8c4e30985))) (q (q (ReplayFast.packedGroup 6 0x7162d582c10311054631d82b904fd04d631a865a825714e4375412184a608d208dc3190d761baa087ce9b1d5e1004750410d82e603ec151879b0ea103f62ca83df06f611241e740c38d8a157c38740a1817e03f424187f70ea5026e31b911e812f14cc36f404982c2056c0a8815d02be0d7c3218b53013601243038719018604344f588fd1122025c26f82890ab2028418683090242046c1888a7b15be2cec32a85e3165e2c7c0ef8528814301240ad810d13d605741af8b53012e0a2419d809b0c0e057c47e82d309be058444880c30e32190c0a880a114f6092c02281e50f56452c3c7869b0b3e079a050c049021a05440ad89eb02c22244061815f11fa026c303871905a605741af8b53012e0a2419d84df01422cdc2ac86430bbe17840958b1f0a661b7c21f8084821b030c04d80490c0e1c641af8b530c8605840ad815102ba16441b788d102120c141698879012e0a24197810d0b66043c095879113e21b6c41b88430c5a211444485ef048e1be44e485550c1227ea087c04902a2026c30380c3060a2344169816102b6042443c815d06be2d4c04b8289065e04342d987190bba177c4fa835300ce011c1258c0d0f560bbc3c781e2821b1c642d88251088a0d42061c09b0092181c38c835f16a6190c0b0815b02a205740af897310da22fc49884df05a6025c144855901860c0c1838301129626844b185e30bbe19544c185b3132214a42d88b768187030c0ad815d009224c41af8b53012e0a242ac8973065a026c303815f117e0b4c26f816110da1c643218151021e092c128810d129616cc09585e10db2260c8d1843f0a5e1eb2087c71902a216441b781e50f4a452c422869b0df216c42f7810e8187056c0ae835f16a6012404b828912e624c4196809b0c0e057c45f82d309be1c6432181510b220dbc17687910c6a030c08681e522961a6c2d8810f8c5a16ca086c15d02c221b44b9824b04a2252c2ef85b281871714024815d12e6056c1af8b53012e0a243c8809b0c0e0dac1b7859b142216942d380c30b7216c44a085b3017a06a2061c04902ba25cc0ad835f16a6025c14487910136181c2c6857f06ca34f40e286630986265204bc57f06ba030a024c35f16a615fc0ad815d06ba012404b86af0512030e387870d018318bc5084097809204340ad815f02ba043c458809b126a137c0b0886106be2d4c3218151012e24a421f80c1126e35041b5815b02ba0d941b7835d0b3e16c465980bd126503062918719051620fc42087cf0fa213ec1eb409782b6057c0ae88b1126a0b4c26f8643012e1a6c2d885b71266030c493409782ba05840ad8861103e20948d190cb051624dc2ee89330b6228f2024c09b06be2d4c321816102ba231c4bb84df05a601244338097018225bc09a869b103e20948d190cb147a25d42ee84670517149436b413582ba190c4bb80c112de16c42db897512da030e1f283770bba348432b85010c6634c2060c15b02ba24942a6816110ce231c16984df0e320dac0a8836506de0d7421f85230fa2209c420869b0dae167c2d88467196602f44ba409782b6057402489250a9a058443388c7013625dc26f871902a2141427b809712de10fc3d687cd07ad025e27b815b02ba0124492854d02c2219c463809b12ee137c38c835f0c86054404b881f104e468c3e8844512ea17742f08467128e1b7a04bc049118e026c4bb82d309be0d7c5a986430afe056c0ae835d0d2e1a6c33085b10e1a25d414485dd0d510126463809b12ee0b4c26f871902c2056c0a8810b0a4e21c404b84670092141427e80c113ca17744f685b1088a1fe451e40c1887e011c3d687cd07b501260ad816110e20d7c5a9864302ba030434d8825219628f44f685dd0bbe019c4f2835300923032060c36b02b60d941b7835d0b3e16c465989ed017b177c3cc816e812f056c0b0810b10e2149c463809b12ee0b4c26f871906be2d4c321857f02a205742c8836f06ba0c4436f87f3106e20f442085b1108a452c4f686970c5a19842f7870d0512025c2a586f90fa20ce421d89c10c12279a04dc35f16a6190c0ad815d01860a2c46380c10216149c31282890136119c35486d7107a1f8c05e89e909b604d205ec15b0ca6273c05e8c648137056c0ae8b530516030408586250512152c38a816110e2149c463864302a2193c32889e9139e136c05f82cb0135030614588c716a6190c0b0815b02a2057443389250c4a1534144871505d6193c328897112c2148426d82cb0182026e63285050a06315424085c907421f9c3fb8be923261eb404d80fc85d7056c0ae8925067615342c6836b08ce1aa429282eb0dad0a2e5a986430b1a0dac0ad815d021a043c31282890d5e152c197828b126e0c1c36c82eb906e211437b86610d450a2e0ad815f02ba22c43278651125a24840608c64818716341b586a3018611042d9871b11a20d7c5a9864302c2056c0a8815d05d6042418288790656094431282890aa21e443278651140a274405f82cb051515460ad815d16a60424312828906560c1433088d10c8605442da812b13e21b7c41b8843108a222437b82c70aa2276c33c8a068b6b056c3278a05017e3192175c35f0cc2030c22085b30e3623445a9836b02c2056c0ae836506de0d7443689310c4a094419682890ab216d46a086f70b3e21244288cb3234617c418182eb1296) (ReplayFast.packedGroup 6 0x16ac3474c1b816e28a25f0c30317c20c02609c7c3181f1ff42fe4c0d988e1462605c2a705be03aa604c4c9098e138c1ca4c07816e052a451c5190a6e228a601c3010e8e078a5f4c1ed225d2db60cc8b6c8f6b021c3da808a97cf11e44bb45c18c8217025f1c5cb03a92ece22c862c974f18ec141412f8a8e04ba5c9c59703c9214631d863f0e151e863d0885096ef0ad40c047978f2e21425bac63b21fd2db60f4816a96af20141404b558c6611d25a4c6310cba195c27782e10d452cee256810701d52ce62f485e5166f0c8c597c53f0dd52c9e319848b08e52c9629a84e10ab6134a58fcb1f06f92c8616a82db0cb12c7e1bf880108e92c762ae84d29137081c1068ff68c4b16ac312479f8346226a165c59705951e3e2d2879e814314b405043a38e2a0e8a2d8c03d0b6111162e98444809b0da4026444f889e0dfa04ec71701390ab601d82ac857b16ac15e47538b561d4a2f8c6390be1149e2ea878e89ef17242934441888213da58dc2250b4e061210cc21906e92c5e2bc85168ff71b8436442ad8b56088c22082ad0ff52c1e20b918095df172c0f047fb976a088c15e87fa823700fc0f881d30bd2179c1f4811a95c710641cc4adf8dc244d255bc0b71e252a8605b8f40951f003c72f4a8b816e3d2a53dc0b71e61291e05b8ec0947f1b842f34a2d8e9a28b214bc29712f128f62008810939f18c44e74a2d850a032215ec2bd045a0622510c5cb0b924032508c2051bc9283e24d809e940b18bc55b46df8dbe084c3cb884293fb140c81e49ed8dc21792358c6ef0d611de624f89ec82cb1de40b249fb8a020ef24fac29502dd27c60998b568167098405949ef8aca1c224f6c29f13811ca62cb86e116a61b2c3bf835b0e5127ae377813c93d30a5487549e78406065a4e4c65912f227224f2c34f0e21276e13081a893a708340cb49d1a2724332490c6e112422d4a4e7c6e10cb925d64ba8788939313ac35149c189fe197c40d8462934f145c02449a183e205aa4cfc5870a31267609981149307168483840f58b9603d24bbc50116421c924bac7db1015018e00081fd22e6009c0314973841a06ea4b8c1dd0e6903d600081f101e925be39387dc92db14047f949658f2a05ba4b1c0b71ec1258638886c8929f02dc7ab494b8aca1c3a4a3c5cd129d207e40f8684928302dc75e4935816e3c3a2c9c5410b2508163db8204836b1bec0a081b510a116c61a984190b6226da499c0b71d8524c631f90f0925b174c86849298c7e4492102c8b7040a0674164818702da094c1a28aa706e9249e553801c924b001c0098daa92431b2447ec3430e21209614c816e81cb039441248d18cba195c1708732859709dc53881ed05951f3e05d87ce918f00146c348bf81763d72448c0bb1e9d21e60028d8081cb1094115887701ca2212438c317024d21b625a83988847108c20884d290cf12ec21183988fbb14043ee87cb1006124c1cc83f70779189610a82210c4920e60038d668f3f21dc2128231115a291441c879f0e4120e643b8425046222b45228721004e0e5240dc7db103520c60038d70905710641a989a4904f000443b8231115a109438f808e904b0004212835f10ee08ac0478341174d207e3458349107112ae25583968f9b02ec3e6480788fe11823fcc2db0d491fde1a0814a8feb0f5442f47f387ee023a2a2c8310a890e1e1c388028f9f02dc7ad47cd816e3c523e2c0b71e691ed62b5814a842313a427682108f63002c00a8d8e8f5706bc0b447a5802a3c323cfc2610f211e660ce8a44855b0ab40c44791830a062416b81b08583029c160478f85f6074a160c211005f0b0401744f189e200aa3abc00b002a36223a9c2b70f511d1615b868a8e630d2c0a544f18202040c278802e8a8b017c031854522c91c661ba91590b1a131236dc49306a11b661e983cf0ab61fd2366c2e10d491aee15b81828707054c1c146af868a0c0a355c29b05f60b5418146a9868a007234bc4bb085d1a062c484ca8cf70cf41ba4673867a0cfc40c46518d7e0c64375464f855620ac0c34645867e0622312c375055a188e0d081868c431bac2f6461785b2040a304c34d0e1d181e0ff81f906e917c605d82b704fd177e15a81e48b8302ec13f45b985de421a2dbc2fb06e516d629a853d07a116ce17d8300888b144c222875b07a516c640083d28aa3045c0eb806488d3172c23443838e2a0e0a050c4db01410e8e0a983a28a9b00e45f1404d833a01322a5c5a50c2d14c63db8a2c80ab0cfc02a43e3874a0f8a297c9a7079d091e22382468a530b5c547452787ca2c1a292c5cd0b81148e11087c48a43172c4e941ad8c82188a0d5c1ad06d206aa28fc0111515147605c908e89fb00e458e44fb8c722c6a27bc8071159119e2ad8730888b174c3ab444180761ed2082c0b7020910fe01d87b087b718d43a243d78a6614c2144c5d70511054605b815081870d0c06143a189d62e4a1afc03b16d90d4e01e8ae286a316b41cc432f8b5a0e5a196c4ef0e450cae22c86cc861302ec3cf42e785ce19ea183c34313f9015e2eb8056860b13c45f343038c822d52180c64116910bb631a82950e8a0ba452342eb83e205ba165c1870312066c0cc8a2085830b8c081428b889a02c2144c03f07a109461f2856e848f11241bd41e785e22c920f2c0b704fd078e28f85770a39077e2d3821d0311)) (q (ReplayFast.packedGroup 6 0x9d42bf859108560d74090806d10e730942b8c017183901b6036840300eb003c65d406d83ae01d4439806d0ae121ce43983d515ae288a439c15b02ba254c037892a80eb05840ad887f00ea21ca107c275041d011e13a857f0b2210a45738047041f336c0088c20808f05f40fe857f0b2209d42148ae706de0d7411b81d702c205743d38925041e34046658c35180a100c1038046841f24941b7835d046e05840ae8d0f041e30745f28209008f254c023887e841f0dbc1ae823702c20574107895310fe288e0238bf5002e2ff2492ccdd184a04e468047a7997e003c614427599d209d41b5816102b60dbc1ae815f0c7e447c2d485a51a6a08dc6658c5d1a92003c61a808d010e0e341c88001005a03b45eb81af0586320c07b81930f4d1996174873487b306bc0b643c18bc60dea13ac57f06ca161c1ae83d90c8209d42cd85c705fa228213ac3d90c82075c3328001078205840ad836f06ba17bc11b808d06ca00d413a836b02be16542d4838d07222d1467982c3005a06b423982e905fa1afc2e084f508f2179414283d50d221cd44928c788d2331343ae8bf887b30f040b0815b06de0d742f78237011a0d942c6857f0b0e145c02482fd0c7e171c2cd85a9071a24841ec42758afe056c1b2858706ba057c32380ed01d6145c1c8804904ea192688f82fc8783199400081d7078205f42f7857f02b616440af842f184230746088209002606dc60a87830f12191c32480ed01d6204c3ed8c2d187a124c14e845f0cda11e423f8691026a30e2332c3c106de0d742f7823702c2056c0438c1d0026426460a43c186de0d742f782370afe1644034842f07821994436c5a910d91a861ae857f06ca161c66f43c18b2217bc1b786a10c5a0f02450c51b00911a862bf85910bde01a4217836f06ba08dc32386658cca1dc40078cbf0a02330a332c57f0b0e145a1e0c35d0afe17bc388820f0b2201a4217836f046e05f40eb858d06d605840ad815d02be0b0c1e088e510fe254c4e18abf152a033c63c8ce519160f5402386650dde2fb455d8c8f11422e6c350420f86d60d941b7835d041d27fe0ad815f071e02dc076417d8afe0dac0b0815b02ba0d942c8836f06ba057c1008d0d114216f4030803519d233842e3859b0d5a05f43a181a716de0e3c2d485a5071a03b4316871118fa1b845698c19041e16341b586a3078227fc55c8a23157616fc5e943c186d60d74161816102b610141e08d1d15222a7260ccca70b3e34d25b7c58d0b220eca569cd031831083e106820f222d27fe0b0815f11ca21fc00d8a228e8716342c89123076505f60b0815d00c200d467485c7114233842cd86ad0b7a16342bf836b02b616441b7815f075200ac21581a90b56169c0be86a30c5a03ac63e86e113fe338c6888c311a6a31fc1068d0f0e8527fe2d385ab0afe1644215815b15a6345461a8d011a92320c6a284030d2604cc4ff4ad395a616ac2bf859108561ab45b78d13080e343c67a4d138b56004466d8d051a1208343498aba96df15fc2c8842b1852309461e8c151872343c34984a316dd22860b0815d000201823b8c16102b61dc44504d0f88021014612405d80ba06da674c57f0b0e146c6744d0d86de0d94685c3f50401269e2bf85870382269a683c00f001a31b2681c5a1187133fe0bd8ae499f706540c98c9299ef15fc2c3859b125a190428c4cf397c233c62d490e699df107c11b4ceb835e2de2674c04906ca0d7417e4ce79986004c63d4ce5990631c409c8c1499c315fc1b2858706ba18fc3208cdf8a2a0bf40244cdd99ba30d460e8209080215c266ec403027215c41038cca99b318ec13f4cd584b606ba668c34305f92d7e31a8b5e999b14f42484cc983360a340b64cc58b060eca660c563098d32f64f986a29973165c0be827e996b16ac8724a31995606241a58374826b0a5409a41a3834628c40194ca5994a040a659c16d0fde05ba658c55f03591aee2d586ba995b06b461984e10ac6132a41dc5ab056e32aa399c64101761ccc2f883a1052a20ec18447338d461ccc27584729957061c12a818899530b7c2e04ca589ce13b42394ca38c76420c60f84e50d99328613080b4993f3a1c74684011d0932760b3865c89b3311c26c4c9789c214fc2694c95868a0cfc1ac8357053618d41414c91868e03bc0a44c07863e1baa386cc0701de052a35cc6b90e193236179874693fb32244fe9032991314042829046990b095c30c4c818072000a63ec5950bc931de12e820098e70cf41614be3868a0cf45f14c6f88a617a2635c45306f5319e12b81d098cb114c1bc4c6383d231860d1816a96af18d414a8b56979f2f3c3eb4c5f8a82124262dc3ed06f5316624f845e98af16b41024c5589122d5233dc2d50cf51d3e23f874f01911aa616a85270d5243ca629c6e10b8e2d4c365855f0a6a145a627c22f146d039601d80e50005312631a8280988b177c15a8597030d086611482189887450428285031f4d310615782b5029530fe53a849d1f452f7e5ef843098770abc0c04c3784c605aa4b6c96d1ffa14147f4496d8a0625b2619c641185f02ec23a475da19a1d7406449598b9625621dfc537077e146a615c03f0bae07420b4c29502d12e4e05d8b92984f18ec26085a905721a3a5c9c4b9057203ca451c8a303c5193e15280b70c9e302c5c94c238efe166a60fc63b056e) (q (ReplayFast.packedGroup 6 0xa6c13f410582c2056c21f817d0d22002408243b786d60d941b7835d04172bc45ce417d86de0dac0d789a082ef18fc17d828282eb0bec181410b8afe05840ad85910112042c043410580ea2f040b0815b087e004c5e3407582ea04140bb85fd016e463403a4177800a05d60ba80b7020a01d40bb8cbb231a003c612417782be056c05b80eb0c8e01d42bf858701be000c28b89a70092099c0bb816f07b105de03a80b7000600ec0828bc7001e2eea0bac011016e041403a918d0ae1042e115842880eb082c0829099021600d43d3816102ba082c023810b00ce0f5484c803502b602dc0af80ed0926041403a8c1d002232ec3238a6b198501d60b0815d0416011c085806707aa426401a815b016e057c0768493020a05d4323801700e905d60078a6b1859042e085810517ea057c1b7836b076e058459a8009176d042e082810b02be0edc1b5816106de2cd2085c15b02be02dc075829d076e05f402482e90216080c0ba8743178e2f140dd87830ef605dc0c88bd28e870edc00486919926167c663417586de0d741b5836502e9042e10583b7008e05f41b5836506de0d740858175a22e00245e4410b86de0dac0d3810b192600245e2410b82ba07740858691178e2ef408c817512891a460b0815d02be063c3dc8863003622ca085c15b02ba28744d5810b127517f60048c1c87b30dac0b0836f02be00ac08281a8876f082c023816f016e05f4024815b02be099c075439d873a33ec663420b816e04140be804902b6057c0758267213200e41f2820b076e0dbc1b2820100920d7417e85d3079624b45a285e8876f0dac1b783d8841705f4024835d06ca0bf42e983e50796056c0af80b701da041410583b70716288c439441f82c2057c41143c5945e296c03b89b2873b063c56a420b82c2056c1b7835d007a021c044841f020a08da0bec16102b60dbc1ae8105041605f401e808719de02220bec10502fa191c03a801702fa041432380750022307203ac075184905f605b817d0416172405b858d0afe056c0af80ed0006130c67b83c513fe0dea105c57f0b0e145c0828647073a1a440ad86470e86057c05b85fd01d60a74076846509ea05843d1808d04062ae40b0815f0056062c0bb837f0efa0f5410547a38c8e056c5c98d0902be02dc075829d01da124c082858d06d605841b783f7077a1f0c4098009179600ac3518cfd0352170c09a8d048e87005c34846a1806a2b82348c15b172604143238cbb02be02dc07684650b1a0dac0b0836f00162f1c01586a3198e06a409a859d199d17f63238105144617f2308c29d05d20c0a2fec647184a04142b843c18f6e32642cf8cfc876f05840af802c841f0f941bd417d82b6057c1db4047808e05f42d5809b19d105f667483c1008e083c0be87b703ae16342bf816102b6164431e81050176038484a84cb061206b4307911f0b8e11e427a861108521d0c0b6808d06f60a140bf83d506060ba4348873518f2001c5e643c18afe161c28b8ce9008e05f431f87b70afe0d7430785c70e221d0c1e086c8841f011c2c6857f0b22041410785ad0bfa131c1a8842f12621a822fec047041e16b41b7835d0c8221fc32080bb0bfa011c0be87b70c2211d4245800717a616745ed45fd808e04140be81630f7a001460a4275880a08342fe420f808e04140be8163041e1ef40058c74841f05f40238105041e16342bf84cb0b2210ac3db8015179630946848c5119f203dc24f87a2841f011c0be87b704ea083a44fc59d18fd09d60be858d008e04142bf84cb035a164421586410f6e075c0b0815b0c2225fc2ca85a70d5a1d0c1bd83d504ea24945488a95094627e444f806f15692a566728c789523347467681391a9125fe1b7835d10ff0614309823a8c23190405d804702fa059c65c83010c22166a307c5a70c2509d660a80071775083e5e580051849013e47b88f30cc623ea023c04f02fa09d4023800102be0584307802b02ce21fc1078c75002632ea107c60f02fa011c0af81610056013c13a800102ce21fc00b820e90ff16342bf815b02be03b40a884c28c1f05f413a804f0b1a16442c3860f09224372307c36b06de33aa1dbc2b901d5013e13a804f073b33d400b8cbe809f2a542c6860f02fa21fc1b585a30d461904023800104ea075c0b0815b06ca0dbc1ae815f15220b0c0768493053a2a7465b8c1d1976312c669803517ea1ee41ce802b005a059c1cd828105d206e43c187890f661cec3b18389009e0edc866439d998e32ec2c6836b02ba16441b781af07662f1c5bc839d199e1a4c4bf4a918c1e05f443f85a30c82011c000827503ae16342bf816102b616440af80eb04fe0a0c2658a91050a059c174830908ee00d4015847909ea0ecc1bd869115770f5439a4a9d8b1a0dac351800102b60d740af82c301da124c00b8cdb1a122a7455cc00917952a7667e864103ae05840af802b02ce0a0417481b90f06204c2e18d05091604d254ac069152305f402381fd008121fe13a887f1447003c0088cba924b249467a8d0f1a01249620184071a2921fe0b0815b0afe1644214836f06ba08dc04688728c231b1c674460f8c82447c674420f802a31b2036c57f0b0e0d741078048808f01b4023816102b6021c04486110c1e434467443318b8a0cc2107cbe10a2d01b60368c2904ea004467a412181aa0364462406d841e) (ReplayFast.packedGroup 6 0x13c2b8843d0be60482027c58d06d61a8c1ae857f0e2204240278ae915322c1451a85f30b7e34d2027c58d06d61a8c1ae857f0e22056c02789bf13c6277c2f986631a91013e2c6836b0d4604240af80d10216013c46c85bf1a7910ae084815b02be10ac3898a088a2b16441b7862c824304240ad815f0242145221ec109087a332a2b8c10902b6057c57480d901aa235a21ec29f1a9110ae084815b02be282406c80d511a50486084815b02be04821ecc15d03960ede31f80e083970d941ae83b682bb057c0b08823013601d41b2836f06ba05740e5859507b20bf46748be106a6173c11d879087b3072c2ca815d02be0584411809b00ea15fc1b583650b0e0dbc1ae85d70a36012461981c909160a6c2e081b1030a0b0a0e5c15d0176190403a857f06d60d942c3835d03960a6c593848b0b36448c679847507220bf428d803f0db9072e320809b00ea0dac1ae85c122460b0a0aec641013601d41b5836506ba0574619848b0536170407082c282bb02ec320809b0b1a0dac1b2851302ba1b1c35e8c030536122c351865682bb190404d859b0b1a0dac32086a300ea0d941ae85ad19e60b0c35f85c1213a0a6a04dc58d06d60d9431d815d013602ec1ec85a9096a06b459381cb05360c04362842a839712d405d81ad087a16a40e58929008e17ec0b543d982ba026c1b583650ae20f64335829b0d221b1c18182b7049919ae05d863b164e122c23a86c70d7a19ac1814691813630cc2b8815d00921b0c0e585d5008e165431d816f04ce0e84343457182ba290c12643d982ba026c1ec8525021205840ad836f06ba17c42d98237011a003443943d9839615fc2c885250851072e05d857f0b22144c2e9880f0a4a12d41f283cb0e7e10c204dc10902ba01d42c6857f02c2161c0af809b0396145c0248ce70b560f642628823000e2f4220fc5a91259072e04d815d0ba601d45218ce68137057404d86911259026e084815d0afe05840ad85910b0e0dbc1ae851700920bec292809b0b5616a411b8429011a072c00a8cf487b30adc2c6836b196a307c361915f0d49072e0848501001a01d41b5836506de0d7411d8c350026307415b88190e32343c612849d16d50576084816106ca0d740af815d040e0bf434890e70392072c2b883d9002a3094411841e8d2316ac2d4824c84171004534415d8afe0d941ae815d009230cc0d682fd091612d45ba870f049a0adc65185f082bb02ec31d857f06ca161c1ae851b02ba16ac15b9103232d0576348841f0d2215fc2c3851b02ba0584870810900260d741b282fd02120dac0ae836f02be2fd46258bc70f72082c07b88b88d2305840af8823049919f61f285c90bc919e60848015000e2f2a335c6790cad17ee1b5836f0b5212d45c08396883f04240b0815b0026001c20f843f178d107e20f81088ae305840ad80868a2b271c06788e8887b18dc60f82b70eb110ae3528684883f001c0068bba87b3003408443b9807a28ea1dbc2fd040d0a262e29104849b042400980151975082e65b82ef19ad081e024857f133d046e2e485ea821304241ea837f0512093403a820b182a046c643820718f215fc2c8858708f2122c63d85170a0201240de877107ee10ac217898d0b4a24a46474289849a01d41058c150236321c1038c7902120f5456f85cb191e17ac1db84790916193463d86911319093603a811b190e081c08483d502c20574638804700ce2fb43be80750236321c08483d5040e011c63c816102ba019c5f68adf191e15fc2c3837f091631ec28a84ff10f9082e03a8207049a0a241b5836506de0d740f8820a851300ec08483d50b220dbc2e585e903a208ac316424d80ea046c643810907aa011c56f8ce8840f01d4144824d125a00f41a9820685130ee408483d50afe0d942c3835d0a32012414482fc877301d408d8c8716b604221dbcb470211081e03a8c7502c2056c1ec800b010e31b467f8bc0821301d40848c790b9201d4103824d887a305211ac1dd036d081e03a820717da042463c816102b60d941b7803d06a608d421f8c71010e0224101823107ee320c2b8816303ba08040db87830ffa17ec30f80750212107c63c423580ea042463c83530cf9081e03a810915b631e2084c0750236321c3bd8c17040e01d41db8c71076a011c11a8ae1006a305434883b90f961c9c08485a71a0d042603a8c150afe056c0ae8591190610bc10689c312a604240dd4235808e1a843564207876a0edc03a811b190e1dec103804702c2056c1b785c70dc2179c8af866b168a0232103c7a30ef60ed41db80750236321c54a85cd154601d460a83b5076e011c638816102b60dbc1ae8c6d046a081c43d824d13691e8e03a8bed076e31c41da80470236321c3bec1dd13ea31a23bdc3b7076a33a23a1c48b16a91a4603a8403080a31d42d28c82876f01d41db80750236321c323c1f113e915c603a8c7507b2002c2b845fd82d6268402345718f7a31b221ec07502c2057c00280111782208c63a411b80ea227a085c8f701a22c12082c10506de0d74879843d125104160b0815f020a2b9c08d810b071a00b2085c16102b60414043822b0b220dbc316843f0baa0dac572810b035207c420fc3e50bd10f6603a8017002631d208dc3d902c2056c0828087045616441b7862d087e17541b58ae5021606a48af811b22050f6620f810482fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23de2e581f11342074c0e8816f12f609543db48d98b4a0e541cc83a7097a072a461c3e5077122e62ce8f5e8d832a7c0b743dd8a161b040e5845507b922ce5f580f2914302a4030489f856a20623cbc26305ae070a09dc125008a04ea30ac2630c0a1c8a2acc6fd0b9a1852151c2c502e60a8a166c1570a5a02fc16641b58ab201dc2fb81b48df71bec3cb82128aaf0bdc369834905050cce19985570281226e1ab8363047521fe243837e90fb17945b085e890f707042438485039612bc5834047808e2d7a04bc311012d21ce2aa84370fa102160aa8533010a0f5a431c2631239203e1328c84829b15840a648058aae0b42400c453027d1fbe01a885f064201823e5c7cb0fde236c06c88d88fdf033c0688a348f9726c446180d513591f0e38d8a588d730d0c35c453b8a7604a23dec3350ded1ee6744889b1fa50d2e0c4834b06ae32ac55387b7050618d40c380eb01e6139c14d819d020d1ede189833f038519160b7816d04f632e41ecc64507b11c86212872110ed1e9e2d6858b830a061c0b6816b068a162a3d1c6dd06aa09bc107479f890a072a3bed0cf0afe13f23bdc26f07a11dc62e783e706dd1d6e200820921b11d6635b81bb0dda080c24c473f8892072a38ec59d1b411c6625d83988e27115c1bd46c79d96064c76846bd8b3e36ba356c1911af11aa67918f2d09363c92350c59f2059103e20781ca8d230fd41bf467b8b3e3da233ccc910299029624780a48cd71e243b181128cc70c5410040a587e20dfa00fc01f0149192612f82008c4b16b41a88b670aba072a303c55d0a6a121421181cb04de2bda2fec0010732165c23940df81da03cc27680de869f15842b381ac855b17f42b6834f055a110438845fd8ada0d3c2fdc5d50ba21c3a2edc40518260ef209ec6ef05de082409e45bf85de04f20d0c19f0342070a2a3c547064a45922c8c56306f6111c1b2458f8c66122c2c644c389c2130a2c6c58d08e5011e0238b568b1b011c58f458b808e249a10cc0470431161e0238c9689b3011c26c4585808e1aa22bfc047164915f6023867a8ae3011c659454d808e2f7a297c04714610b2e02382ca81eb011c07a4515808e1892211c04708451116023844489f3011c30344dd808e2df2269c0470a99079e02381e6899b011c38e4469808e1e7a233c04714a9113e02384cc887f011c400443d808e113a215c04710090f8e023875a87b3011c3f743c1808e26f202ac04700a90e7602383e286eb011c4d2436f808e14ba1b5c04708d10076023801c86cb011c2c7435d808e162a1a9c0470b090b66023857c84df011c27c424d808e45e2103c04709b9072e02384d28387011c1ba41c1874a0f7c1bd41bf808e00f41c98b2507a506f60238415082e134c29f85e5034f17ac0b0c25f1239057e20c86dc82bb13fc531415b85722e9a09fc05b170504860fb8c36821700f427b410981621cb4633410581da037e16c81068137402c2ce9004812b011c05c83a9096e0e4c1cb8597009e0df428e85bb088e121458e40838b56439a03ac5c7148501b61f2837e809f0e341bd404986e2259a023c109002a011c12683c10cf1011e2bf8587008e013c2cd806d009201d41bf83c3010501d604d806d00920dac1ae8075008e0484161804f0b3615fc2c3846706a20f24041d11f0a3501b609f8047009e166c0af816110460dac1b7815b02d606bc09f8047009e166c0ad816f06ba099c1b280951031013e09f863f0c82081c0e5826f04f242ea023c04702be0584411809b00ea16342bf836b0b220dbc1ae85ad0b4a0b0c0d7862d010601b41818353098e08f40274083827e0dac0af8161104616b41b781af0bfa04fc1b5815f02c2208c2d6836f035e05b413680df0105013e027842a810705841b5815f104616b41b781af0b4a026c08583e5071e0dea023c13f02be0584411809b00ea16342bf836b06de0a7404184c70c8202ec181810502ba166c0d7838f02d6000c1bd81c107ca011a0aec10506d6163404d813f053a15fc03a8083098e0c0c0af816110460dbc0ad81af02d5056e2ca836506ba070c17e892d008d041614e857f00ea163404d8083098e0c0c320836506ba16b440c9123012b07243244083853a04fc1b2835d020a16b41a888190242020c17e81bd039205bc137859a81070d7417d8acb125a08e40238083012a05ba090c57f0b0e01241818517125a081a082c13f02be0584411836b06de06bc0b68105159604841378641040d048608285a506d6057c0b0882306de0a740d7815a820b04fc1b5815f02c2208c1b7829d035e05ac04d857f0b22161c1ae87110c5a10f42b8842b0be6048411b823d037e04140de83531141056e09f8b7902d616342c3859b0bb60dfc2488303035a0d941ae86c703860bf209fc15f02c2208c04d80750b1a15fc1b5836f02ba131c0ad81a7027e0e7428a810882b70f642bf80750b1a026c0ae84c702be0584411836b02b616441b7843f0b5a0d440d88791030e08942178bfb0bae04145808206827f15fc03a858d098e057c0b0882306d60dbc1ae82c3034e04fc1cec39d17a62f140c88bc687b315fc03a858d01360574263815f02c2208c1b5836f03960f640d38acb021504fe084815b02be04fa28ac51501b2035488c45158212056c0af88db019e26c2085c36b06ba01d4161857f06de1c4411b85150856) (ReplayFast.packedGroup 6 0x7e2e38631003e166a183c57915450b1e2af88a50395047e7cd80d18b3e40fa00fc5c70dc218c432b801f0da21b2c3388306803f273c18982e90c621b8432b85c70bce007c2498adf08a20b843538a410a6e1b148b3830904ce2ccc13682fb05ee070c314826304b20994186870d01e20c3c046811f01a23c540b9c59f1eb5034624987cb01a2036406a86a3118a28140b9411f89261c3418484f50c621b8432b89cf05c2171c35382c706da03440e586a30a92144450285a9023e0dc446b88f110ae23bc47c8715087613440424371817e2ad2068c4cf09de0342187c5370aba450a186c4f305ce03cc2b081ca858f0c24386808d01e2398c7628f5d1e6a08344718a97017e2542068c0d101b2035446588c911620b1c46a40d186da0c342a980d111ae23b447788f90e2a10dc042430d93ae27544f082c78a9e10dc38b8084803f2b7c2e386e10bce11443188657139e0b8452084f50a6e007c4d283530396157c2b0855b0a221b2c8b38c170d46198450285250c0a18542d4867704820964132808d05d21a9c13682fb01e6040c0ac811f058e02fc4cd8957130e259c497833906e206d2163c8e911e6236c0b9c1730f71047e76d8ee51dfe3bac3ad8ef0803f2b7c2e386e10bce114431889cf003e0d8c189862d0d9617fc2cd401f939e18c437086570b8e179c520859b0c621b8432b869d09ca13bc27984cf15be14dc2e385e708a2273c17086430d4e0c1c3659167003e070c5a2857d0f6e18b41a085ef023e2e245c58a8315822d34484898f16d22bf45018311048614cc163411f8972047c1868999133625f445e894912ae261c4b3892f061e090c163c437058e0e0a186c155017e23fc489891112021c5436b88731081007e120826304b209940ac84b9003e2d44542891114ca229c4cc82cf0042011418680bf2355007e38b86d7107a20fc42187e3236e120400f88bd129224fc4ab8157061e0b3c44483391335007e05f88ff11c2217446d80450886007a0accb8902b22e2c5418a5f158224244c78717061e0b3c19c8b9907ad290617085c70c621fec5a983430626070c314859b0ce21a8c2bc8920911719c42cd413b85c22d445428911148228248b280250032266409d88a68e530b1444544b98a5a14ac4cc411f89021f7c3f2884510821b5c505811f173d0c1e2e386e10bce0c1c2ff8728881b0ec41be84ed0059030e15c84b901850e862f882b70b561032061c5c10c8206b418483a10185132e2ad84cb0b02146a305c2b90c76056c2d4860b0b352b96147829303851c362b0870c95c3174c28983ca95b70f948ad820e95af267c1cb482b92e6083460787828cd7140c4e8880a8a9b10d4177866a8a9720ac01f81c106aa13dc36e806d0a9614d42a640dd8b7a0fd487581fd22e60dfc013916d00cd018e2de83f500c501561b9805501b92b5601a80a70f69287e2e589a110c6287a569c8010e26328255cc255068a05e411b47318b5a06121a5c2b519560d2c0e141618dc20dec56f81610bc9022e0448731011523ee000858e831f063c0ca8edc91af23ec06c88d6956b034406a89d8956306240d4486b8a320f2a0acc15902aa21aa551c6ff0e061a8c1b4862c953b0cdc0da48a589de0df2356cd7d0d5a35da445c71516c91c462ff871090eb222c42d80730bee21d47578d73032626ba445ca6102e62bfa43ac3370bee06d47578d7303261f2a42dc8a510ea216c4458339019e06d207cc0bf01f12a660b986fa86770cec37b4a958172190415a8a91881a09fa538c57b0b12131252cc5d3079510f6232843c94ab10441d2839294870f7c0e54a3b801e35aa51ac4eb074215d413f40c386061a2c34485a301851fee31885c70ff528c62e0840d945e0c0a085c10b007a137420686dc945f32ac0c48aa70f6d289e23b8475144712bc125c487039504ee125813a8e3316a438c4a1d8892115c0444a098c6e166c2d483b293ff10341e749f9872e33041ca47378e6e012a4efc3410ae11dc601c8770881f10842074591865e16443c049dd82aa054c2808bcf1005270e24d845e8b17165c2c549bd8b560af465581c2936b08b451b49b18ab6146a2a3c0670a8e17aa4a5c0bb008d2146161819903851d161ad82af035d1c2e38589b5069a332410e81c3062a1edc0b7470b937a1c2c0bd816a8e1726f41a68851199226c4387894b0e1615e43a289f50d4926c64da834d136226f44e349b5869a33244da8851137a270c14881c3138f09540b549c384fa0a040bc8ba2936b0d34664821d03860a444da834d199208740e18291138605e413d846714e1270e664821d1156070a4dfd0550b3a413a4dec34d1992119a4dac27d02f222aa4d8c2f305f6070c6648236935b0a3400e477d87322c2c3be40598c7e01621fcc03d07f126ae23b89a788e60e645b3855d0a6a29fc0e5460b8b3216a41cc868f0ad20d0c3058ab081f30b1c06a80f89233070c233891902dd0ab61568a2688db172c236457d862615f24d2c55d088e072a4cfc56306c925fe23c83d512ed25161ea8a6a927712f420a8392924f086c0c04721994a13b430b8ca88ab3168c2ac405985f60a0402c8282894300040af87a287d71284556855d07d6083c123837f09d2311c0e5454b8b4a105c1ba432b884a1c84195854a80b30b5402b805913ba0072135c26704d62d2a492c5ad030d)) (q (ReplayFast.packedGroup 6 0xcc0e187010ff6006c16c837c8037273c31886e10cae0b8400f85c7140a179434e8073006643bc18d81c30e021b2c51587fb0a6e26941a087b70afa0ca433086430d4e15242ad801b004201c4042805b00de13440da81550a5a026404e8a1b15ba2ebc03b871b0872201204ec7150dee212c42787eb0eea1f4425283fd0872050450b409995f22e1455e86f70f420a8a02dc4d1058e20dc422876f0f361fa437b809900b6054c06c8141013a129415183fd157d016e38b89391432016c50040998e2e2bec4b5805b1621021618d82e103860ca432182e7019602141638837108a1dbc37b8b73141a2b4403b8140810b2b3c5058b9f153a2dc2038c31b05c2070c194806f00e20b1404286f713262b1c5c78b8d06220a8c3ce81550f850216424884b23461e74151895507ae2b12038caff13b22a5c54e8af480df032c173402180de297c51989af01b20082037c06f0dee212442791a30eea0b1c5328a3913660f1452d80d9066501be5338a7714ba29cc4a184d10e2e016e21c80848037273c31886e10cae007c18d82e10b8e179434e80730066070c38087fb0d96156c2a4857b140a43bc5158537134a0d043db857d0652198432186a700b6006c010806f0dee299c46f8a7714ba29cc26a8157017d01be424884b23461d541638a65036a237404c8a38804329844d78a25153a294a00dc6610d4e01bc0ab80710032008400d8a09100222544498899112e03c409d4071859e01c405080fb0ea2211437b89e3021a2732050c4d509b6280a038c2cf00e2028419d884b0eaa03ec26a84db16d102861678b73157e2bec26a810c80e30b3c03880a100ee05043b987550f3a03ec15184d509b62bf2050c95f15ba2b1c56c871709b610e4166407186762a74425875501f6135426d8ac080df01bc45888b511762a74460406f819e01bc473890b153a2332037c1550a5a01bc050807109a2244c54e88e8819f0554482890711ca23bc48183110be6091439440a18872245c54e88ea80e302741d1891a80df03dc467405b939e18c43708657003e0c6c17085c70bca1a74039803303861c043fd850f0d96156c12c85a90a9215ec3db8559145614dc4d283410afa0be41948a050cc2190c353804902aa01bc09f805b0162006489580690f9601c405080d5019e03de46a88d3119603c621c830681ab244c48788f311d2240412485f51531033e06c84d111de23e447a80bf88720272050c8f1121203644664071859e028455a8a03019e2bf2037c01f139e0c6c31886e10cae0b840e185c70d9628ac1a0857d00921fec29b89a50f6e0be4321806f1a1632743e5837d07660064038406f939e18c4370865705c2171c36587b7003e0c6c0e1834114561fec27a857d05f20f5404680f105d2075c07c806f1caa1cd4729407387c20fa40e585110dfe1fea019c01f04a6156412e825b03d607dc0fc86310dc2195c34e85c7140a19842f289cf0c860fc41f681cb0dfe1b2c3fd82e909ea2694022856114560234133826d21ce03cc18685a900660ecc00c806f061e1f2c02480711ca2393c0c88e5680e304940ac82cf014101be04680f701aa04940ac806f017e01cc03840f7811a01240ca8335193e04646ff8dfb1bf21d6c6fb4033811a00cc0c780f700de03540248195832a24048a888ca832b0dc405f8b6880df04940ac80bf125621a4037895281ef023407b819501aa04940ac80bf00e3247c0388864832b02340248195066b049405f8158832b04646f981938b3e37f207bc08d00e6035407b87ca80e704940ac807700e602fc43040f7811a01240c9819501ee049408c8dfc832b00546e14193811a064c0ca8875032202fc0928d66832b35a46d884071b51064e04680f7032a064c0928e6e831f0c3c3e586ad031e1b1a183c4d101390b1e29586d6813b1c5c295809c84b30b8431881c30afa0d0c3fd868f0d46160458b424184be18b207cc2f709f102763d691a30dad026626880f8808b14dc2ad81ca803f2b7c16387fb0a6e13d44e786e10b8e18c4365831305d2007c2f384510cae0b8432186a7182e0c1c35189a50396198450285250c0a18542d486770cea15242b0851104820964132808d04da0bec8b3830d01e6011404e80d5024a05640ab847b08fa02fc0da87170dae20dc41e8841108a1d543e8809910c20cec4374099813210ec07d82cf1279056609d815913ee01bc559415980e201cc4e2413b913a216c44041258fda2164429807710a903567308e671cb6397c3ad8e5c813b056423d847d009202fc06a89131222240442e87150139035646b871501aa03641d18857087623ba06ac85311aa232c04ec43b01090126024836d01b20354458404588a2072c2a482e10d461984353830f02b2011402484950249011617086a30cc21144353852d066a15cc26884d709b604ec470885d008a027219ac1cb0a9204920acc159156a233406c88f0861f3b1c75f8ebd1d821d6c76141b5931626a449b895d12d20cd40da4125824a12e4296852b126e03644b4412589061f7c3f387e5108a1db442086d7061e0e0c21b812513521ef44b44437915e1ef4446438394f203644dd430f950a229c0928998860f18c437088a50cad0b1e56f85c70dc2179c22886310cae273c1838537058d0c1e56f85c70dc2179c22882e10c622d4c1898343038618a4183888b1241) (ReplayFast.packedGroup 6 0x10ac18042e1852a18d45af8383058a0ad41708319050114b631c852c8a4f142462a43b1876217ca124c2fb0a4e092413e42dfa12a067c0d080030386060416f802a8daf28bc13f402f805e00b2363c4ed09d200b2238c4b7017211c22a9c5531c451b162cf8d92821f043c362905d08064122362c407080a40d2358c59f1ae11abe25384228ad315a438446ad87ea1d0233cc67901d90d1e1a3814c8d5307c4441469d8776442c8be468f83e20502342c6850ff21a3a298c6af1359092e05c84b721420e4c2988597074a158412584728d2b12dc05c8104884310848c0441ba25a0502097c325025d069e0d38c7c8817173c1e5840b0835115622a820e8647172433e8355064617a2126c449049919de2e48b388a9f13a41d94323864604aa20ac54f08290ca632080bb0651138e27484e30611195e01c87a28c0b15dc2bc849087a3121c1cf81cb07a215cc00084768c0302e406f856b0ac214c22a7c485074e0de220ac6010382181420a854e8c0318042ca837f090a121c1bd83a5039610541cc446f8cae26da082c10501e5111e31c85a9088e11bc1bb8ad68ceb02e406f46718a7a1e7a328c6710ac21942338c3f90caf16545714651824a4712312c1190a991856245863308dd182e270824a8c0312bc25383dd0c0212bc25383dd14460dfa302c1c1073e0f2a300c3a506f5093e1278c8081ab00f404580d507290ebe1d780ad005917fe31988d10a862cb22d8c3a506f90f7e2e981c1007a0fe420c89b70b6206fc2ad866707be2c3405a45f3875e072a2c9c3dd090e2b8439f837a8aff1e2439d9096816b022c05a8bb106b62e5a2bac2ef032e44444ce438b8b9201b41f281c10afe0f2c1c5820e8ae7156c2b183ca8adb00f44ff45598bca18042cd454f90fe072a29bc9b70a6e0fe21efc41912760f7c2a783928aaf0e941d381cb084612f40a2812501d9154e2ce8e248a9f12b40e545498916006a2a2c3f110fd12ce31e81cb06a612cc23b4535863e09aa1a4c5c50bd2119c1a283490c3114c628e84b70b2e0e6220bc2ef082d0ca62d68473065211da296c5ab142612d41948472882f140c4e543e98a060bbc33489cb0fae1bb43c289e70c390efe141831304fd0e7e28683be85470f941cf82a3082e173c1e58b070ab621ac29a806c87bb0fa4521439f90f601b2151c4170b9e0a8c1cf84170b4a0e5458384e30b9e14441ee452b8b3e41ba292c1990336070a279c0a70fdd136e01e83e515b60d541bf8c47021612421b8c63b00020dc217cc5f705f1135e31886e30cb111a61be8ccd06f506a616b8a8d04aa0d1455c81a9047a00ec23444d585ea070a269c0b700b1085e10b8227003a1edc44144d1869e1fda267c2f10636073a262c21509730bc40e1446d85020a0c5f082d506ae0a6a03dc2f1007611b40e1403195ca0f22015c031005601ec12b8694833f067c49344ab88061efa0f5c1eb039d0db61b6827e894b0b5c16e85c08947138c262445986b6116221fc1a10309017e02f806103ae2aea1e9c405041a43621e4cc8d22c60a940e1424f80020f9c8678a810792093c2b7804f14fe0e9420c84150b26072a1e4c4d30b2a0f243be43898b2a000407e838915020f9c33384a30ef50e261c4847900d90e6e00580171b250e2676884a11f3a083c1cd84a50b2a0004255849b13861f543d9838907ee0f4c1e78537087e04a41bb898f0232385a255cfbf0b56005c7bf44a581763eca251c001219e2a04333841d8b6a13a420e81ca892b115c00083950e320e740e58c470799120e281880b21d21ac2240c0b71e3111f61d384a7072d040622781008837106c0e5445984c21ed2221c00f001a110a22bc3a7095505263b381490ad60e62228c8311cc9113e1718aa8888700146c1443b880a10b221cc359036110de2b18307085d0ff658a880687c325bc21a43d78442070a1e2c0010a890efe28381ca8747169458c43838cb21974275857486e30adc1b6ca2f05050cee59d80f2866b000407743338b8a072c1f686270bc90ca629a8a7f0c490c46140842b19b10c3e2d6830d967e0ea4183899f07290c1e1238b0a85f30ce437d42e798a6006a170c2d710a10b663208720837f10640df42cf856e328a166c0cb187d05662e38158828305040b742c7816e182a162c3590e890a8e2e9910484cb18fc2ab425d99921cca12cc7990a61092616e894c82bf00f40af42458b4a2d3a0fcc425172106d629b89a4835714e4328415b816e056a0cac5a7189d06462b689e4831f16a443341598c6224820abc68b0aca1a1a059c5bd07ea07f48b990eb10c644b40a0402788ae009c059415594921cc20a0c16b06fe0dec52885ed0bd61714431413f943e0dea09dc63f0aae2582092c001011e02240868c6b176104360008a1d177d03ee115888481f306c40d582d7103103de2ae83be81e3158c2b2861c815f02bc01640d988b231ba06ac4e308ae072a067c5a1202902be0e584e7016202bc130844e817f09945d940a18b4241da04ecf850b3e400a04cc6a901323f9424e8ffa8133127c2518fdc810b167c79b40778b3e3c9a039c3af18b5007e1a98b2a8037007c00d85e106fd01c61a6833f0d9501be2b288fc80b71b442af86ca8067111c4d2824d0ff5008619f801c80371b8400d8b4906f9006e37085c70bca273c00f831b0c62195c170869d00e6))) (q (q (ReplayFast.packedGroup 6 0xb661ea866480bb004c02e42c1806a426202ec0170582217402e84e307be0b64428457fa12a383216cc3df0c7a064c25b82d908e50f7e2cf854907bd138e02e82c110c101762cf805c85b318f428e8509096e295433c405d907a0b040c9886f111a15fc448817100ba002416c8d8a80bb064c0b8805d0012425416c8d6080bb18f428e850909ea12dc10481dd00ba0fdc1c984e3074a12ca448cf450012215c6e1457f83260b04437888d041240fc77e80091baa425471f8b870afd22368128f372022002404a8db6907b167c41e488b982e1b843138c7c907b0b0407f8f51206a416400480951b950b060098017058220f42cf8009016e362c4248f44907b167c41e47238b8e1c8a41ec2c101fe20f2442c2fb0c9120f605b80131ea10f7e2d0904a8583004c00b82c110de064a160c2c10c6e03fc41e875503e620fa160c2c107be20f44428193212a03fc44585a10b3e116c23a8e469117064c28090950b3e0a1c22d80ff159611d48398209001215fc5c38de0910b167c0c9909501fe168422d84751e0920f60c980ff212a16842cf845b08ea412a1efc7a1032642541ef81930a024254143859f08b603fc23a902a858320f40c9888501fe167c84a863f1c6e07742d082c120be430400d86e10f1211e451a8a2d0cb122162cf80ff1de5220684a8e388a27425471e42c18a2640d2108c211058121fe05d80b71e8521ee05b889090eb1684719457f83ba15fc11a46c98d9201bc36848738012004c6c3486f807607ba435c59f205121a60048d6e90cf39740ad8e968e57171c56f8a3f07aa187c39548658c3e2ea2430c59f207e2b2c835485d8b3e1f3a42dc40113f5064e0c9800f10b3167c2d085491d61215e31e80730a8a163433cc4850965053631e851d096e143c239867901be2ee41ac814c90ab167474e48539cca167473448519596167c7b2484f8b42417a126c5a90499212e2cf8eec90930ea41bd897f1619210e31f911e908340fc2ce9042907f167c7a8483d81fe20de2cf901a906316847aa48058b3e41323fcc59f1bc51fbe1d485bc8327005c0c946b18b42416a0c9c193001e1d441fa856f0d611fb600787e483df18fc0f74513959641720c9c1930ecd0b9e2d0851283270b9c00781928fd738cc230c59d1c610b9e07f800f0fca1fa4318801b05ce11e4174850108c21f5c3af90cd0b3e395a3f4c5a10a6d1f9e2d08eb08fcb167c7504475803625fc23a46378c6e16a488f47e38b3e41723aac59f2069192631882e68a27167c83644e18b3e4162143c2870e9d11d631f82e7182e1b8456f82fb05e6192463e40ff81fe1d5407f863d0a26174c23b847509c20f9457083d10892083a3aac5130ea910561f284148fbf167c7a247d18b3e40423e5cf170b3a3c6a3e4ce7d0b3a39e23e1c7bd1f3903fe26d801701fd0f760078e7681ff03fc3e1426f8e3a367207fc26f001e00240098d671cb20ea405b893b06f603fc1ee47c384de1ee23dec59d1f411ee60078e728f6f167473e47ad801e359a3d4c59f1df91e862cf8ee68f3f167c71f479d8b3e3a52205c511081509be00b826e8f371684815477b8b3e409207fc4ad01fe19e2358c0090d6114de2cf8eb084df09bc1ce877a87bf167c715439d8ba60fe42888537083226dc1ef839d07251dee3bd87998012003c358477d801228ea3bdc25104dd1dd62d0859f20951dce0078e9a84df09bc2d0859f0cce412a3b7c01314f51db62cf8e308ccf042c00d441d807e1e8a137c00f0ea103f607e8a8107ce199c1378bfe81fb00e454090cf0cce03f420e47678b3e003c754475b8b3e41aa3aac00106a91d462cf8e9a8b27167c82445738a2606b461984e10ba60f942b985928e8b167c7544741890e102a39fc03b0456265a39dc2a704fd1cd62cb817f04422b9413e472387ea058216cc0bb012a2c341d4848505b200bc1e384a513b512ce05c84b28a2b122c58641c980764262041c63b056e1cd40c481870106055c110851503921a3413e8723059e15e43874735856e18ec41d818702ae0b940d8432d856e061c196846889831e044fc85630b1210ba0c1c1b1030500a601484c08e67113c0d84729976a088c01d830d0f22227c22c4721816e1c321b5c5cb044600ec3d4880917c60daa38dc2b702ed1b5e05b863f056a1b5c52747198b96088c01d8a3710120daa2afc7c9077907be0f78176888f06d425a8639142611cc242855f17dd09360da84b50c7211f41cb8b6707321a141a9844710fe09322afc55f0d091c5e363802e8d17124c44345b1817616c2304c4010f7d16c62458b270e8617fc4d841b58b6206d22c2c6350c2507be17d8585050103be07581ef01dd128e2338964851702cc2e28b4282d333242338168838b0adc31d85ab124a20ec187808303620d8455382e5051609f20abc5ab0d0e1a2c0ab8609038a29c42518364806344cc018470d8c760adc1b646db87ee1b6a2fdc03b11ed0b1e2d483a9058d130607f8468897716a4163c397060e12ec1b2428b82ae17ea0f9c4c1058d079e1d48b0d0ade11a4256840d09da0e4c02981a301da0204145407b83ce0bd403d41cf83e6073a37dc19d059200840c046c391f606322fdc68706861b0c2fd8cd0836b1854596847d036a0e622d8c4b5095e129c24585ff0b62072a37bc0bb0c8212dc4d3851c8dc7190454845f38b82) (ReplayFast.packedGroup 6 0x1262244c59d1fa90c267e1859d1f7903560228515036a035418443258dc60c921d6c04507522c342b78487090a0fb4211862107250c261848b41071a0e3c596861507e20fd428d8561021903561d680d4879b1bbc3f043ad8b2a011401e841907f20f3c286808b08a60e7c2538393075a2ab405a40d58c66011401e841915c612bc06a850709120f342a188d08c0f3dac2ce8f72882b3cec2ce8f36825b22d40964045882a0112161c3590e1d011602282c30d86181a2bbc59d1d410b0e2bb80bb0c8217cc14882c3008a1b0c00785ec8e6b407c2ce901a8aef105402285770fca39d22bbc00f0e690c260da848b164e15dc25384af071e0c240e54735808a105442684150e6921367bd8fa90b5a06d44284735808a1cd43e5c59f1fd51cd602285ad036a1cbe2cf884e8e43167c830470993de32c438446f790a23ea2303cea10b3a3a922ffd0610b3a419a2f6cfeb0ad716747f741939d0e064c73a44399956249421c8238826f113c09b45359eaa16747a842c38b5a0db43d382af0a4905f6161817c867b14b419e82c306c20bf2236c0bb0c8211b2296c27f077e147614d835905f913e66f2859d1bd9111e6be859d1afd02562cf8de4808b13e41da80950a3a011405d8447008e214a23bc59d1ee110be1358382829b05b466a816e827f172c0f8813f1342179c131876a814316747834053875215bc411800308a6014c5fb4095817212dc04a842f0b2e11dc303858c808b0114050805d0a3a0534223c013008905360a68e58814302ec05085a9076a111a050c3b50a3a028473c85b1118102862cf85a10b623ac2033c0670b3e028228ec00f008913e63208288889b2304226444b8f9616842cf8f66885f12dc5b390a1085e15e42b580950d29019e7e4859d1f7d011603385ad036a0114033864101c109d615282af079214d40e1404580ce19042d680bb06da0abc1da8045111e09d41f9c041031909d68b990eb01f30a4429240458a3a019c2d683b508960c3432085ad01760db41578329095e129c37b852d01f21e0427c8b0b144e18840e58275008a0fcc2f6872f11620802225c0670b5a22a207cc42f109a29b422580f88a932db40e1829105e20c0228ec0670652129c05d8641048a0eae5138621008a0dfa033c067029a019c2a483ab10ae3c9a1d5c3ab0b3a23121d5c00d1d150c261f6837880cf1cd437b86410a3a0eac25b8309076a2fbc2ce80670bfe006405d80470e411cd605d83b50e6a16a42234735876a1cd42ce85b11e5623160068e8e8e6b3a2c0068f2680cf02ec03387350b3e16741c78b411f05181e303848504960412460c59d0b3e39f245ec59d1b1d22d62ce859f1f2522be2ce8fca914f3a2c2ce85491d1d215e2ce8f2a905707c417589a116c6172c13187948fff0f5409f47e79cde1e6e2cf8e8a829b02e404a814c8e6b16742cf8b271f051c8604a8db28e1b167c78646e38b3a167c7c146a987ee29a2124c63f04910f4624283d08ab317142ac434b816e0d2a322ccc90c89155610a873485f3155417c460187ca19da2ffc4b70c0115de24585fe86470f94191445984aa116224ac5a909290c4631d831084eb15dc13a45318172215a0d4c531060105e60bc81a8898b08842624621890a288a308c91d041d0f2689983c88b7716ac38645878b961aa208dc3e502350dc62d5837088af16a422b45398b8e28fa168c5ab0e4101760b1805c837b11240de415382a60b420b0c5c702c111363f38e78864b229c7bf406780ce0c941d5c3ab1d1510fe2d29100875700340028f27012a36ba192c5ad0c8206d4447812d8f363e3a033c0bb00ce3dfc7459005115e190424984b5200604b41448ffe825b101409686111055019e2d68a9500ce3c5c0068e7880cf16b403386410c25019e1da80bb065212bc29681b307561e042178a6d109a113422585b10b5a02ec37182af054a0ca425784a70a5a2a543208539087e000c2f680410dd60c9403345398b5a02ec37182af01f303e444d823b04a6188207cc73101f20d8c12d8620875702ec29683b50b6213e42d680bb0dc60abc1528329095e129c2968a950c8206cc29c83ab039610fc2dd82750bd914e62d680bb0dc60a7419484930a5a2a543ff44f990c6055221fc72f09f20804129843e84eb14e42c38c32825b197c0968274902b08342ed47ff916a22f4460865f102a16843ff82751d6123067b580071bc922f67b488bb800e378a45acf65000e377a458c25b04a60612457cb27114f16848004899801a20e237ec405105511d644c80090cca056402e80ff212a212423a871c8c3b16943ee45cd8b9a169443b861d01e21bf460448999132005c02e87b8913b16bc88f48999132005c07f815900ba11d43de48998cca42521d1c013002e3c420acc05d07ba017444c83a300263c5444e805d0cca03fc0048d9b0752000c586856f0a7a056424889b90d8e229603e839282b314f42468423072612f41858158913b017444c81f300263c521d1c05d113216741d18fb69133017444bc0171f3522564378893802239da448c335213110462088b0a911b02dc78e4861816e3602428c59d1f5901861bf916b00c1199602e866501fe004c55b46658cca01744288013002e212442ec0b71e21214602e883d80261f3233cc0090f591996004805d016e004c6c044e3a12a380a1e2c0a70789)) (q (ReplayFast.packedGroup 6 0x16540df431f8012001c78641ef82ea07bc2d988fb0d5621bc2ea835706c6133c18f823d0e3609aa229c4530a32114c0bb852708fb02ec32085df056a0c0c1df8a870c9e1b0c14d4453813e14340bb42ad872216d20bbc17708a616c40088e7a82ef05dc00a847c838f0fdc5ca82ad038d11f605b809f0f9a0eac2af8527016e1d4c1e74177813e13bc44a84ef013e005402c817710de176c23e82b91cb2003c786447d8b0211f44088f85001e39fa2edc05905f61c6c527855e89df13bc2b488930b63072404f44ef89de027c001803b0a3113be2d8809f070213bc2d5808289df13bc00145cd95de088c38c807b16ee0b7465c44ef807613ba0accfb302b23df22d8c5b1013d16d636e84f70646115421845b1807e175c1cb45818802101c73a44ef89de004451e8e748abf3c7451e8f128a5b1bbc282855e8a2b44248664507856a053c240cc1b0c9e03ac2548106871f00f484c430995ca2b0a04fc38f01760e3c04f858f06110e3e04f838f002a12021c7c09f071e3eac28a84530a0e3ed415a82d11f7a3f142ce849b1f8629ac008863515860a4c1ea8e7b05be0dec11686cf060a30ea28ac09f0016367a283c0171f01027e04f85071f1a1426361812c8a0f0e3c04f8f8b080220447ca80151e1e0b4400b8f7684df0054787409f813e02ec04f826f002e122e361832484df09bc04f86c307360054225439b8d8619042ef82b5077e0a6c1ac836910420b7c11d426f813e0e3c1cd86410016141c1d082b5060609bc2458743164e16c435f88d0896312c40e5409f813e142428a80150f9914562008811002a223405b83cf056e16ac0c48203024601d478f4509813e0e3c28485150a5a005c7be452d8a5a15a600a8f148a5b10042dd8fb90ad214b444945698c7e1602296cecf212a385408c82b50b763ee42ef8283077e0b7c093913306863eec62181e30dde268a28ac52d10b614043e38761002a15a400b8f0d02b60ba41e98e6f212a145470845698802204400b8f848a5b10042968811002a16ec78e452d8802216c40887c70ec216ec15a80111cfe42540cf8e1b0a5a14041fe90cd1f9200c423845098ad214222c0cfbb18861bbc2afc2ef0abd15a61cd809f0a0e0b4420088110016368a296c2d10802204476a409f871e14b4237809f002a3c4a04fc38106523ea44288fa705a23ebc24d82b50c6a2b0c1df828305d2004473a82df2266027c7d8452d871e002c6cc45278022005472c45198022005c7374515a19a3b2a030c3f5006a029c2798060813f310c04f450f8a5a0a0a283c00b002a36021e7c0170f490e3e1c083b5071e0ca21d2c9d31cfd0e3e1d28507071e0eae00083aa871f0e941c78011238a39e21c7c3cf238a0f940b0838e879f17241cb803d079d14260058d9a8a0f141c1d286a70b920f941f58397007a0dfc23c85090a1e14547698e1905de19aa28ac49b0dde105a287c0111ce1142601e88928a0f141c2848fcd0a1e0054446450f8ba60f940338adf0062097c4f64507874a141c284c63b0b5617242cd45078d4e17241cb803d09df004473f44d98c3e1b5433e44b785d2293225ac61104be0d8c095811a874b0e942b98fc10d8622ba1d2c6410d4e17241d28391096a0ad425b84d19b3a001c78b44b780161c7225ac0bb0c8214b418144af890a007a1cbc3e506aa13dc28c85b506fd0ca619483971f323de41f283b90f7111f600b8f7a88e30bbc7e642a9855214521d2c0bb0b1a0f9403983d086530ca41d280171f3111be00a8ab688db005c7ce43a586520e9400b8f9e88a7005478c43ad807e42621d2c32901fe0e941cb8fa508a60eb47c4445388b610f626d841c879f004474043ad87ca0dfc23c89750b710eae26d87a2874b0e947d38fa90b3a1b0c7d643a5872e3e6c05d8f9d0b3a3e842e483e511f6122c3a18b2706f213641e7410b87ca042c1bf4397802e0ca21c8c3e516590e3e00888c086bb3a043778e7e86533dec194833d89b600f40c643299ef2004473742c389fe1bbc04f86db0abd09862ce8f3a849b40942cf8f8c8497167c711402f87521234017845301620da41308b7f078d02be1d48045167e0e542b189f90b1202ba0dac4ff0bb502be2738581015d00ce29e848d00661b8426e83930ab61b220d6c4250b9903667be808b8b3e3fd2022c08b017212dc02280d908322b8c23783930b2e0ddc239417d9fd6167c7bd40d9811602e41d680d90006022c25b80450102092c24285fc81b3022c05c84b701da1a5433a8bf108e103562ce8dce8117011404585a9096a0e5c43b886d031e18e4126881f09de06d434282c30d49022e022850d0c8202ec045858d01aa16942f98485008a121c21180d9144e18841a9839314a20ddc63e8241028103661d28c5a81ab011420886211355022e05d8045212a1904194833d01aa1694045846d09a20bdc179817d06d2080411b80d90a1e14240d681cb090a0d720d6c045087a295206cc595008a30cc0d686210722036206ac0d50a0d036606c808c811702ec02288fb0916149c593835d0d5e12bc1c78c6501150cf605d8641008a11f40da841108da289c1a9833c865302ec02286410b5a0ca423e8411075515261b482368a87332415785488a37141417790cc8a2b0a3c13f450d80760632283c0bb0c820cf423644598436116439844a793de15a41cc44998dda) (q (ReplayFast.packedGroup 6 0x1e4076432f816e425407085ef016a089c05b83770a020cbc31f8ecb1c223dfc2ce80591f050dde1bb8f7a86bb17bc42180b4865f002423a8d9c84a316b41d48b3f086e1e02070c5ef016a18fc070802a844f17bc01580b5073a03fc1138251054d089e2f7802b071602d20a4c125016a00ac113835d03c6310c73a8f7b0b5a07147d784a70dde0cbc789814902662852197c5ad016e227c15a8221042a0db41848599065d0d7601580b5024a0d741bac3750b5a152a1bace6f001a3c321aec3ad01690a9e737829f800a364a113cf871f6216b41ba84ee824b0d7401580b5024a0a7c0e48409109200242af41d3816e00ec0ea81d305060a0411382a700390a7e0e480131e3d0496092803b1f624264789829f1f5e10262d48980853f0a7c15ec49f057a19a21bbc0091b310d7601580b5024a310c2c08f871ef63dfc2ce8f830c6a21246c9831f0076032c05b81f308720ba42e581d503a60a04141822705aa0072092c1bf06ed02d605a8f8d1f7600ac17781251cee274c3c187870ffa036c1ae8fb903e60fe60068f1486bb083437786fd0d6617e426c8fa6824b02d47c68fbb005604947be85b90f1242ac1ae81bf1f4e2e1c3dd435d8012366a092cfbb1f1a0bbc2d681c5094e3ee4377812503c6310c18789eb167a080c33982fd06c61e42092c5ad083247140df824f15c61e040928239816e2d7205ac239016a0d747bb800f1ce10d76204802b047202d41fc800f0412140c2df86ed06ba309c0098e58881300ac11c80b507f2003c74043f99f0e39bc1778503041a27ac2ba8f8503e63c3209ec3f90f5902d611c802b016a04f47bb8849071300246ca413d876a310c09e80cb07120fec20485a914de1f741d487270b720c7c6c9440988f611c209ec409027a16a40f987dd1e1a1c9c2dc413d85de10e409e847b995e047476a44399d963c347c280b7212a2a2428a8e1088133e1c42480091b4902d611c802b016a057c7c540b5805610e4065840908f616a40c78411016a004c7bd447b802611c67c2843b8a060fea21cc02b087216a40c7841103e63c4c05ac419007a06fc12780b4887300ac2048439087611ec0df847088f704f47d74471805610ec09e85b48877057c621443982be3dea204c15f1f610e960038d928713004c7c34239805608e41da840918860e247cb8e710872003449a43898b5a0e240e287dd0e4e10ec1d28fcc88770fec24f843b1d0110f6202849f086506d610681b4881308e401584091f2e10e449a830f000e365221cc5ad0b763e54096863506da0a7415a89c1093e3c3a204c3b5188600ac1c480cb0872000422c8409038a16b47e687dd061e1c9c4f3879088730ed462185ad0b761f743b2840908e23b5486690951c3510261fd8007061e36921fdc2ef16050e261c480b71e3e071417782c311190e262dd83891e3e3c7417782c2871316b43ee872714de0ad444f892506da080c43185990c6a06ec0db82e903ae1e5413d423980560e2411c8e751f623e2c621820d05de16fc2ba89eb0dda3c4c6138fae847300ac250802b071208e42dd85ad049e02bc44c84ce847316b415a889f047219cc64a827a87a716b415a8439113d0e26015838907a63ec47c58c43156e0bbc0e28b031f5d0f4e05b85ad15c610640e28c090ace0f1620c81bf049e04921c4c5bb238a3ec47c58faf18860bbc37785bf1606080c44f8f12857b206c32f40c58cca21ba015c453018a3de43dc845300563e6415e80c51ef2114c23a8f9c818b114c15e80c51f12175417d8a4f03c23c440068e72818b114c0158f99057a3e6c0628e730a020f4c1748a4f001a3c42062c02b057a114c76680c5016e114c7cd802b1f320af42d9845314ea29ac1ea8f9d02c21ef2062cf990c7e3e6c84a85bb1c263e74280859d1f420166324801b0dc20ba423c8a3515d61d72015c2bd08a603fc7bc802b125a00fc17d805921e60e242aa87bc80570eac22982bd09b63e2476680ff1ef244cc31f8e73165200346408d971e22384c00182b5149e177c08c83bf05d20a140d0897316ee1e24015874d01890af62298f9b1f4a04a47bc82bd0f72326c766811d02a73e2401d80030026217208ec4ff04120bbc2dc85bf02460f4c3c486f50de60fec3b187db02260454405811d08f6004c0a942bd865204a62298f9b1f4a3b3421e8f9909fe0af4739823f080a263423c81e306fe0fc41fa81291c2604644c442bd9f363e947cc84ff057a3e243a98fa30dde078c1e280cb059a13240e3c1c708650f1642e85cd1e210af627f8ecd0c423e742ce82ef1f42185431a885d16063e8c15b883b057a16ac0c4818715ca080c0d0827d032e0c543c483c50ec61022310c4ff1d9a365c1778615000e217230ad0950b76384c2d88fa2887b114c21e8fa51f363e2430a8e73041a0bbc28189eb0aea3e8c42e85ba8c2b3e247cd8ecd07563e942dd90951f46384c17785030b6117f61f28160865f0cbc37b45dba2ba0dfa0aac5ad02aa098c525438b8ba60cbe2d6838b07ca01b41a8832f14fe06f22dac0091b4516ce03a8fa288134334709437586ea10242d683a915ad0fe600280091cdd0dde01d85d708320fe44db86d911460e4c1bb90cf0ca116c68669109151116062d687288abf36043bc8da28a4f00346c044ef9d0200146d241bf87520c3458681c1037d133e43c8e58837f) (ReplayFast.packedGroup 6 0x34c82680151ed1034e27f860916063d1204bc09701a61ea476740d3812e093408f878f012e034c3ad8fb481a7047c3c791c5012e00ac0f185ad0b76129c06980eb0a0a03b409b90951c8504de28282ef0dde14b44f583f70bea080c3c08ba510c61cc2075c0eb1ec60c3c09440eb8b5a227c15a89b504360c244c140d3a38a034c7a78007061e3722069d1c50b5a227c15a89b504360c243584097823e1e3c0e991c5012e1e842dd85ad01a6140407582ef07c21f740ee87650e4e04540cb81310406227c27182c31d8e380424f80350fe610b2075c59f1e11034e77c8ef51df61bbc28185bf07f6080c44f8ec2812f047c8e281e30b5a1e3c2dd84a703a6025c0ec826f01a603ac79c8007061e36e2075c5ad113e0ad44da821b0612168481840d38b5a29bc2dd80eb01a63cf4003830f1b79034e28085ad0dde167c79b849f13822e540698137122903ae44f82b5124a0c14075807f000507662dd901d2042408c2d0901f0c6a0db414e82b5057a3cca04bc1710b761e3c2d6806903b6140411a82ef07c203b43ee81d90eca1c9c08a8113032e080c19b889f0b420b4c10987932346025c35a88330fb615fc06b880285a716b43ee8727032e0bbc16182d301ae105c2fb842c85a7425470742358f1e076c11a859f1ed6001c4248de4846b16b444f82b5136a080c10d83090b421f743938235212a39320edc5bb05a6140c076830b03b6144c1fd888086170bbc28185bb0b5a227c15a89b50406086c18481970f0e168406d90651512418a169c30b061e0b4a185c5ad113e0ad44da821b0612168483342d39ba6001c7ac41d3823e1e3c2d6802b1f223f1c76991c51f5613fc17787dd0eca433484a8e18823f16ec08f416583ba059411a411f83a6047c0e982d3060f1f447c442ff9e8238b40038ad51b7d0b4e8e281d305a60bfc4fe884b01da167c84a8e3085ff074c8e282d305bb167c82742d39f463e940708f990b4e22b414e82b514ea221c3ea88131f3a170c2c28fa083a716ec0e942a7a1561f6c1c38a6884df167c81741dba12a38220e9c1d3049a47140e981db09c214ac84a87a90a0a03b43cf4251880214b20edc177115a0ad42b441d3a38a076c128826f046222b441b86a10b4e074a137c8370d422044200886a84c7098c45685a70462074e14e81d284c7098c0058dbc84c72044200800b1b7109460ed8177115a0ad413741dba38a078c0c981db0462169c45682b5055e13240808ad504a2098c15382d3002a3b22169c50101da005470742a7802a3dd2131c8ad055e0ad452282311022081c1fb8617004615e4620808c84a316143974101915a0ad452282af0b4e08c408081250992081c1288263093a002c6c84263885a105c1fb849884a337bc0038f74840f140414e85ef093620444ee8803159224341fb83ff0faa1f5c40987850cde19b42d0859f0dda1c5419c84df05a6186434d8797103a20a417f884511121be41218434824b169c00a812483b747140c981db040e1404113825104c63c2c07690951c95098e17785010802082c00a84330b3e1f1c2498761022a3da40988a2884a3167c83d42278936204440183f708021f5c3c2859f20ea065c21a820303ba42dc7224207844e1c8428182ef141e1f8a0edc20700d205c40ed800b0ff1076e280849b1022200c20087d70ebe1e1441785a104a20bbc20b8197086a1ad408986f103b6076429986de84a3002c6f44207840e089e8348ef90a0603b42894207840e140c1778a0f00163732103c00b1ba5074e24d881110060fdc3ea8813093219ba0c9c1770b4e22b415a801502b3161422541499e663cf479f86091e7104a60038ddc824b161441840ed83ba1892071c5c9072d03860948f9e818b167c7b540b588ce17a203cd16b186500ae2f7802b08a602ec022858f0f8500ce16e81b1040e0a6c1318538805701e40158f7d07ba00cc01d807900563df441e8002805701e42f7802b0066160473b80b5000a09446cd40b580f217bc01580330b0239dc1d683f880f317bc01580e3109200cc03c80b501c203140b8800f0325038e019807901c2031433c40e1806601e42f7802b016a03b442480e10bde01e401582a701c616b436b8109800a149a076cf7b0b5a24a2071ce6f1ace16b436b80071cb103862f7803300f202d42ea863f05f600ac0e981e11e1a3dec42483a4816b17bc01980790056134c07f839d06e901e605a85ef00f2049401588490cf102d62f780b500f2049407140b5806600fc2eb85ef024a00ac0e080b50752093c84c81090e2e0df205ac07902e217bc092813c80f317bc0a4802b109217bc0928079016e226405a886080f317bc0a4812500560a9c2d68a6f113201e426740b5800a396203cc5ad113e0ad40c3830501dd00ce2f780b501c205642f7802b01da21242f7802b016a18fc11380e101da01e418380e300650c1e1d485a9167e0c1c34b839480670ea42e3807306fa0dec019832481db038403c813d054d038e0078e7480f317bc01580790c6e02d203cc0e10bde02d40ac82270bde00ac07680e100f2212407140ed8bde02d411380e100f2038c18f84d108ea364a071cf7b00263c4a03cc5ef01c202d40ac85ef005602dc05a82270c7e0d742ca832f00060ea42b78b0d0a7a01e42348423072612f418584dd0d920ebc32a80e322c501e688e86c7095a))))) (q (q (q (ReplayFast.packedGroup 6 0x347a240d781ae055409c859f0eea413c81f904d209240d4087863509fe0ef400687c71e8a036c1e680b7096d035e0aa8139100a10742cf904f207e404432b80d71c6105560e28155027208540da81e10b3e0c3c7ad80071ba906d60da830f0b3e00146f141b583c2167c0da800d1ec906d60068f511ed606d479b4215842a16b404982e6842b16b410a809300cd085610a81550b5a04e404985a10b3e1cbc086844b087a41ca10ac5ad113e02dc15a821501de2494187873282ab04e40aa41e18b5a0c341e941c78b5a02dc15a81e0827304e456581c6827309341db826304d6167c81a8139209109ae1db877484c71dd444287d0849b443c2fe838b0ee9025633e8455012908e620583b0846b01cc11c82348483167c782423995b60f941bf839f0e8108d62b9839107ca02541bf853f0dd618041b18610844f42ac3ed838713f5088e75a8ea90c123aba103c5a70b9e166a07ec59501f907fe0058d6483c30624077844f020e15e427388b283b739ec0028d9e804f009c2a341d38b3e3ad20aac5ad02aa17241f2806d0cfa193433b41d1881e236209cc5c7080a083439581d7161204e43c183d50ffa21944f641c7954a1dd20cfceef0327167477641578ea239ca0a4c0730dc20252098c501050d04be00680071ad904a66e2859d1b85049602283de821b16842cf9078819f14140e940318b4e251a011c023076e008c067803081d71dd43e140cf844600ec8794031819e00c2019c8b91eb500c601980eb021a00c4173802300ea171c31f859b0c92006c37082f304da196427586a306d21dfc3918200806300cc075802300620b9a086c023007a171c1d5866707ca0d542b680950dce1afc8988747054a0a6a080d0250b3a409a071c12f10e214ec36840338046038c0198101221e01d43e8810d209a136c81d85010b3a414c324872302c20ba471a83d512e10436086849f09b61dd40b083d514d61d52086c0b70fbd0406011910f0066038c01180310ee900ce011910f0066038c01183ab00ea02dc08080150cf5040605b80150b3e3d9451e8f508067008c88780e3004647142dd803100ce00c424d85a10b3e1cbc8398401085900c62e385bb226618fc018801b0dc20d8c51a865904d6067c019892681c7008c0c9802b221e3e7a069c02b1f3d033e2d38843004502a60678f88812f171c318801b0dc2016c26e40958236090433e4023804616040118097016e088c000836b0b2a07840e8880905ea09cc3da818103422004569837b06fe02a42a74023804609340118097012a034c18785ad000202dc0e284590f22080c11680e305de065c3c487632156040428281230f76044c08a83f707aa045c098878106a20dfc08683a7098e1814032863515ca448c2ec81ff0706186a080cf4f000e3722071c1291ec503160158fb4812b025c13780970046025480780150f89025601180eb01c6025c05b80c5012a41047a190331dd627f40768e2f07ea040482285ab0c76055a080c2ef0a5a27ac1fb8007040642dc6e04095816e04042d582b70312080c0cb8789215604941058094824b00547a74101812a005443d825112c5031682380151ec5025600a88be8047008c2d68729012e008c069830f0f1e16b40008095016e071422c87910406031408087dd0e4e065c2cf8f37023f001c6db41018a0620dc0808dcd000e3d4a080c2ef13d63744003894e818b140c015811f1f21025604b80230f1e0c3c05b80e1018a001c04a40e180563f1a069c5ad0822106457183c50f02125411c402381c6025c0f180b70002008c22082230ea6038426480d313fa0b743ef81010b26201424f86ef038d04060d9903720762c0c1748a2103a9034e04b80e3004611040708753016e034c08080150b3e1d4c05b81250c123da2092c4411ec9040600a850308823d4c7ab8235141d034e04b802308820a740704023812e09bc071802301a627f40708101024a05242d582b70312080c3e881970b7e1e2437687db0d16307a0a4c5930fa20fec4024125812e03844fe80b714f6291c0768e070586291c0768e0705de3d1c5458a89106620d41fa87630e4e076a080c0e100460b72069c09701c6008c4fe80b71f3240f48068ee901da034c11888ad055e0bfa069c0e300463e6404b89fd207a3ba480680ed1c5a2a8481b83fb058640ea011c015012e09dc09282bd01c6034c2cf80b7115a0adc264800104620abc3da8a4503c6008c08082631e79008e0118f37040e3da2069c277024a0af404b80b701c6167c00a82a70f12002c06985ab056e062410181971e6d034e0a482ef01a63dbc1138d8c857b13fc071809703c602dc07088ad04e60adc2648015126a3c741778a75166104960718097016e0af4092809701c60b4c00a893285a7005413b809701c6140c15e80b71e663d4c17780ed141e38247ab82c38b5618ec1fa8156857b025c071846e84ef09dc04b829d816e167c00a8f6a84ef025c070826f8b4e22b413b8612846b0ba457742138fea0eea0edc00105de10d42a8811282af20ec15b8157030e0b944de84f303610766405917f0869038e04b800101c5074e3548758823f065c2df87270fba047a09bd0150b3a404206bc2ef0a06295c3c487870ec61f6c06d81150cd22a2409880d70926306c7a3411f9f5e1bbc7d540eb82ee3e6a04bd18d012d03860bb80e081a7) (ReplayFast.packedGroup 6 0xbfc1f94149861e005c2f982850c8202ec2c68479129603740228149202a41547778e3305de1d7400785051d3a471481c41498c82252c0a480170be60a1432080bb0b1a11e44a580dd008a11840c980c90e961d7c09b859d039e146c82741798a0a0bbc3ae417585f605e40ba429f8be60a34148864101761634242848709f6070c2338121225a0fb414f42ff8b8e17cc14682910c8202ec2c68485090e0c5c31383ed082602d41a482fe862f02ec0e58353069e109c3818265043e070a187c5f3051a0a444a5864103e2172c447868f0f2a04843b5860303860bd4290430b8b3a3bca0bcc88f1342148410c817884e7070c2338c60843f087c407808c81bb0374139423f847e0a2a17fc2f705050ab617e836105fa0a44156407997b201e2139c273051508ce11984270e0e1862178c93b09b90b8e1ea814085c322f46c542dd8b3a3bf2169c3e515b6083c1bf8cc509210b3627f880685871c0c19942bd8b920f941b742ad86c60c543d54287802e0a1a154c2f509710a9e316876b0b06301c4ac42a588560a0214fc4b1003d0a760078868850f003c74c427788ce05aa13ac1bd0b3a00246dd427382e208fa137c59d1bb109ae2ce8dea84c7414c2ce904c847f0fd40fe917312f644b409081ae844716746e24215806a0fbc45042079c82167471f41f59bb216746ea41ef8012371a0f5c59d1d5d078e00b8013151d078662c9056831f063c2d484570822072a0efc27f18e60a020edcead03a3167475441cfa072167481a41c78b3a3a6a0e2c8551d3506f60048db68363169412281d114fe2f0a0d6c171065106863078c228307067417041778b8e27b20a3c02301b104f602281ac82730114656412f802a04ba099c62f055101360268028824b008c7be408382c6020a011c0230051043e27481bc82130ea42ab40ef805203bc08485191ce5042607780291cde00ac73d85a5061a04f2077c029001e00447bc802b1f021694186829e81a718d421f40af8012368201bc5cb006d0196151806d0c02184404a8363165d00de01b83f506e607d41bf80650bd6150418b86ea805302bc04180ef005218ec0e28e730c1e114a057c0ef0052071404180af02ee034a057c0ef005216ac5ba8139010603bc014863b17e60adc2d580af1076061c0c490e721fa080c117860d18861a1c60f84e505ca124c19681c315ca1a341748319037619743c484790ec61f6c4ce845d0f9903be0418045039e053a057c2b70c760efc1418b7517e616ac17e835906b608bc55886ba805304940418029015e39cc00a8e59016e0ad40ef819506121f22057c083005204941878e79015e396405b82b5032a077c18487b6815f020c41c4029824a00a404185a702c900a60148083021200447d14029821204942d38083021e443c05780ef026602dc15a819503be061c0c48309005103be2d38207089602dc15a8187031200a601480ee815f020c0928109021e443c2d380af026602dc15a81df030e06240d882e301dd04ce7888f1f09563c4a087c109024a020c0d08133021e00547c480d71f4904ce0d081090196132404182cd024a169c0e38c4303c604cc503814706b20d6c1578182838f068408480af815e04920d0d10f024905967d9859d0b0a3eda084c30f0106071c084414f88a6034a092c08308a6049418780d2824b020c01581da810704941d08082824b020c0e781e103d605940f781a103660494041814f1cd6399c73082511cd907be00a81e083d7020c0928858834304940b2879d024a020c05d847d03d606843f441eb8c82183c05d81ee83c3020c09280450ea1068602281a0839f19043074183845e060a0dac33f098a0bf20d0c74309962c9a092c0110249059604181598ae605563208391029317241f2837f0cee11541e84125810604942d3804502b10496041800d024a011423e83a11e95049604180450b2605241da8083080a04943308709001a011411f80bb08fa3d34377850516f6132c2d08b271e9104960928082829305240068083008a1d540418165010601143ef814f81760e6c2834149801a020c05d814f02aa19842f8814906e211120aac0bb008a05542b98f4107360ad4240418b808a1d520b2c03f008a0ab20aac0bb02ea0d9c17d85d504ea05fc0f54149829216b436b85bb1ead05267a082d12075035e17780d6815f169c2c2824c8107020c10a8744810702bc0aa8082821f1da458d82250ba20abc0d082f1039d020e11180af0106004408786610b5618ec16882b71076188c0c48187040608ec0c5834d067e420c423827d050a194c1bf83f5002a219c0b28df0821f00440a483810b3e043c75988111d4105260da801102920f9404a837f0daa11e42cf8eaf1d66120c75a4149802205243f441b5875616ea041c0af0702020c20e8011036a167c0f08eb2836b0bec0da424d87ca0dfc1bd8adb0fb21802103c635040d088e05780110b3e08760058d70842b004405741558b4e00440aa41e184463a820dac6490fd1035e24f89f0810716ac5ba8929010502be06b875101ae02bc2d681558b0a1fa2057c0d7038a05540f080af03c2167c22840af8b5a02bc1d48b3f049e13020aac5ad01261fa206bc15501ae169c0acc5850ee9055606b800d0b4e16842cf830d02b202dc44f821d032a0ad418480051bc104e62c2812c81af055406b82d10b3e)) (q (ReplayFast.packedGroup 6 0x40d40c9904e804b42540168025025205c40938635023600f405683290a02005c70980591d9902b601680171c263b347cc81ef1f4900f60168896804b0094085803d005a03fc1aa83230f5e12d2012c129034606b484a805d026618ec0d9802d02ea054415c815b0526334417e8c950d9e0d0434c80f3020e12fc012808d01820ab2012c0ad004a0d920bac05d002e27f400981751c0e03b476041ad805a03040a741a3a12a06cc01681a300ba06b40a8815b062614720d6c05d002e004c0ba8f411c0e064c76041a3805a1ebc0a741298176163c0948126832714140764129802e1dd2093c02d024e16742364127805a005c7d0411b805a0ed40d640df8ff60d0c5a940dd852e0372017c1c10ade2c341d481bf05e200ba06ec467104a09ca058c03f0579009e8b981fd05160fd42de85c7004d00ce8b981fd047e0a2c1fa85bd0b8e217c013402d82e20374019863f0b8e020401682fb03da07c407a85870a4244c40b5834505ae095410c823c81030b7431f82950dc2196432482f702da0b942b84039816e00e203ec1c30c5202d2031c11d016e0ac4555827280730a3439d402d8066171c31f80dd005a0f941d5830f04fe311c372826508ce046a016c0330c7e447c06e817105a6018c0408073007202cc2d7856f161a0ea43028ccd09da00b41b28393034602c403e90990026105201cc08100c600cc31f80dd051200e4185406385a600cc31f911f01ba05c406f8081023a018c2d7856f161a0ea466684ed034624641588013109214d2031c0330c7e171c06e8289061602dc03180e3062e0bdc38286d30d96311c28b860506fe177411981e28103020405b83188103049c0b8823f05a600cc31f827f0012004c001804102e208fc019863f223e03742d7827505c2000c55585c70562070c23381210bce1b940404127806618fc144812881bf0b4c019863f223e171c06e817104b602cc06f811d0b5e15bc58683a907aa0fc423c8605199a13b401681a30122246417b85170da2178c0b78285040e064c06481190e6e1d2a06fc0dd01be02dc17f40df84b60b4c019863f04fe049a040c10908d20df425680df01020e4a093c0b300662aac09380dd0d3e002417f8dd71baa376c6bd8dd91abe0ac410486930232070c23389c712b5096e019863f0b8e0374144825b0616018c071831705ee1c1436986cb188e145c302837f0bba08cc1434317823a09cc23382f305221b9c193430b823a18fc2e38aab04e60bdc382826522621b2c62383450a2e18142ae837f0bba186212dc0330c7e0a2406e825a84ff0a34294827e85a700cc16986370253005c004812885a7047403982b305a60a44185826904da09cc3808b590d12311c1e042d382de0b4c23342b3823a2aac159827283db0a440f68bd485670bdc1599130822b140408a42d38c7e0bdc159827c85630bdc1588816854f14043a74033854e0a54175803280af086402b42a780660b4c114c5cb03e2318c08e816f05221e5413982a705ea08a429042d3806605c441541e98b12040a02bcbe91856015c0f484d4855b091c2144275a23a041a127c7f109860df201cc0170edd00ce169803304ea093c01c83e701ba433c54084e918be0dbc18b84fd21c245742c186050ee2429c218427585a600cc06e8275055a0cda1a8c37f02820d3623c81d703b10ce61f2809506fe2cdc0a04175802e05d219bc03301ba005c00784db03890cb62ce8eb2863f005c5d543178786311c187c5db06f50c2e4f986cc85ff00240098d8885bb0eac02342d38066011c166c00105790ab60e083a9037e2c34234840d09da068c05842758066019406e82d30065096e00b8bac823b0a344bc403382e2005c019811d008e1dbc10fcb79052a05bc12d8635055904760198735023a087c424803304e9087e0198017026d047616e8033802e05c401980470c6a2de414a80b702de096c08e821f055b0c5c32c85e30ade02fa10fc0131e81047614a816f0c6a0bfc187828b008e02dc08e80131d81047606e8c89008e02dc08e817580263d3208ec29502de075c02380b70026189470340bf852a0ab40a64033802e037405f80b7023a00cc84c81e7039d00ce08e80330516087c2ff817505de19ac23f80091b9d047605f8033002e047414580dd016e42640f3819f01ba02dc84c81e7137e1fac0f7c51b034b1d7c3b087d70f8e20b208ec033002e0a2c0f7832d063e00240d28bdd1ac6146c08e87650c3a379a0d2c2cd0b3a1f5c0d28d6083df067c14581ef0012356c6e282cd0fae06963af851a817f0c2c01980dd066e0ce418683a90ade2c342ca85a508d211e488e840d078e068c05f81a509460d5c3c5877f03ae07642ff433990e60cde185803310920c62197c0090026362a196c009088d0c7e00484f88633002400982e086170a2c00b8033033e26fc3f582ef0cd6004c23f8f488067005c1858032862f0b945c084bb19790c2e14a816f008e02dc31a80dd05fe0c2c187c2c70ade2c342f189c88617004c7a142ff96f20a540b7825b02e206bc156c3590a520ab41ed4033802e00cc17f80b701ba42640f3884080670374009803285ff002406e81f485bb0374080421f86163bda0c9c2dd1e01033e177878521a620bc0674175801235720a4c413043d037632085f305220a340a4817501ba05242b98641008a05c488f829f0b5e) (ReplayFast.packedGroup 6 0x654292818683cb05841f6809683ab022c498407b807601ec0ea82170501078e05d835f011609e42cd41dd8046143401440ff805a03fa0e9c02b1f01072e11a84da839306744d0417d89e22a4c0f4872c82f70a8c12641778332119c29286e70efd057629482bb08cd054e1028022829b332423382c8827b15f437d40e790ee22b4118813d0656039c84a41458c7a12bc239411595360a545bc8115226e14942b884d707b60adc65e4115852a05bc8d98b79008e000431a8a9b022a32f409a865901e212342ec85e3058a448c2cd837b07b605ec1d989df048e023c097875710fd045615b85ab022905062d38584822b0f6c0c48315036903c654d846702d605bc14c852481c3029454d85c50b4e164412283a714fa072c21080f1045e119c41281c2815b008c7bb40a381162c6204ec0e1001e074a045c08b002e015a045c057013a004c2d2808b0b3e3d140e48772813b015c01685a501de02b40a9408b804a1f4202bc057014603bc461808b0282169c02b85a301463e14077809d0b2e16547bd8ecb064a006c24786e1091a11e4199805b13860ba428087d70ebe002c8668d930d5a3842051c0570b4e0c94051809d0b4e006c24786e1091a0ccc16187fb0a221f2a051c5a700ae0c942d385a3013a022c02b8141028a165c2ca801b091e1b8424684790666016c05182e90a021f5c008875f022a044c71381191dc104562d3879b0116050424d8057013a05142d3811514d60f54192888b15be05dc04b825f0cc5045624d842d070a126c280803b04560d7c23182e90faa1f5c3d9875f092e2bb408a41458b4a169c2de83f506fe13a4192859f11160ecc00880611d1505062d285a700ae046a04ec0570b4a169c04e811b9fbe03f62cf8f78813b015c04585a7013a03f41f283b901de0f940088e911bea10741bf8e8308f207740ec40fb8b3e3b7204ec0570b4e02740e0859f0016364a04ec0570b46169c04e808b0936046c02b85a702823dfc80284ab0f7e3a2c1fb8325014a0184711801502ba3c9c1ea837b1dba0ec40c9814501f63f520a0c08b0936046c02b85a70b3e03bc7c387bf07ee1b8c052814100c238420a0c8870fae1d7c077801502ba3c341ea837b1d960ec428d814501f63dda08dc0570b4e05f202bc14d0282169c02b811b00223a1a08dc14d0282169c08d808b00ae168c7f88ff30516387c76c849b0bf63f444b681658cd20bbc4e8414180da0b7408d859507ca2b6c33b814104be2d140abc491199a311c1e5411b8b2e046c0b285a7029a3fac2ce80811fdd046e02b814d0b4e046c0058daa8237015c2d380150022002c08d838f1ad1015e2d285a7029a3f6c02b84db0a3e3a1202bc5a70b4a05347ed808b1fbe165c2ca81571fce1dc470e811d1dae04640f18fcf03da015a0f1c5030a9a16740eb89f51fc5055e2d385a5029a3f6c0ab8fde82cb0f941078adb0472142c372855914b1055e2ce8fe3014a0f941078adb047105461748096829b169c2d185a5011605440ab814d1fbe02040b2414d82a2169c2d185a5011605342d381c1001616746d9414d829a055a0e0c00b1b5d0536023829516f2000405b816f029a02640eb82d705ca0f6c124813505d211e422f87d70f0a002c0dc8da682af02fc0ba8157035b002c6d941a38b3a3b720abc0bf0136167441581571fa905d67ef81658b3a3f8a05fc04701ea02fa0a8c08b0b4a168c2d381511fbe047465e81651fce16747f182950c8e04d40b7834d1f9d05962d185a70b4a054408e8cbd0b2e3b5c7f28fdf0b2a018c0408033099202647f180e3054238720a8c5a70b46022c0a881650c8e08a20b2c175002a055c7ea8f210b3a02dc0238fd882af055c0b2900282eb005479780b7008e026a0abc0150b3a059479681572011059624d888702ba1f5c1ea87850282075c21a41518b4e00cc0a8808b0936165c2ca808101c60c5c17b87050da613d46238a6307aa0c3a0a8c5a70b4600540318f2c81a300cc710408b8b4e034404581250b4a3fd42ce8ff902a2055e05b804682a33f7400a8f248117169c04580d1805a169444b80170b4a0342094c02d1f12017480c41278b2e0a940f2411b82360a8c79380950dc2215a08dc5730756046c8e28e5a823700440068f22822f3f8c00d8fe68217167c7ef40af8382019427b84dd00d9029e0028db0807b029c01a850505de00f2004c0ad004a00243f787990582017c1d482111619017e2cf832e8013017c0568025001202bc2cf8b0d08f2042c0ee81d900ba003c75a40af80ba06fc2cf8b0d08f202bc0ee884903b24182057c8491c6d002600480ae8217003c6fe40af8b3e02bc0078d70815f167c6b0805d1bca35f40af81931b95017e0568025015e1fbc01280ad015e02b42cf8025008a0a7402f9094815f167c08580af0b3e0174022856f20de3bf41f2819320b1042e2cf804500123752057c0451c7d02b601280ad005a057c07740ad804a02b4057802d00563eac00488491b3d038601680e081e700b40158fc2815f00942d28585005a03bc0fc83a9015e00b42ce80091b3902b60168025008a0314012802d0b4a01140b2405f80261f3a02cc59f01dd00960128017001e00b40ab402580b2009400b80b700261f7a02cc025005a02dc1d1403d80be045c089854d0ec2075c3e38212804b009484a91c5002e212c02e876d0b3e))) (q (q (ReplayFast.packedGroup 6 0x2ec0a34091822a021404880bb01b1024605d80b71e4a02440038dac812302ec06880bb016e3c9404883d5002a15bc7ee40f1817603c401141158176008c05b811503ea08bc0ce8168845f02ec0118cc902d605b41348181003a08b4115c01100e907d60fa80b70176008c08a884083eb02dc05d8023022a315c0b4c1f5016e02ec0b4859d000e3d6a0b4c0071ebd037e0b482b701bd02161158009016e004c042422b801200b40098934825f01a4008812f000a3612114c5050b610896019811a843f1b0c0ba405780ae184a10ec6c303d104ae528812b1865083609280451ef107fe11d8180816b04842f080b4834f160c1f6830f01460582031c5c702c20dec03181a6837f1b942f1830e835f16747ef41ad8ff6013a0d1c6c30346013a0aac31f002a2bca065c59f2009024606580071b5a00547ee81831fea3b6c08c81bf0bf62c3408e81e51fa62dfc411809100961ce43b0859d0a36013c0408ffc8247167402740b582d625ec0d7404f809e401c05a81d5016a048c7f181551b6614c40ff40b5835a3fe40f6815903ca02d47c1828b1c4a402c7ec82ef0a0a3b7c86681190ec215343e381d705c60eea0d6d00b02463f8c0d681ff802a3caa0d6c1231fc6013c80387af2012126c22d808b03da3f6405b850308c600443eb80b9019e47140f241558246002c7f14123809e401c2e281ed1fb201142d2830d05123fe46d980050172109443b849307d218fc80540b58b3e4002027c04f0649018e372830e809f17bc09181551fc601147fc81ed0c7e02cc2e3911f00c63cac05a81e507ca2b6c036804f02ad02d60228ff91092001c6d940638b8e18fc03180b7056200e455580030386048405a83d507ca0fc40f2804104ea25dc0848acc82ab002c6d98123002a018c7954123a016048c05c81551ff201147f181ad03da3f640ac81e5008a3f8c10582ef0a0a1f1c3b08edf219a00f4712415583da3f640aa81e520163b7c2f780b305de0874712415582460cf405c4123a01607fc7fc812302aa0792091c1ed1fb201147f18407041a048a0ffc1ff201607b47ec821f03ca13fc00888151fc60b1c804421f8bde0ce210ec501034a43320f6c1ed0649082627f869c83db07b47f188f7008a000401d80b9001a3cac0f381ff800a36ca0c6c011031a00ec05c41ed8bf607ae00880b883d3058c19241e58f963dec0f48fe903ca17b20f4cfeb0176163c2b541e59db2116c14a816f03ae00cc70f811901023fcc323896d0a9a3f4205fc081017d076e0ed8fdb080a3f820edc40708063fb20e8c4531ef107261ac8548838f3fe40e2c59d1fe9060e0068013017105a666485ab0c760adc0b6827d07b205ba06fc2950b560b3c3858188812b06742c58cc9016e0ad462286fb050501d601480750352025406f8075035200a4078813f8ce604f615783da81c32d7c0c182af02d1037e02380b703fd025603a81a9005206745bc407583da00a407083810c86025403a83390aee0254070838100ea07440f5859d07023ad406f860905a23aca026d1b3059201340fb813d08ce00a40ce858b055e20340be40e1838e038400080290f4e066c2ce802918ae16b404a845103fa227c15a889b0a5e0cea070c02918ae000c2ce80b708a1025604a8141038a05040d480290b4e081410440df9d3600547324095805203840d480950b4e08142ce8450812b06c41f881e880eb01d40148e9b0102087203ac0750392076c01485c701e218c4370835b01be025409f81a109ea05840f28e9f043e3a4a0e4c5c70052072419681a901e218c4370835b01be025409f81a109ea05840f28ea71d2e087e0eb82d883930724014821f035203c417b81e4843f16743218a3d1d42025437283e5061d07267558eaf043a006c0b085fd08f20f544bb8ea281733a2c02c80b90392011c74280b7002a396a10ec59d035107260e487e7052a0bac10f41c9839202043f3421783862c8418441ed83da072401686c3089907b601485f3052207b40d48cc9008a071c10b82af0433149413b4217860600a466485f30df607b40d482098b3a08720f6c029017607b42a18b5e83db00c40f681c9005a00243ce80ee83db02ec319802916be0a5412e82af1892196437482fc83533ac4460802703523ab410b8209118200b47478c570592081412c8e9d0b563adc75c8609002a3aec0f68e68841323046ba8209000e39a2104c02d1d1e332415a80b70c8a0a44005834b0b5a3a720d4c0451d3a23040168e8f04320824010c5f3199205f4164819d16ee00840d44219918200c414542179d4a085c75d82131d1e00a41c58e9d002a002c73480631ae9085e35382171cd208640168e8f07ca07a419c42198a6e03ba10bc6a7002a019474e4209801635d20beccc9033a05f416441c98d8602e6747859d1d1500c60188029042d00c610b8573017206741648031039201340be41c9817206748b94031839200c205cc1c9008a07fc018c0b90006010401880b2839301140e4820903ff04bc0ff8e5e842f229c109c02d00ba03ba0bbccc902ee09da0feccc903fa2db415441fb82da05bc0fd852483fb2db40fe85210eee0f5a108c08b0b0904a60948fce84130bec5274207817212cc254814483fb089429041f98046169c54a41e9832a183c0fd86c0832b29f40ca81c3055607a20f6c63f056200e423341e98b4e) (ReplayFast.packedGroup 6 0x3360008c8c819700041f140c78002458a05fc001155502f60008b2a817700048c640b7800244ca059c0012129028e0008282813b036488f406f819601bc7c340038002000a03ec5c500f9026e04881608133076c64f409784260272048c6c3014502260ca81f8810f00b40f2408580022c8a040c00104f501de318842e80e31724087406f8136011e000804680c71cf41dd401380263f5202fc045043d004e2ce801280b31674052804e809302cc233810907e2106a01ec3b308d100de11888ad0b4e0814073828b0655004e361804e800300f401b8001016e004c00b8f448027167c009403d81760eac02480b7006e004c01e884900bd01260098001016e20fa01ec013016e02ec0008172806f02dc000806300ee004e02c8001007a02dc01580ef00de3c62000c03d01ea004c068801300c602ec08a8001002618d401b806300b2074c02480150215012600080130c6a00dc031805903a6001c42486bc806f00f405d808b22010006024801300e2018c01e81ed017600041d588f7006e07947bf81311c4501c60318edc80df17440f1405981ea00f201bc5b7006d01262ce8063009e00b401e80490ba2078c02c4063807a02ec000802316da33241658be903860bd415782210a4609f40b381cc8093167c079403d807a02ec011807103f601c405d803d0046037c03180b700923da489b806f08ed01c605d803d0046037c03180b700923da414a8476809302ec01e802319920124038826905220262038c049017600f40fd8022809300f4157835b00e201bc05d8023010a0eac040827100ae012461d818902ce16543bf80bd12c9012605d803d004602dc03183ab00e20a2c03780910092080c116807502fa021c3c481970c0d021e55788c68103021c01e82af00e201bc0488063009202ec01180b702de09f40eb85970312080c0db80810f11021e01e807100de024403180490176008c05b82e904da05bc0eb81b90f120eac040caaf0a6901be01e80bb0046332405b800101e20a545bc806f06ae04f48d9816f13d206d41a08ad3010e04bc03a4071817600f4011808900e204f40784071810202ec05b806303aa02440388f6d1e9228f41d58f5480e3020431f80bb007a008c664809704d20a4404c80bf02d6061c0c08595037e01c205fc063017600f401180b7033a16747a2800b1b15026629281c302d6094c0c04097807a02ec011913703f5022605d8023199209b417b857081030edc01e4063817600f4011808100c616b462b80070132167404488431bd90226044803d00c602ec01180990b3a01240038c570102024421d80d7012e379a04cc049017600f40118063000e02440448c570b5a210c508843b01ae377c04bc82700e9022601e80630176008c62b808101be22ec2ce80071bd5018e04080910112127c04b80150176075431f80910756447c0e7894500c5025e04880890102012401e80bb004600540cf809705161faa04bc49f012e11fc82a850302c9025e08c8c59000e1f5c3e9875f0e9203240638285019a46cc08885031b8d0226040803d0176008c06f801504c5020601e80bb0046037c6648cbd00920244078829500de04d4157913702de11e417681d703b21e243ed801503c1012601e80bb0046037c6648091197a01241d590210e6a18d40a08295026a020480e865908f2408c36a848280df02ec01e806f00450126024803d0176008c04480972022315c08f40978092022401e80bb0046037c6648cbd007a02ec011859d012e405462b80071b75025e05d803d0046024431a80f1052a04d409e8659226e11e417486730daa2c4c80c4089807a02ec01180b71e6e3cc42ce8f3b00df04fc0784049807a02ec01180df012202dc02480151e7a28f479c4049807a02dc0a08015082900f604280b7017e00f479080151f9d00f60488085016e02ec024803d03aa01bc16681e503ea022400a8f2908020ff4391804e811300f40248085059a07940fa806f0176075404880b7002a3814794885b08021f1c1fe81a70ec2013c0a890cc80df02ec04880850a02045201ec085017600f41d5896c807b02ec1d58089009202fc04280b703ca01bc08c8097013200f47024099802a012204bc049010a02dc04b40898092024404280b701760eac0f28089012f0054797408985de0694089406f83ea012605f8091010a02ec76b80491fce07bc08a4049810a02fc76b80b71e46055404880bb0d4e18fc0ea83ab034e08940f28e1d01c614040c18119035a01240d7804f09ba045a024c0bb034e075404280bf1dae02dc7918091000215e403785610ab6023c0448257039208dc0818345009101be10580970ff61bfc03780991329082e027860508fe26420d6c1e5034e0fdc5d082ad0aba0ff40d64155817e024404281551dae0b340f281ef0b8e3f9a0f7c22503de38720aac15503eb021400a894082ab02fc04280b7002a07d470282cd03ca00f42e38f2e807b055401e80111cb507d600a8085016e02ec08a85990b2a447c2e28f2f02d33ca410589230a3504561d581e481b3022c2d740bf810a024405d83ab03ca036442480071b5e1674027859f017e364a06cc0bb075602140f28091034a02dc0428f27128203647028f21012202ec1d581e50a02146c8668f2f05d2192409140d98fde021405b80d9000e3c9c019870c81b336bc01986c481a3)) (q (ReplayFast.packedGroup 6 0x9602381008043023404780351941004e04180b880031b0c009800900420e8402785a1004a00841d0801300120004145833103a5009601083a1002600240ac81e5018600040378045002a381419881691d7900863208001015e009401082b50bbe040c1818073051a1bec17e82750d9d008632080250c1e00a40ac8013008a000403380210f6200c4050859d1de63c241288f0280630004022801302b200a4012803108f2019c010807d050a1ec42ce80151c163dac0bc8f5080cf00940ac86410c1e0114057809f0026000408f872f00ce094408640738c82000405781348063190406840258c8200942f980d108f2004c00481a3050a05640f2800100de05e401480130012154a014c001051600a40124013808a190400080af0d8600c4009860f013e0a2c0108073001636ea010c14d004206741168c3a80e7167402280af00bf002c6db4013815e004c057802d0a110116361805f005a01140578009015100a6059802880bf01cc000828b00be00a4059807380be01e4039807d06020004174804507421904361860f029e01fc43a8a570f0e168406d905120aa0f34829407f815e011480c8e29202e3b8c114901280fb0c0400080af0b820abc17e831502dd01e6022807905260a44075407980be1b0c1d08001015e04ac03e912b00fe00a463b820100f2086c1ad825f16ee041463e808d01ee04e203fc0af22561904664846701620cfc61d407d800204ac320807d0c1e01fc0b58525055e28c203fc5950efe04842f3407d80fe169c03e407f954e0a6a03ec00102561dfc1b4829a80f300a40c28aa7022901ce0ac80450742062c7cc80e1039d016e03f800280631b0c0b180af0259007e0bd8338800318f488f86c3003e01cc018800100b60da407986c3004b02bc022812d004a0c9202dc63d223e1b0c00f8073006200041b4807908b615142e380af008a016c03e808501de02ac10383cf1f12009410640ab87da085410085e8810b007c03e805d091501f602d863d223e1b0c00f80730062000416a8285010a0ba425283690a8a171c05780450c1e00a40c0814f0166043c101887d04020fb40d08207035630bc23c812d008a16843d880ab1c65016e00f804500b6053c2d0807d008a007c02d814f00ba187c31e911f0d8601cc018800105aa0a1404282e9094a0da42b980af009e00a40c0876b123a02cc101837908f204440dd87830ffa02ac724909b1c7502ae0dd87890e9a0324120407d808a007c07f405b8d86189c31e911f0b4e1a9c057804500b604a4012817480b71514103863d223e169c00f83cf00ba0872018c5c7019a0bcc37381030636016c36585e70cfe1c42000c6c3003e01cc31e911f008a0a6c0e183010b8200c4341871f0002183c01485df02fe053c03e8563011a02ac05e85a10f6102f636180450b423d240038dc480fb011403e860b01a101f62bd8680806318f488f86c3017a04cc0d583ed0c5631f2000c6c3003e0a6c2e0830100e6070c2a285c70c7a000429882070af60fb431585e503561ae405e80e90c7a447c02285af0292147c01840738c7a0d5c1ac80b7056213ec14d8000803f15142e3863d01a20464242801f062e01cc1a980e2803f0a7c09d863d026202fc0688485223e01142d780cb003e0fb4313837b00fa112417b83490225032e31e911f0276011414f85af026202fc06885c708ca038c233807d038605ac1f68671016a032c12a85650c3104ee31e911f0c1e04ea03fc19d00fd04ee05b817680ff05ac455816d02ba060408a807f0279047e2cf85a10d8641ca08cd16506420c72013c0b3004d045610d822d038504462cf902a820b0d3c0a540af807600b402280af01ff1b0c07540af802e00ea03dc5cb00f500fe01f803b01fe02ba058c2af0145012e2be842a8077012c0fe803a80a70abc06b404b83ba00ee08880b103ca00ec03784ff00a60414025403b807604540f54111827e04440a3404b80760e040f4804b03a204462fd805383d600ea025c1e900aa00ec0f8873f03d500ee02580b103ca014c01d80bb0172212400286bc820b172c31a807b06b20da41b08085051e047c09d82e905b61b5432d8479161d012e0258055817603ba029c04b027e051a025c03b027e02ec0258b0d00a6047404c8b7e809700ec05d80b9009600146bc404b80aa02ec05c80050176012c05280b9001a360a052cb0d00a604745bf4063808e154a025c0a5017602e409f800500c602646ac85cb0095026604c800280c7018c3ff40a5827e02ec00180b9030600147928dad0133011c082406b800a02e2031c0e5017204fc04585d1087e0c3422181b103e20bac0528c4707e225ec54f882b01c601f201dc175027e02c4442806307aa02c40f2813f1fba05d4037800300760dfc23c898d04220262031ced7044a38742e5813f1fba012e05881e50a02046439280630f821f1c0eb90b30ec2012c866811105d201ac44180b8827f063402f40018002077a09ec001181504ee000821680f7000403d40e18002038209ac0010a1d04ce0008144824f00040934131800209fa097c0010565047e0008308822f000409940538002014a08ac00110dd044e0009130821f000416f41058002079a081c001077d03d60008104803f000400f40f380020f22078c0010275039e000831081c7000413240d780021912068c0010b19) (q (ReplayFast.packedGroup 6 0x661ea802d002a021c00c801b892629ac03e4019801601541c983a70732460400c801b004200b400a804f0b3a36bc0038f26804300542ca812701ea00e41488191020e0cd43678267068e070c36980b503ee1e5200dc393074e0f5400c80b30262041c00d83f10211006e00a802d010e013c03e859d20063c9c24f8a6a803300042b78b0d0752000c04c8047023a2dfc66680a5104626e4452400b8036002c01680150702006403081ea803b0024006401b870203bc005801900c1005e000800d002a002402381c6801700340048381002a002c030851f017100560008023008e000400780150046009c03a801100aa000c00d8065008100560008023002a005c02a8925033620640128114802f0004011801700020e0400a88ad00460cf40598029055a3324018801d004a093c0cc802f022a22440c4859701461fdc0468021130a1c4a00ec001002a008c06b8cc902d606042c5801d067e028a017c30517720df2014c0010af615e401e402580020214011401b801e000c1c58040802b000401182af0029005e04a8cc9033a01340288002802b3324024400f8366003600a800d002e003c05d801b007600b43cc80ee803700ec01f80bb012e00b40778b0d0ade11e41ea82090fd9003e006801500760394069802d01de168400781a8802f003400a801701a6003401d8015002e039401680ef00020b9a00bc0bb000200ec016876701890056006804300750036000801b001a00947c6400d805e005c0168015001a011200fc5c908d6007a006c00d0456015200ac001005e005c016800d0052022c00a80d91fae003402a8017005a0cf40f2840109123004216800b009e3c842498da701ba0afc0a1878c802b00bc00b802900d2003402a833d006a002c00a803700b63cca01ac00d00aa005c2d58035001600546de805b1e7900d6000859d0116005c0068055147a011c8184029805e005c01a805700521674025405780ce005a029c047009d00d6017800d0016015200bc001001a015400d801701590036000801b001a02b402e8f9101160c341c4400d808e00b4091800d0b5a1e9c01a819b008e098403582b50696020201bcd6b067a36d2006c00d006e315c2ce80070097011c6dd4037805a02e40af81e51092001c6d340358f4e066c0cc85ad0ce6012c5178570805f006c7c7802d006e00d479b805300aa16b4003802e80a7015c01ac03500363e3c016803700a60d641b4836103360aac04481fe80a7006c7c7802d006e017c1ab8053012a0d2c6db800b0b5a015202fc01b1f1e00b401b804988ce07ec07c816a806b006c7c7802d006e017c02a85ad0b221e9c017803510c6066c0038f37136a0c14024406b856a0a44040405f867a406c059805f00363e3c016803704b208148148a3d0b5640b202ec01b005500be1868db68037167c00d800102c6008c009802f0087005c02a402f8002058c0968023002601742cf902f00d6010c2b78b0d005e0f5423c8209203501ae000877a808700040b1802300260fd40218055016615bc3be40438b3e010c1608057802a3cda021c59f00223a5200dc00102c6008c0de8013803601cc03c80430026167c0f2801b00aa388c01b80151e4e056c1748a57044e1e22009c01b00aa004405980128087006c2cf80550022004c0e5801b0382015200dc01b04960fac0f481e50036092c000863500ae01e42de83f50d2202cc1d4809b08f202e4037898d080a029a00dc0fb00361684027859f008600bc6d7815f00d5006e000807900f6168402786350512167c03f806f0b8e006c324807708f20ba406382850eb901fe076803680f714040f240778dc233c403b40798002058c0a3407380aa0044005806100250156000807f00aa008c08d405580aa009c02387ea80ab00b402a804702e901560398001008e210403d8055034a01e42ce904f0a363bb203cc07b008e015482a851b1ddd013603c804c80f7332405b80bf043101ce039807a80a313c402882c880ab01540238136810b0a4406b4073876a01cc041c0010b920f941078adb076615ec12381a7181a0f2a03fc00900aa00b4183407380aa01cc0168009060d01ce000807303ca008c03dc047039d01ce00080730046072c1f5804c80e73f7c08580451ef1015601d802d00aa00ec016817100e6167c01d802d0c7603ac08b807b0ee501ce00080d9012603aa030c00100e601fc030802301fa000403f806100460364039800100460c942cf858508a501860398061008a01fa030c07f00c201e4023822280c301fc19e806100f2011c06a406180fe01e4030804704d5018600080730076018403f8079093628f440883f70b3a011c6dd8de7221e171404583e91bd901fe03f807900020184039803b067a079406c8fd51fbe400c2808a3d0936118c7ff87d71262033c037407f80e636bc030833d1b8601fc6ef88ad056a00546c5407f9bc628f46e54061800201cc19e80611b5a37540008023008e00041374079800201fc01140618002018431f807903aa01fc44e40798002018431f8023013901860308079008e020a03fc11d00fd020e08e807d00ff067445b814d022a30ea03ec001038d01e6000803b004604940f28fd31c4201bc0c98eda80e702ec004802d002e0c1a033c02d008b011c091403780763f5201ac001006e008a018c00101be008a014c00102a5) (ReplayFast.packedGroup 4 0x3a0054009800f0016000c00a8009010e00b4000800d058e001403180e7008e35e414282a7009d00160068007000600540168001000a02e402c818e800f000c0168001058e00546d7800703e63c9a006c003002a00b402a800d0382000c00a8066801b00440018015005a005c037800d00a5005e001812f0001003e0138002801b00340058003002a00240438aaf10661e24280802d0002198421a82ef032e1adc35a824305f2192c4c6400b802e000a004c0030002002420f82c70b52007a004c055000600b400a8083039607aa001c00d00120054192801503a60304000c00d00060054015800100123e02000c001001a000c007800b00aa03bc059801501160a8c048801d024a384476581e51f0e1f743b2851a801f00340048003002a0c92001c00100160154001804700ca174c1f2820f15b601b403881568007011c00a800b00aa00b4027800306f60dfc1d38019001e000456586050922311c29f85c701e10066000802d002a0712007c00d002a00b41a8806e8007000c005805500320054016808707aa0fdc027807d0b3a0fc4801800f05123ffc00d806f223e0e345f3837c803714b4006400f801e00540198597099a010200cc00b00aa0f540168015010e00642cb801b0731)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34050 : (runProg 6 (evenMask 217) (s34050,get4 s34050 0) p34050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h13 h50 h66 h74 h77 h89 h98 h116 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34050 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3822,(R Z7620 u116 116),(R u65 Z28 65)⟩,⟨Z1142,Z5291,Z1142,Z1142⟩,⟨Z1989,Z6076,Z1989,Z1989⟩,⟨Z2819,(R Z6913 u74 74),Z2819,Z2819⟩⟩,⟨⟨Z341,Z4819,Z341,Z341⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5487,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2159,(R Z6272 u116 116),Z2159,Z2159⟩,⟨Z3044,Z7094,Z3044,Z3044⟩⟩,⟨⟨(R Z612 u74 74),Z5030,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1520 32),Z5693,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u13 Z2313 13),Z6586,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3250,(R Z7275 u74 74),Z3250,Z3250⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5156,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1765,Z5834,Z1765,Z1765⟩,⟨(R u112 Z2477 112),Z6765,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3517,Z7497,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3860,Z7665,Z161⟩,⟨Z1185,Z5330,Z1185,Z1185⟩,⟨Z2020,Z6122,Z2020,Z2020⟩,⟨(R Z2864 u54 54),Z6964,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z377,Z4878,Z377,Z377⟩,⟨(R Z1381 u25 25),Z5537,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2208,Z6376,Z2208,Z2208⟩,⟨Z3101,(R Z7146 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u13 Z681 13),Z5060,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R u96 Z1559 96),Z5723,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z6626,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7320,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1023,Z5185,Z1023,Z1023⟩,⟨Z1843,Z5863,Z1843,Z1843⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6803,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3579,Z7536,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3878,Z7778,(R Z244 u77 77)⟩,⟨Z1201,Z5369,Z1201,Z1201⟩,⟨(R u48 Z2047 48),Z6168,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7019,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z475,Z4920,Z475,Z475⟩,⟨Z1406,Z5566,Z1406,Z1406⟩,⟨Z2235,Z6420,Z2235,Z2235⟩,⟨Z3143,(R Z7179 u74 74),Z3143,Z3143⟩⟩,⟨⟨Z749,Z5083,Z749,Z749⟩,⟨(R u96 Z1601 96),Z5749,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),(R Z6670 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,Z7362,Z3394,Z3394⟩⟩,⟨⟨Z1076,Z5224,Z1076,Z1076⟩,⟨Z1901,Z5966,Z1901,Z1901⟩,⟨Z2647,Z6849,Z2647,Z2647⟩,⟨Z3661,(R Z7556 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4751,(R Z7807 u116 116),(R Z295 u66 66)⟩,⟨(R u96 Z1244 96),Z5402,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6224 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2999,Z7060,Z2999,Z2999⟩⟩,⟨⟨Z545,Z4960,Z545,Z545⟩,⟨(R u96 Z1452 96),Z5624,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z6468,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u118 Z3189 118),(R Z7225 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5116,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z5810,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),(R Z6725 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3446,Z7381,Z3446,Z3446⟩⟩,⟨⟨(R Z1117 u54 54),Z5256,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u118 Z1953 118),Z6024,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2776 118),(R Z6871 u116 116),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3708,Z7601,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3828,Z7630,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1161,Z5299,Z1161,Z1161⟩,⟨Z2004,Z6090,Z2004,Z2004⟩,⟨Z2823,Z6924,Z2823,Z2823⟩⟩,⟨⟨(R Z348 u67 67),Z4825,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1329 u25 25),Z5505,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2168,Z6284,Z2168,Z2168⟩,⟨Z3048,Z7100,Z3048,Z3048⟩⟩,⟨⟨(R u13 Z621 13),Z5036,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1531 32),Z5698,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2327,Z6594,Z2327,Z2327⟩,⟨Z3258,(R (R Z7282 u74 74) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5167,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5841,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z6772,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3524,Z7503,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z187,Z3864,(R Z7674 u116 116),Z187⟩,⟨Z1189,Z5335,Z1189,Z1189⟩,⟨Z2024,Z6138,Z2024,Z2024⟩,⟨(R u118 Z2870 118),Z6973,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z383,Z4897,Z383,Z383⟩,⟨(R u89 Z1390 89),Z5543,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2219,Z6388,Z2219,Z2219⟩,⟨Z3108,(R Z7152 u116 116),Z3108,Z3108⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5064,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨Z1572,Z5728,Z1572,Z1572⟩,⟨(R u48 Z2359 48),Z6640,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,Z7328,Z3331,Z3331⟩⟩,⟨⟨(R Z1037 u116 116),Z5192,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u98 Z1848 98),Z5867,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2615 113),Z6809,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3616,(R Z7540 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z263,Z3882,(R Z7783 u116 116),Z263⟩,⟨(R u32 Z1210 32),Z5374,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),(R Z6182 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,Z7031,Z2959,Z2959⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4927,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5572,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2239,(R Z6428 u116 116),Z2239,Z2239⟩,⟨Z3152,(R Z7186 u74 74),Z3152,Z3152⟩⟩,⟨⟨(R Z772 u77 77),Z5096,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1605 96),Z5765,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,Z6694,Z2401,Z2401⟩,⟨Z3412,Z7367,Z3412,Z3412⟩⟩,⟨⟨Z1083,Z5230,Z1083,Z1083⟩,⟨Z1911,Z5982,Z1911,Z1911⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6856,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3668,Z7564,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z300,Z4760,Z7817,Z300⟩,⟨(R u89 Z1283 89),Z5408,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2115,Z6238,Z2115,Z2115⟩,⟨Z3018,Z7065,Z3018,Z3018⟩⟩,⟨⟨Z557,Z4973,Z557,Z557⟩,⟨Z1466,Z5649,Z1466,Z1466⟩,⟨(R u112 Z2279 112),Z6482,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u118 Z3202 118),(R Z7257 u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5136,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z5817,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),Z6735,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3455,(R Z7386 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z1122,Z5261,Z1122,Z1122⟩,⟨(R u118 Z1958 118),(R Z6034 u74 74),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6880,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3716,Z7605,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3832,(R Z7654 u116 116),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1169,Z5304,Z1169,Z1169⟩,⟨Z2010,(R Z6102 u74 74),Z2010,Z2010⟩,⟨Z2832,Z6946,Z2832,Z2832⟩⟩,⟨⟨Z353,Z4854,Z353,Z353⟩,⟨(R u89 Z1338 89),Z5514,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2185 u74 74),Z6292,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3052,Z7106,Z3052,Z3052⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z5045,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u32 Z1535 32),Z5704,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2335,(R Z6606 u116 116),Z2335,Z2335⟩,⟨Z3262,Z7311,Z3262,Z3262⟩⟩,⟨⟨Z993,Z5173,Z993,Z993⟩,⟨Z1808,Z5854,Z1808,Z1808⟩,⟨(R u112 Z2485 112),Z6777,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3533,Z7508,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3870,Z7682,(R (R Z191 u66 66) u67 67)⟩,⟨Z1193,Z5339,Z1193,Z1193⟩,⟨Z2028,(R Z6146 u116 116),Z2028,Z2028⟩,⟨(R u113 Z2924 113),(R Z7003 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z403,Z4904,Z403,Z403⟩,⟨(R u89 Z1398 89),Z5550,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2227,Z6396,Z2227,Z2227⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7160 u116 116),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z5068,Z724,Z724⟩,⟨(R u32 Z1577 32),Z5738,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z6650,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,Z7334,Z3339,Z3339⟩⟩,⟨⟨(R Z1041 u116 116),Z5202,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u98 Z1859 98),Z5872,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u50 Z2639 50),Z6814,(R u50 Z2639 50),(R u50 Z2639 50)⟩,⟨Z3620,Z7545,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z276,Z3886,Z7791,Z276⟩,⟨(R u32 Z1221 32),Z5389,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),(R Z6198 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,(R Z7040 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z519,Z4932,Z519,Z519⟩,⟨(R u32 Z1431 32),Z5576,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),Z6440,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3156,(R (R Z7209 u74 74) u116 116),Z3156,Z3156⟩⟩,⟨⟨Z777,Z5103,Z777,Z777⟩,⟨(R u32 Z1629 32),Z5777,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z6704,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3432,(R Z7371 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z1091 u81 81),Z5242,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1922 u97 97),Z6002,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2720 113),Z6861,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3677,Z7570,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z309,Z4773,Z7831,Z309⟩,⟨(R u89 Z1290 89),Z5412,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R Z2131 u97 97),Z6246,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3030,Z7083,Z3030,Z3030⟩⟩,⟨⟨(R Z563 u67 67),Z4995,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u89 Z1497 89),Z5661,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2286 112),Z6490,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3224,(R Z7265 u74 74),Z3224,Z3224⟩⟩,⟨⟨Z936,Z5141,Z936,Z936⟩,⟨(R u96 Z1656 96),Z5826,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R Z6742 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3462,Z7395,Z3462,Z3462⟩⟩,⟨⟨(R u118 Z1128 118),Z5266,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6046,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2795,Z6885,Z2795,Z2795⟩,⟨Z3759,Z7610,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3855,Z7659,Z141⟩,⟨Z1178,Z5309,Z1178,Z1178⟩,⟨Z2016,Z6114,Z2016,Z2016⟩,⟨Z2837,Z6955,Z2837,Z2837⟩⟩,⟨⟨Z360,Z4866,Z360,Z360⟩,⟨Z1351,Z5526,Z1351,Z1351⟩,⟨Z2202,Z6366,Z2202,Z2202⟩,⟨Z3077,Z7138,Z3077,Z3077⟩⟩,⟨⟨(R u13 Z676 13),Z5055,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1549 96),Z5714,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2344 u77 77),Z6618,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7316,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1016,Z5181,Z1016,Z1016⟩,⟨(R (R Z1817 u67 67) u97 97),Z5859,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2515 113),Z6798,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,Z7531,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3874,Z7773,(R u65 Z227 65)⟩,⟨Z1197,Z5361,Z1197,Z1197⟩,⟨(R u48 Z2038 48),Z6158,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2933 113),Z7012,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4910,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1402 89),Z5562,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2231,Z6404,Z2231,Z2231⟩,⟨Z3135,Z7170,Z3135,Z3135⟩⟩,⟨⟨(R u13 Z739 13),Z5072,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u32 Z1581 32),Z5744,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R Z6662 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3376,Z7339,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5217,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5956,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2643 50),Z6825,(R u50 Z2643 50),(R u50 Z2643 50)⟩,⟨Z3654,Z7550,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z283,Z4743,(R Z7797 u116 116),Z283⟩,⟨(R u96 Z1236 96),Z5394,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),(R Z6208 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2994 u114 114),Z7054,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z531,Z4940,Z531,Z531⟩,⟨(R u96 Z1445 96),Z5583,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z6448,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3180 u54 54),(R Z7219 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5111,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z5782,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z6718,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3437,Z7376,Z3437,Z3437⟩⟩,⟨⟨Z1096,Z5251,Z1096,Z1096⟩,⟨(R Z1946 u34 34),Z6016,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u118 Z2769 118),Z6866,(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3703,Z7575,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z328,Z4779,(R Z7841 u116 116),Z328⟩,⟨(R u89 Z1299 89),Z5452,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2136,Z6262,Z2136,Z2136⟩,⟨Z3035,(R Z7089 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z588,Z5000,Z588,Z588⟩,⟨Z1507,Z5685,Z1507,Z1507⟩,⟨(R u13 Z2308 13),Z6574,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3235,(R Z7270 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z967,Z5146,Z967,Z967⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5830,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2473 112),(R Z6751 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3488,Z7492,Z3488,Z3488⟩⟩,⟨⟨(R u118 Z1137 118),Z5286,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1978,Z6054,Z1978,Z1978⟩,⟨(R (R Z2809 u51 51) u53 53),Z6892,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3763,Z7615,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3823,(R Z7621 u116 116),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1148,Z5292,Z1148,Z1148⟩,⟨Z1990,(R Z6080 u116 116),Z1990,Z1990⟩,⟨Z2820,(R Z6915 u74 74),Z2820,Z2820⟩⟩,⟨⟨Z342,Z4820,Z342,Z342⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5488,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R Z2162 u34 34),Z6278,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3045,Z7095,Z3045,Z3045⟩⟩,⟨⟨(R Z614 u74 74),Z5032,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1521 32),Z5694,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u13 Z2314 13),Z6588,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3251,(R (R Z7279 u74 74) u116 116),Z3251,Z3251⟩⟩,⟨⟨(R Z984 u81 81),Z5160,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1770,Z5836,Z1770,Z1770⟩,⟨(R u112 Z2478 112),Z6766,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3519,Z7498,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z184,Z3861,Z7666,Z184⟩,⟨Z1186,Z5332,Z1186,Z1186⟩,⟨Z2021,Z6124,Z2021,Z2021⟩,⟨Z2865,(R Z6965 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z378,Z4882,Z378,Z378⟩,⟨Z1385,Z5538,Z1385,Z1385⟩,⟨Z2209,(R Z6378 u116 116),Z2209,Z2209⟩,⟨(R Z3103 u116 116),Z7148,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z690,Z5061,Z690,Z690⟩,⟨(R u96 Z1560 96),Z5724,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),Z6628,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7323,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1027,Z5186,Z1027,Z1027⟩,⟨(R Z1844 u34 34),Z5864,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2612 113),Z6804,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3613,Z7537,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z247,Z3879,Z7779,Z247⟩,⟨(R u32 Z1203 32),Z5370,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),(R Z6172 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z7020,Z2946,Z2946⟩⟩,⟨⟨Z478,Z4921,Z478,Z478⟩,⟨Z1411,Z5569,Z1411,Z1411⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,⟨Z3146,(R Z7180 u74 74),Z3146,Z3146⟩⟩,⟨⟨Z767,Z5087,Z767,Z767⟩,⟨(R u96 Z1602 96),Z5750,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),(R Z6672 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3395,Z7363,Z3395,Z3395⟩⟩,⟨⟨Z1077,Z5227,Z1077,Z1077⟩,⟨Z1905,Z5968,Z1905,Z1905⟩,⟨Z2648,(R Z6850 u116 116),Z2648,Z2648⟩,⟨Z3663,Z7561,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4753,Z7812,(R Z296 u66 66)⟩,⟨(R u96 Z1245 96),Z5404,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6228 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3005,Z7061,Z3005,Z3005⟩⟩,⟨⟨Z548,Z4967,Z548,Z548⟩,⟨(R u96 Z1456 96),Z5628,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),(R Z6470 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3191,(R Z7229 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z883,Z5122,Z883,Z883⟩,⟨(R u96 Z1649 96),Z5813,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),Z6728,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3447,Z7382,Z3447,Z3447⟩⟩,⟨⟨(R Z1119 u54 54),Z5257,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u98 Z1955 98),Z6028,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 Z2780 118),(R Z6872 u116 116),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3710,Z7602,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3829,Z7631,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1163,Z5301,Z1163,Z1163⟩,⟨Z2006,Z6092,Z2006,Z2006⟩,⟨Z2827,(R Z6926 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R Z349 u67 67),Z4842,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1330 u25 25),Z5507,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u98 Z2170 98),Z6286,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3049,(R Z7101 u116 116),Z3049,Z3049⟩⟩,⟨⟨(R u13 Z622 13),Z5041,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1532 32),Z5699,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,Z6596,Z2329,Z2329⟩,⟨Z3259,(R Z7288 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z989,Z5170,Z989,Z989⟩,⟨Z1796,Z5842,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R Z6773 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3525,Z7504,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3866,(R Z7675 u116 116),(R (R Z188 u66 66) u67 67)⟩,⟨Z1190,Z5336,Z1190,Z1190⟩,⟨Z2025,Z6140,Z2025,Z2025⟩,⟨(R u118 Z2882 118),(R Z6976 u116 116),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z385,Z4900,Z385,Z385⟩,⟨Z1394,Z5545,Z1394,Z1394⟩,⟨Z2223,Z6390,Z2223,Z2223⟩,⟨Z3109,Z7154,Z3109,Z3109⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5065,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1573 32),Z5730,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),Z6642,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,Z7329,Z3333,Z3333⟩⟩,⟨⟨(R Z1038 u116 116),Z5193,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1851,Z5868,Z1851,Z1851⟩,⟨(R u113 Z2616 113),Z6810,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3617,Z7542,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3883,(R Z7784 u116 116),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z5378,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),(R Z6184 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2963 50),Z7032,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z512,Z4929,Z512,Z512⟩,⟨(R u32 Z1425 32),Z5573,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,Z6434,Z2240,Z2240⟩,⟨Z3153,(R Z7202 u74 74),Z3153,Z3153⟩⟩,⟨⟨(R Z773 u77 77),Z5097,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1606 96),Z5767,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),Z6696,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3415,Z7368,Z3415,Z3415⟩⟩,⟨⟨Z1088,Z5231,Z1088,Z1088⟩,⟨(R Z1918 u97 97),Z5994,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6857 u116 116),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3670,Z7565,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4761,(R Z7819 u116 116),(R u3 Z305 3)⟩,⟨(R u89 Z1284 89),Z5409,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2116,Z6240,Z2116,Z2116⟩,⟨(R (R Z3021 u51 51) u57 57),Z7066,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z559 u67 67),Z4975,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u13 Z1474 13),Z5652,(R u13 Z1474 13),(R u13 Z1474 13)⟩,⟨(R u112 Z2280 112),Z6484,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3207,(R Z7258 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5137,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z5823,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),Z6736,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3456,(R Z7387 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u118 Z1125 118),Z5263,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1960 118),(R Z6036 u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6881,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3719,(R Z7606 u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3852,Z7656,(R u3 (R u1 Z102 1) 3)⟩,⟨Z1173,Z5305,Z1173,Z1173⟩,⟨Z2013,(R Z6104 u74 74),Z2013,Z2013⟩,⟨Z2834,Z6950,Z2834,Z2834⟩⟩,⟨⟨Z354,Z4860,Z354,Z354⟩,⟨(R u89 Z1340 89),Z5520,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨Z3054,Z7111,Z3054,Z3054⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z5046,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1546 96),Z5706,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,(R Z6608 u116 116),Z2338,Z2338⟩,⟨Z3264,Z7312,Z3264,Z3264⟩⟩,⟨⟨Z999,Z5177,Z999,Z999⟩,⟨(R (R Z1813 u67 67) u97 97),Z5855,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2487 112),Z6793,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3538,Z7509,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3871,Z7769,(R Z193 u66 66)⟩,⟨Z1194,Z5356,Z1194,Z1194⟩,⟨Z2029,(R Z6148 u116 116),Z2029,Z2029⟩,⟨(R u113 Z2927 113),Z7006,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z404,Z4906,Z404,Z404⟩,⟨(R u89 Z1399 89),Z5559,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2228,Z6398,Z2228,Z2228⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7161 u116 116),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z735 13),Z5069,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u32 Z1578 32),Z5741,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z6652,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3341,Z7335,Z3341,Z3341⟩⟩,⟨⟨Z1042,Z5206,Z1042,Z1042⟩,⟨(R Z1869 u116 116),Z5899,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u50 Z2640 50),Z6815,(R u50 Z2640 50),(R u50 Z2640 50)⟩,⟨Z3644,(R Z7546 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z277,Z4734,Z7794,Z277⟩,⟨(R u96 Z1229 96),Z5390,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),(R Z6200 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,(R Z7041 u74 74),Z2988,Z2988⟩⟩,⟨⟨(R u3 Z520 3),Z4933,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1432 32),Z5579,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z6442,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3157,(R Z7211 u74 74),Z3157,Z3157⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5107,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z5779,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),Z6706,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3433,Z7373,Z3433,Z3433⟩⟩,⟨⟨(R Z1093 u81 81),Z5247,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1923 u97 97),(R Z6006 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2724 113),Z6862,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3697,Z7571,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z310,Z4776,(R Z7837 u116 116),Z310⟩,⟨(R u89 Z1292 89),Z5414,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R Z2133 u97 97),Z6248,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3032,Z7086,Z3032,Z3032⟩⟩,⟨⟨(R Z564 u67 67),Z4996,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u89 Z1499 89),Z5671,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2287 112),Z6492,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3225,(R (R Z7266 u74 74) u116 116),Z3225,Z3225⟩⟩,⟨⟨Z941,Z5143,Z941,Z941⟩,⟨(R u96 Z1657 96),Z5827,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2465 48),Z6744,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3463,Z7396,Z3463,Z3463⟩⟩,⟨⟨(R u118 Z1130 118),Z5267,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u98 Z1968 98),Z6048,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2796,Z6887,Z2796,Z2796⟩,⟨Z3760,Z7611,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3856,(R Z7661 u116 116),Z158⟩,⟨Z1180,Z5312,Z1180,Z1180⟩,⟨Z2017,Z6116,Z2017,Z2017⟩,⟨Z2838,Z6957,Z2838,Z2838⟩⟩,⟨⟨Z366,Z4867,Z366,Z366⟩,⟨(R Z1359 u74 74),Z5529,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2203,Z6367,Z2203,Z2203⟩,⟨Z3078,(R Z7139 u116 116),Z3078,Z3078⟩⟩,⟨⟨(R u13 Z677 13),Z5056,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1556 96),Z5715,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2345 u77 77),Z6620,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7317,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1017,Z5182,Z1017,Z1017⟩,⟨Z1818,Z5860,Z1818,Z1818⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6799,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3572,Z7532,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3875,Z7774,(R u65 Z232 65)⟩,⟨Z1198,Z5362,Z1198,Z1198⟩,⟨(R u48 Z2039 48),Z6160,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7013,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4913,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1403,Z5563,Z1403,Z1403⟩,⟨Z2232,Z6414,Z2232,Z2232⟩,⟨Z3138,Z7171,Z3138,Z3138⟩⟩,⟨⟨(R u13 Z740 13),Z5073,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u32 Z1582 32),Z5745,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R Z6664 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3378,Z7340,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5220,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5958,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2644 50),Z6826,(R u50 Z2644 50),(R u50 Z2644 50)⟩,⟨Z3656,Z7551,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z289,Z4744,Z7800,Z289⟩,⟨(R u96 Z1238 96),Z5395,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,(R (R Z6212 u74 74) u116 116),Z2083,Z2083⟩,⟨(R Z2996 u114 114),Z7055,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z541,Z4946,Z541,Z541⟩,⟨(R u96 Z1446 96),Z5585,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z6458,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,(R Z7220 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5112,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z5785,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),Z6722,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3439,(R Z7377 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z1100,Z5253,Z1100,Z1100⟩,⟨(R Z1948 u54 54),Z6018,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2770 118),Z6867,(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3704,Z7597,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z329,Z4799,(R Z7842 u116 116),Z329⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5459,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2140,Z6266,Z2140,Z2140⟩,⟨Z3041,Z7091,Z3041,Z3041⟩⟩,⟨⟨Z590,Z5001,Z590,Z590⟩,⟨(R u89 Z1510 89),Z5686,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u13 Z2310 13),Z6576,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3236,(R Z7271 u74 74),Z3236,Z3236⟩⟩,⟨⟨Z969,Z5147,Z969,Z969⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5831,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2474 112),(R Z6757 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3500,Z7493,Z3500,Z3500⟩⟩,⟨⟨(R u118 Z1139 118),Z5287,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1980,Z6056,Z1980,Z1980⟩,⟨(R (R Z2810 u51 51) u53 53),Z6893,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3764,Z7616,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3824,(R Z7622 u116 116),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1152,Z5293,Z1152,Z1152⟩,⟨Z1993,Z6086,Z1993,Z1993⟩,⟨Z2821,Z6919,Z2821,Z2821⟩⟩,⟨⟨Z346,Z4821,Z346,Z346⟩,⟨Z1307,Z5497,Z1307,Z1307⟩,⟨(R u98 Z2164 98),Z6280,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3046,Z7098,Z3046,Z3046⟩⟩,⟨⟨Z616,Z5034,Z616,Z616⟩,⟨(R u32 Z1522 32),Z5695,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u13 Z2315 13),Z6590,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3252,(R (R Z7280 u74 74) u116 116),Z3252,Z3252⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5164,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u3 Z1772 3),Z5837,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2479 112),Z6770,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3521,Z7499,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z185,Z3862,(R Z7667 u116 116),Z185⟩,⟨Z1187,Z5333,Z1187,Z1187⟩,⟨Z2022,Z6134,Z2022,Z2022⟩,⟨(R Z2866 u54 54),Z6968,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z379,Z4888,Z379,Z379⟩,⟨(R u89 Z1388 89),Z5540,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2214,(R Z6380 u116 116),Z2214,Z2214⟩,⟨(R Z3104 u116 116),Z7149,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z697,Z5062,Z697,Z697⟩,⟨(R u96 Z1561 96),Z5726,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R Z6630 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,Z7325,Z3326,Z3326⟩⟩,⟨⟨Z1029,Z5189,Z1029,Z1029⟩,⟨(R u98 Z1845 98),Z5865,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2613 113),Z6805,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3614,Z7538,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z261,Z3880,Z7780,Z261⟩,⟨(R u32 Z1206 32),Z5371,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),(R Z6178 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u50 Z2957 50),(R Z7023 u116 116),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4923,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1418 32),Z5570,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2237,Z6424,Z2237,Z2237⟩,⟨Z3147,(R Z7181 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z768,Z5088,Z768,Z768⟩,⟨(R u96 Z1603 96),Z5751,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z6690,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3397,(R Z7364 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z1078,Z5228,Z1078,Z1078⟩,⟨Z1906,Z5974,Z1906,Z1906⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6853,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3665,Z7562,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4754,Z7815,(R Z298 u66 66)⟩,⟨(R u96 Z1247 96),Z5406,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,(R Z6230 u74 74),Z2110,Z2110⟩,⟨Z3006,(R Z7062 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z551,Z4971,Z551,Z551⟩,⟨(R u96 Z1457 96),Z5631,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R Z6472 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3192 118),(R Z7231 u74 74),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5127,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1650 96),Z5815,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),Z6732,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3449,(R Z7384 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R Z1120 u54 54),Z5259,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6030,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6873 u116 116),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3713,Z7603,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3830,Z7652,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1164,Z5302,Z1164,Z1164⟩,⟨Z2007,Z6098,Z2007,Z2007⟩,⟨Z2828,Z6928,Z2828,Z2828⟩⟩,⟨⟨(R Z351 u67 67),Z4847,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1335 89),Z5508,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u98 Z2176 98),Z6288,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3050,Z7103,Z3050,Z3050⟩⟩,⟨⟨(R u13 Z628 13),Z5042,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1533 32),Z5700,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,Z6600,Z2332,Z2332⟩,⟨Z3260,Z7307,Z3260,Z3260⟩⟩,⟨⟨Z990,Z5171,Z990,Z990⟩,⟨Z1797,Z5849,Z1797,Z1797⟩,⟨(R u112 Z2483 112),Z6775,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3528,Z7505,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3868,(R Z7676 u116 116),(R (R Z189 u66 66) u67 67)⟩,⟨Z1191,Z5337,Z1191,Z1191⟩,⟨Z2026,Z6142,Z2026,Z2026⟩,⟨(R Z2891 u116 116),Z7001,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z386,Z4902,Z386,Z386⟩,⟨Z1395,Z5547,Z1395,Z1395⟩,⟨Z2224,Z6392,Z2224,Z2224⟩,⟨Z3115,Z7155,Z3115,Z3115⟩⟩,⟨⟨(R Z721 u77 77),Z5066,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1575 32),Z5731,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z6644,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,Z7330,Z3335,Z3335⟩⟩,⟨⟨(R Z1039 u116 116),Z5196,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1853,Z5870,Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6811,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3618,Z7543,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3884,(R Z7785 u116 116),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z5379,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),(R Z6186 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2978,Z7035,Z2978,Z2978⟩⟩,⟨⟨(R u3 Z517 3),Z4930,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1426 32),Z5574,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2241,Z6436,Z2241,Z2241⟩,⟨Z3154,(R Z7206 u74 74),Z3154,Z3154⟩⟩,⟨⟨(R Z774 u77 77),Z5100,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1607 96),Z5768,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),Z6700,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3418,Z7369,Z3418,Z3418⟩⟩,⟨⟨(R Z1089 u81 81),Z5234,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1919 u97 97),Z5998,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2718 113),Z6859,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3672,Z7566,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4763,(R Z7820 u116 116),(R u3 Z306 3)⟩,⟨(R u89 Z1286 89),Z5410,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2121,Z6242,Z2121,Z2121⟩,⟨(R (R Z3023 u51 51) u57 57),Z7067,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4992,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u13 Z1476 13),Z5657,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u112 Z2281 112),Z6486,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,(R (R Z7259 u74 74) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5138,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z5824,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),Z6739,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3458,Z7392,Z3458,Z3458⟩⟩,⟨⟨Z1126,Z5264,Z1126,Z1126⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6038,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6882,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3756,Z7608,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3853,Z7657,(R u3 (R u1 Z103 1) 3)⟩,⟨Z1175,Z5306,Z1175,Z1175⟩,⟨Z2014,Z6106,Z2014,Z2014⟩,⟨Z2835,Z6952,Z2835,Z2835⟩⟩,⟨⟨Z356,Z4862,Z356,Z356⟩,⟨(R u89 Z1342 89),Z5524,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2193,Z6352,Z2193,Z2193⟩,⟨Z3074,(R Z7112 u116 116),Z3074,Z3074⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z5050,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1547 96),Z5707,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2342,Z6614,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7313,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1005,Z5178,Z1005,Z1005⟩,⟨(R (R Z1814 u67 67) u97 97),Z5856,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2511 113),Z6794,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3540,Z7510,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3872,(R Z7770 u116 116),(R u65 Z221 65)⟩,⟨Z1195,Z5357,Z1195,Z1195⟩,⟨(R u48 Z2032 48),Z6154,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7007,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z405,Z4907,Z405,Z405⟩,⟨(R u89 Z1400 89),Z5560,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2229,Z6400,Z2229,Z2229⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7162 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z737 13),Z5070,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u32 Z1579 32),Z5742,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R Z6658 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3372,Z7336,Z3372,Z3372⟩⟩,⟨⟨Z1044,Z5208,Z1044,Z1044⟩,⟨Z1871,(R Z5930 u116 116),Z1871,Z1871⟩,⟨(R u50 Z2641 50),Z6821,(R u50 Z2641 50),(R u50 Z2641 50)⟩,⟨Z3645,Z7548,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z281,Z4737,Z7795,Z281⟩,⟨(R u96 Z1232 96),Z5391,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),(R Z6202 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2991,(R Z7045 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z522,Z4935,Z522,Z522⟩,⟨(R u96 Z1440 96),Z5580,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z6444,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R Z7213 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5108,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z5780,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),Z6708,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3434,Z7374,Z3434,Z3434⟩⟩,⟨⟨(R Z1094 u81 81),Z5248,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1924,(R Z6008 u116 116),Z1924,Z1924⟩,⟨(R u113 Z2725 113),(R Z6863 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3699,(R Z7572 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4777,(R Z7839 u116 116),(R u3 Z317 3)⟩,⟨(R u89 Z1293 89),Z5416,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2134 u97 97),Z6258,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3033,Z7087,Z3033,Z3033⟩⟩,⟨⟨Z565,Z4998,Z565,Z565⟩,⟨(R u89 Z1503 89),Z5680,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2295,Z6570,Z2295,Z2295⟩,⟨Z3226,(R Z7268 u74 74),Z3226,Z3226⟩⟩,⟨⟨(R u3 Z942 3),Z5144,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1658 96),Z5828,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z6745,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3465,Z7397,Z3465,Z3465⟩⟩,⟨⟨(R u118 Z1131 118),Z5280,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6050,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2797,Z6888,Z2797,Z2797⟩,⟨Z3761,(R Z7612 u116 116),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3858,Z7663,Z159⟩,⟨Z1181,Z5322,Z1181,Z1181⟩,⟨Z2018,Z6118,Z2018,Z2018⟩,⟨Z2839,Z6962,Z2839,Z2839⟩⟩,⟨⟨Z374,Z4876,Z374,Z374⟩,⟨Z1360,Z5531,Z1360,Z1360⟩,⟨Z2204,Z6368,Z2204,Z2204⟩,⟨Z3081,Z7142,Z3081,Z3081⟩⟩,⟨⟨(R u13 Z678 13),Z5058,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1557 96),Z5716,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2346 u77 77),Z6622,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7318,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1018,Z5183,Z1018,Z1018⟩,⟨Z1828,Z5861,Z1828,Z1828⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z6800 u116 116),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3575,(R Z7533 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3876,Z7775,(R u65 Z233 65)⟩,⟨Z1199,Z5363,Z1199,Z1199⟩,⟨(R u48 Z2044 48),Z6162,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),Z7014,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z471,Z4915,Z471,Z471⟩,⟨Z1404,Z5564,Z1404,Z1404⟩,⟨Z2233,Z6416,Z2233,Z2233⟩,⟨Z3139,(R Z7175 u74 74),Z3139,Z3139⟩⟩,⟨⟨Z741,Z5080,Z741,Z741⟩,⟨(R u96 Z1599 96),Z5746,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R Z6666 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3380,Z7341,Z3380,Z3380⟩⟩,⟨⟨Z1070,Z5221,Z1070,Z1070⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5962 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2645,Z6827,Z2645,Z2645⟩,⟨Z3658,(R Z7553 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z293,Z4745,(R Z7804 u116 116),Z293⟩,⟨(R u96 Z1241 96),Z5396,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6218 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2997 u114 114),Z7056,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z542,Z4950,Z542,Z542⟩,⟨(R u96 Z1450 96),Z5586,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z6460,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3182 u54 54),(R (R Z7221 u74 74) u116 116),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5113,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z5787,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),Z6723,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3441,Z7379,Z3441,Z3441⟩⟩,⟨⟨Z1101,Z5254,Z1101,Z1101⟩,⟨(R (R Z1950 u34 34) u54 54),Z6019,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 Z2774 118),Z6868,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3706,Z7598,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z330,Z4808,Z330,Z330⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5483,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2143,Z6268,Z2143,Z2143⟩,⟨Z3042,Z7092,Z3042,Z3042⟩⟩,⟨⟨Z591,Z5007,Z591,Z591⟩,⟨(R Z1516 u77 77),Z5687,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u13 Z2311 13),(R Z6578 u116 116),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3248,(R (R Z7272 u74 74) u116 116),Z3248,Z3248⟩⟩,⟨⟨Z971,Z5151,Z971,Z971⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5832,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2475 112),(R (R Z6758 u74 74) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3505,Z7494,Z3505,Z3505⟩⟩,⟨⟨(R u118 Z1140 118),Z5288,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1984,Z6066,Z1984,Z1984⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6895 u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3820,Z7617,Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3827,Z7627,(R u3 (R u1 Z90 1) 3)⟩,⟨Z1160,Z5298,Z1160,Z1160⟩,⟨Z1996,Z6088,Z1996,Z1996⟩,⟨Z2822,Z6923,Z2822,Z2822⟩⟩,⟨⟨(R Z347 u67 67),Z4822,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1327,Z5502,Z1327,Z1327⟩,⟨(R u98 Z2167 98),Z6282,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3047,Z7099,Z3047,Z3047⟩⟩,⟨⟨(R Z617 u74 74),Z5035,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1523 32),Z5697,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2326,Z6592,Z2326,Z2326⟩,⟨Z3257,(R (R Z7281 u74 74) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5166,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u3 Z1783 3),Z5840,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2480 112),Z6771,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3522,Z7500,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z186,Z3863,Z7670,Z186⟩,⟨Z1188,Z5334,Z1188,Z1188⟩,⟨Z2023,Z6136,Z2023,Z2023⟩,⟨(R u118 Z2869 118),Z6969,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z380,Z4892,Z380,Z380⟩,⟨(R u89 Z1389 89),Z5541,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2217,Z6386,Z2217,Z2217⟩,⟨Z3105,Z7150,Z3105,Z3105⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5063,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨Z1570,Z5727,Z1570,Z1570⟩,⟨(R u48 Z2352 48),(R Z6632 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R Z7326 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z1036,Z5191,Z1036,Z1036⟩,⟨(R u98 Z1846 98),Z5866,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2614 113),Z6806,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3615,Z7539,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z262,Z3881,Z7781,Z262⟩,⟨(R u32 Z1209 32),Z5372,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),(R Z6180 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,(R Z7024 u116 116),Z2958,Z2958⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4926,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5571,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2238,(R Z6426 u116 116),Z2238,Z2238⟩,⟨Z3151,(R Z7184 u74 74),Z3151,Z3151⟩⟩,⟨⟨(R Z771 u77 77),Z5091,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1604 96),Z5764,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z6692,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3399,Z7366,Z3399,Z3399⟩⟩,⟨⟨Z1082,Z5229,Z1082,Z1082⟩,⟨Z1907,Z5978,Z1907,Z1907⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6855,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3666,Z7563,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4757,Z7816,(R Z299 u66 66)⟩,⟨(R u89 Z1281 89),Z5407,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2113,(R Z6232 u74 74),Z2113,Z2113⟩,⟨Z3009,Z7064,Z3009,Z3009⟩⟩,⟨⟨Z554,Z4972,Z554,Z554⟩,⟨(R u96 Z1458 96),Z5642,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),Z6480,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u118 Z3193 118),(R (R Z7232 u74 74) u116 116),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z920,Z5132,Z920,Z920⟩,⟨(R u96 Z1651 96),Z5816,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),Z6734,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3452,(R Z7385 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z1121 u54 54),Z5260,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u98 Z1957 98),Z6032,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6878,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3715,Z7604,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3831,Z7653,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1167,Z5303,Z1167,Z1167⟩,⟨Z2009,Z6100,Z2009,Z2009⟩,⟨Z2829,Z6930,Z2829,Z2829⟩⟩,⟨⟨(R Z352 u67 67),Z4851,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1337 89),Z5513,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u98 Z2179 98),Z6290,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3051,Z7104,Z3051,Z3051⟩⟩,⟨⟨(R u13 Z634 13),Z5043,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1534 32),Z5701,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,Z6604,Z2333,Z2333⟩,⟨Z3261,Z7308,Z3261,Z3261⟩⟩,⟨⟨Z992,Z5172,Z992,Z992⟩,⟨Z1799,Z5852,Z1799,Z1799⟩,⟨(R u112 Z2484 112),Z6776,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3531,(R Z7506 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3869,(R Z7677 u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨Z1192,Z5338,Z1192,Z1192⟩,⟨Z2027,Z6144,Z2027,Z2027⟩,⟨(R u113 Z2921 113),Z7002,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z401,Z4903,Z401,Z401⟩,⟨(R u89 Z1397 89),Z5548,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2226,Z6395,Z2226,Z2226⟩,⟨Z3121,(R Z7159 u116 116),Z3121,Z3121⟩⟩,⟨⟨(R Z723 u74 74),Z5067,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1576 32),Z5733,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z6648,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,Z7331,Z3337,Z3337⟩⟩,⟨⟨(R Z1040 u116 116),Z5201,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 Z1857 98),Z5871,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2626 u116 116),(R Z6812 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3619,Z7544,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3885,(R Z7786 u116 116),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z5381,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),(R Z6188 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2984,(R Z7039 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z518,Z4931,Z518,Z518⟩,⟨(R u32 Z1430 32),Z5575,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,Z6438,Z2242,Z2242⟩,⟨Z3155,(R Z7208 u74 74),Z3155,Z3155⟩⟩,⟨⟨Z775,Z5101,Z775,Z775⟩,⟨(R u96 Z1608 96),Z5775,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),Z6702,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3420,Z7370,Z3420,Z3420⟩⟩,⟨⟨(R Z1090 u81 81),Z5236,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1920 u97 97),Z6000,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2719 113),Z6860,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3675,Z7569,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z308,Z4767,(R Z7822 u116 116),Z308⟩,⟨(R u89 Z1287 89),Z5411,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2130 u97 97),Z6244,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7082,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4994,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u13 Z1486 13),Z5658,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨(R u112 Z2285 112),Z6488,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3222,(R Z7262 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5139,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z5825,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z6741,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3460,Z7393,Z3460,Z3460⟩⟩,⟨⟨Z1127,Z5265,Z1127,Z1127⟩,⟨(R u98 Z1963 98),Z6040,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2787,Z6883,Z2787,Z2787⟩,⟨Z3758,Z7609,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3854,Z7658,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1177,Z5308,Z1177,Z1177⟩,⟨Z2015,Z6108,Z2015,Z2015⟩,⟨Z2836,(R Z6953 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z359,Z4864,Z359,Z359⟩,⟨Z1348,Z5525,Z1348,Z1348⟩,⟨Z2201,Z6356,Z2201,Z2201⟩,⟨Z3075,Z7116,Z3075,Z3075⟩⟩,⟨⟨Z671,Z5053,Z671,Z671⟩,⟨(R u96 Z1548 96),Z5712,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2343 u77 77),Z6616,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7314 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1015,Z5180,Z1015,Z1015⟩,⟨(R (R Z1815 u67 67) u97 97),Z5857,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2512 113),Z6797,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3543,Z7511,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3873,Z7772,(R u65 Z226 65)⟩,⟨Z1196,Z5358,Z1196,Z1196⟩,⟨(R u48 Z2035 48),Z6156,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2930 113),(R Z7010 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4909,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1401 89),Z5561,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2230,Z6402,Z2230,Z2230⟩,⟨(R (R Z3131 u53 53) u57 57),Z7167,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z738 13),Z5071,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u32 Z1580 32),Z5743,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R Z6660 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,(R Z7337 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5211,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1873,Z5954,Z1873,Z1873⟩,⟨(R u50 Z2642 50),(R Z6823 u116 116),(R u50 Z2642 50),(R u50 Z2642 50)⟩,⟨Z3653,Z7549,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z282,Z4739,Z7796,Z282⟩,⟨(R u96 Z1235 96),Z5393,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),(R Z6204 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2993 u114 114),(R (R Z7047 u74 74) u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u3 Z530 3),Z4936,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1444 96),Z5581,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z6446,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3179 u54 54),(R Z7218 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5109,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z5781,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),Z6712,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3436,Z7375,Z3436,Z3436⟩⟩,⟨⟨Z1095,Z5250,Z1095,Z1095⟩,⟨(R (R Z1945 u34 34) u54 54),Z6014,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u113 Z2726 113),Z6865,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3701,Z7574,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z320,Z4778,(R Z7840 u116 116),Z320⟩,⟨(R u89 Z1296 89),Z5417,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R Z2135 u97 97),Z6260,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3034,Z7088,Z3034,Z3034⟩⟩,⟨⟨Z567,Z4999,Z567,Z567⟩,⟨(R u89 Z1505 89),Z5681,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u13 Z2305 13),Z6572,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3234,(R Z7269 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5145,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u98 Z1749 98),Z5829,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2472 112),(R Z6750 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3467,Z7489,Z3467,Z3467⟩⟩,⟨⟨(R u118 Z1134 118),Z5285,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1977,Z6052,Z1977,Z1977⟩,⟨Z2807,Z6889,Z2807,Z2807⟩,⟨Z3762,Z7614,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3859,Z7664,Z160⟩,⟨Z1184,Z5328,Z1184,Z1184⟩,⟨Z2019,Z6120,Z2019,Z2019⟩,⟨Z2840,Z6963,Z2840,Z2840⟩⟩,⟨⟨Z375,Z4877,Z375,Z375⟩,⟨Z1380,Z5534,Z1380,Z1380⟩,⟨Z2205,Z6372,Z2205,Z2205⟩,⟨(R Z3100 u116 116),Z7145,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u13 Z680 13),Z5059,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1558 96),Z5720,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2347 u77 77),Z6624,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7319,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1021,Z5184,Z1021,Z1021⟩,⟨(R Z1840 u34 34),Z5862,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6802,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3577,Z7535,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3877,(R Z7776 u116 116),(R u65 Z239 65)⟩,⟨Z1200,Z5368,Z1200,Z1200⟩,⟨(R u48 Z2045 48),Z6164,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7016 u116 116),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z472,Z4916,Z472,Z472⟩,⟨Z1405,Z5565,Z1405,Z1405⟩,⟨Z2234,Z6418,Z2234,Z2234⟩,⟨Z3141,(R Z7176 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z742,Z5082,Z742,Z742⟩,⟨(R u96 Z1600 96),Z5748,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z6668 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,Z7342,Z3393,Z3393⟩⟩,⟨⟨Z1071,Z5223,Z1071,Z1071⟩,⟨Z1899,(R Z5964 u74 74),Z1899,Z1899⟩,⟨Z2646,Z6848,Z2646,Z2646⟩,⟨Z3660,(R Z7555 u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4750,(R Z7805 u116 116),(R Z294 u66 66)⟩,⟨(R u96 Z1242 96),Z5397,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6220 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2998 u114 114),Z7059,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z544,Z4951,Z544,Z544⟩,⟨(R u96 Z1451 96),Z5603,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),Z6464,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3184 u54 54),(R Z7224 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5114,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),Z5788,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),Z6724,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3445,Z7380,Z3445,Z3445⟩⟩,⟨⟨Z1116,Z5255,Z1116,Z1116⟩,⟨(R u98 Z1951 98),Z6020,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u118 Z2775 118),(R Z6870 u116 116),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3707,(R Z7599 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z340,Z4818,Z340,Z340⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5484,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2146,(R Z6270 u116 116),Z2146,Z2146⟩,⟨Z3043,Z7093,Z3043,Z3043⟩⟩,⟨⟨Z600,Z5015,Z600,Z600⟩,⟨Z1519,Z5692,Z1519,Z1519⟩,⟨Z2312,(R Z6580 u116 116),Z2312,Z2312⟩,⟨Z3249,(R Z7274 u74 74),Z3249,Z3249⟩⟩,⟨⟨Z980,Z5154,Z980,Z980⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5833,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2476 112),(R Z6761 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3515,(R Z7495 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u118 Z1141 118),Z5289,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1988,Z6072,Z1988,Z1988⟩,⟨Z2818,Z6897,Z2818,Z2818⟩,⟨Z3821,(R Z7619 u116 116),Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34050 ok34050)
