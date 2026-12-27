import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s34228 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3178773) (lf 8781560015069509140550) (lf 1138821)) (node (lf 12416524453) (lf 6862963501421172195358) (lf 12416524453) (lf 12416524453)) (node (lf 125907840344261) (lf 141303619682326) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 7748371182666264117268) (lf 14832803997) (lf 14832803997))) (node (node (lf 6346382602072256233604) (lf 3244363) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288702993) (lf 9371783753541599313964) (lf 3288702993) (lf 3288702993)) (node (lf 121509793849485) (lf 1157560357318737988) (lf 121509793849485) (lf 121509793849485)) (node (lf 1621361843598065704) (lf 1071950177184858134) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7822122132367603810436) (lf 878304192522305566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 9150566947541339553850) (lf 1499191) (lf 1499191)) (node (lf 8929206034056162730178) (lf 6567806579146423091212) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1675405039931916340) (lf 111061009776666) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 121506572230797) (lf 9372062965723380514840) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107765) (lf 1157559254048997388) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 7305712371992677990414) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 107763548586026) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 188431) (lf 3440925) (lf 9076897071433748742214) (lf 188431)) (node (lf 96218878664843) (lf 7822257243650597011486) (lf 96218878664843) (lf 96218878664843)) (node (lf 113263121064130) (lf 10805788698) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967070879) (lf 108861583835156) (lf 14967070879) (lf 14967070879))) (node (node (lf 113811198713999) (lf 3375457) (lf 113811198713999) (lf 113811198713999)) (node (lf 1378133375436881971) (lf 8855274920576303972398) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 114912858300615) (lf 1157562556476244038) (lf 114912858300615) (lf 114912858300615)) (node (lf 1007727) (lf 13153894422) (lf 1007727) (lf 1007727))) (node (node (lf 48929945346069) (lf 5756068777307456864272) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825541145) (lf 9371900864724097204300) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 6567707501054132387854) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9150688575524852891828) (lf 7748398213060121411620) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 52231030431767) (lf 9297870667660967264284) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341883) (lf 945844441963970574) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278171) (lf 8781541969884674048014) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025499227619420) (lf 9002920928561263624234) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 109962438312080) (lf 3359023) (lf 127557442535506) (lf 109962438312080)) (node (lf 95119232770189) (lf 8855419026968287068190) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399367) (lf 801734202965245994) (lf 14027399367) (lf 14027399367)) (node (lf 1827033) (lf 135249863294996) (lf 1827033) (lf 1827033))) (node (node (lf 10403094675) (lf 3178869) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376486105234) (lf 8855392017465150701620) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8781650092566125297806) (lf 1126015366369067090) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191861423) (lf 14093533206) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 87421711769747) (lf 9371729694952907980816) (lf 87421711769747) (lf 87421711769747)) (node (lf 67624193450035) (lf 9371909876321398472788) (lf 67624193450035) (lf 67624193450035)) (node (lf 8117540287063797563540) (lf 9529638926) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204310421719) (lf 8560181053094384680996) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1319065) (lf 6863008536317934354460) (lf 1319065) (lf 1319065)) (node (lf 516153) (lf 1157509776561881108) (lf 516153) (lf 516153)) (node (lf 122610245066955) (lf 130851414065166) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889967) (lf 108863597101106) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 42334217805837) (lf 3473729) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221931) (lf 9371909852132142661672) (lf 131403519221931) (lf 131403519221931)) (node (lf 113813212455051) (lf 1157552659529269298) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990851) (lf 765702099425329174) (lf 1990851) (lf 1990851))) (node (node (lf 86321931657363) (lf 3244411) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460787) (lf 9372026953419035902006) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027432137) (lf 1126034058066739316) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 90170288537626) (lf 16577896691) (lf 16577896691))) (node (node (lf 8043618171440365453450) (lf 9371648634557661675544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 2105377) (lf 105015911211163) (lf 105015911211163)) (node (lf 65427317907479) (lf 7748371179367729233934) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775554777) (lf 130852890460196) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1026919682631073957) (lf 8043708243428550230044) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105529) (lf 1157559254585868308) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 1044916484389912596) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 7748542345840383574084) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597587) (lf 3326231) (lf 115462009143366) (lf 1597587)) (node (lf 15637815465) (lf 6862972508620426952734) (lf 15637815465) (lf 15637815465)) (node (lf 117111747289221) (lf 1157515274522755098) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376087639) (lf 6567806583544469602324) (lf 6376087639) (lf 6376087639))) (node (node (lf 7527046286980775231620) (lf 3162451) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583703057) (lf 9371873825534146887724) (lf 7583703057) (lf 7583703057)) (node (lf 8117504253868195217548) (lf 1157536168196784198) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899561) (lf 891810587452260374) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230220957885309060) (lf 963877534318641198) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 9372080998813587701818) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929206034056095482002) (lf 7305793435686459179020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 134706483601589) (lf 115459056353306) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8117288054694580748428) (lf 6420178592157042720796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107381) (lf 1157506477624295438) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 8781451897892126474254) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 9224254835848416624682) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 13490069637) (lf 3178789) (lf 9002956974950468698186) (lf 13490069637)) (node (lf 102266259734699) (lf 9150422816960100646942) (lf 102266259734699) (lf 102266259734699)) (node (lf 44535120453701) (lf 1157559254988521498) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587343) (lf 9224263830953043476500) (lf 17114587343) (lf 17114587343))) (node (node (lf 927837190414786698) (lf 3490145) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 102816619602099) (lf 8855364992568851546158) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609439695047) (lf 17248632906) (lf 122609439695047) (lf 122609439695047)) (node (lf 1007659) (lf 909835981346619414) (lf 1007659) (lf 1007659))) (node (node (lf 12416393365) (lf 6641530507245635469328) (lf 12416393365) (lf 12416393365)) (node (lf 12416639145) (lf 9372081008709192351820) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206611) (lf 81373390077966) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511255) (lf 9002776810074652622884) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 855771900802187406) (lf 8043555121041219354652) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8523341871) (lf 10805690382) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 111060204470286) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020102025498824769596) (lf 9002956957358282653738) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13624254603) (lf 3227955) (lf 137453047332946) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 9372026940224896368670) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 909820594022334506) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810649) (lf 9224470996535902896148) (lf 1810649) (lf 1810649))) (node (node (lf 14161240211) (lf 3211639) (lf 14161240211) (lf 14161240211)) (node (lf 33538661834789) (lf 9372080995515052818484) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965263) (lf 1157560359734657128) (lf 7583965263) (lf 7583965263)) (node (lf 131957436039342) (lf 1108013059601661974) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 102814874558611) (lf 7822257235954015617040) (lf 102814874558611) (lf 102814874558611)) (node (lf 67623924949019) (lf 9150666042126304673878) (lf 67623924949019) (lf 67623924949019)) (node (lf 9003002018649834291348) (lf 6272586617472006963214) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144050661371822294) (lf 9076689887159191650340) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1315079681447624741) (lf 7527109337371195686940) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 96718788214909369626001440) (lf 801729254290505748) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356763) (lf 9003083042754686468110) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881521099733975230) (lf 111062620389426) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 112709673787531) (lf 3178821) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819226795) (lf 7600842279266732589100) (lf 12819226795) (lf 12819226795)) (node (lf 927853687049044106) (lf 1098976176418750514) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15638241445) (lf 11006148630) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525670547) (lf 3441021) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 8043681238323460374586) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027399313) (lf 6567680478356856487948) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 93468823470106) (lf 16846348531) (lf 16846348531))) (node (node (lf 33537051025429) (lf 7527046284777389129752) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001260109979) (lf 1157503178955145228) (lf 138001260109979) (lf 138001260109979)) (node (lf 135804250415303) (lf 9076536752677232869390) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 9003083054849314373668) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282355881) (lf 9371900838335818137628) (lf 12282355881) (lf 12282355881)) (node (lf 9445588753034933305504) (lf 90170758299670) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820749) (lf 1107966880112623636) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 9076707919149887209540) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1351813) (lf 3473689) (lf 9003056051943247773766) (lf 1351813)) (node (lf 12416524453) (lf 7822230222052832739358) (lf 12416524453) (lf 12416524453)) (node (lf 7822338331541218279556) (lf 1157522971104264218) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523604055) (lf 9002776801278559600660) (lf 8523604055) (lf 8523604055))) (node (node (lf 25840603766799) (lf 3293523) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686383) (lf 9371927868729675431980) (lf 16174686383) (lf 16174686383)) (node (lf 990906280989720716) (lf 1071965573770756166) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132506789159081) (lf 11945787414) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691192343) (lf 1144021519950659638) (lf 3691192343) (lf 3691192343)) (node (lf 12819292339) (lf 9371873840927309676616) (lf 12819292339) (lf 12819292339)) (node (lf 64327135158341) (lf 8781541968785162420236) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 134150754304026) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 17044242358287) (lf 7379409283991684235292) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058221) (lf 738678859104550926) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 7453367389375915655182) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663513274) (lf 8781541985277836836906) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 11342651537) (lf 3326245) (lf 9224416983027188301898) (lf 11342651537)) (node (lf 1417261) (lf 8043681222930297585694) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 891802896977936420) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 778321) (lf 9002920916466635718676) (lf 778321) (lf 778321))) (node (node (lf 82209907429036952849072140) (lf 3285391) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133603213615283) (lf 9372080992216517935150) (lf 133603213615283) (lf 133603213615283)) (node (lf 122609439694991) (lf 1126010968322555978) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826572574799) (lf 1126008766681628694) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 32437673631771) (lf 6346391609265000529936) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 9298122896727891165262) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319253) (lf 693632409685639182) (lf 134704470319253) (lf 134704470319253)) (node (lf 1684415537923154006) (lf 8781451909986754379812) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 999903581619609742) (lf 8043564128240474112028) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819325087) (lf 1157555955648282638) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 9224281842053018107918) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975676) (lf 134151828045866) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 11476885643) (lf 3391797) (lf 137454523727976) (lf 11476885643)) (node (lf 846771849111306380) (lf 9371765736944066543656) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638077641) (lf 1071950180607967274) (lf 15638077641) (lf 15638077641)) (node (lf 1777873) (lf 909811792090447894) (lf 1777873) (lf 1777873))) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299813) (lf 9371864823832450269238) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448785) (lf 17248977012) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132323209264) (lf 16778215446) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 102815008776339) (lf 9372026932528314974224) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399648939) (lf 9372026973210245202010) (lf 103916399648939) (lf 103916399648939)) (node (lf 48934106587159) (lf 84671925010446) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050111280234678) (lf 111061680865316) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 99517413531813) (lf 8043618171436002656284) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564833) (lf 1157533965818052628) (lf 1564833) (lf 1564833)) (node (lf 138003407790235) (lf 9224470993237368012814) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056895) (lf 130853829984306) (lf 1056895) (lf 1056895)))) (node (node (node (lf 95117487743109) (lf 3293509) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971407) (lf 7379508371979579588652) (lf 131403384971407) (lf 131403384971407)) (node (lf 42336231399437) (lf 891820489163980868) (lf 42336231399437) (lf 42336231399437)) (node (lf 1099005867796758692) (lf 1125990074983677974) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 99516071190661) (lf 3359103) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 8043708259921224646714) (lf 134702859460757) (lf 134702859460757)) (node (lf 185823505580115) (lf 666609712141336588) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846315699) (lf 7748515301152875118618) (lf 16846315699) (lf 16846315699))) (node (node (lf 51129237020685) (lf 9371765728147973521432) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 765700456734605324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002144061571270) (lf 7305676343195658960910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523849851) (lf 7305712387385840779306) (lf 8523849851) (lf 8523849851))) (node (node (lf 1491118) (lf 9150566931048665137180) (lf 1491118) (lf 1491118)) (node (lf 1728707) (lf 107762944606230) (lf 1728707) (lf 1728707)) (node (lf 6241755165) (lf 7453178241490100633620) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 8781695121958818873412) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 13221601413) (lf 3293467) (lf 137452242026566) (lf 13221601413)) (node (lf 3154485291) (lf 9371765731446508404766) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 1157536165243994138) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 7305793440084505690132) (lf 8523603999) (lf 8523603999))) (node (node (lf 96216999387275) (lf 3473749) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879653521) (lf 9371765740242601426990) (lf 11879653521) (lf 11879653521)) (node (lf 61029271330891) (lf 1107994370789785670) (lf 61029271330891) (lf 61029271330891)) (node (lf 1080992018976014504) (lf 1125997771565187094) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 47832447049751) (lf 1080981571400237142) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 9372026963314640552008) (lf 3825655833) (lf 3825655833)) (node (lf 64327672045589) (lf 115458116829196) (lf 64327672045589) (lf 64327672045589)) (node (lf 134705544077493) (lf 9224470999834437779482) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 52228882915343) (lf 7895918118056491204636) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091053) (lf 1157532865903755278) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 7453376396575170412558) (lf 16711885001) (lf 16711885001)) (node (lf 1144052310303523002) (lf 7748542331546732412970) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 92369178460292) (lf 3506473) (lf 137452510462026) (lf 92369178460292)) (node (lf 11068316686594672459788) (lf 8043735266125826129950) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119310502125765) (lf 1071946882073083940) (lf 119310502125765) (lf 119310502125765)) (node (lf 1056857) (lf 9224317874148572020756) (lf 1056857) (lf 1056857))) (node (node (lf 14026940559) (lf 3457393) (lf 14026940559) (lf 14026940559)) (node (lf 133603213598867) (lf 7896044232040197341236) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532684431) (lf 17248698450) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438094895) (lf 1071967769371164694) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1270046982769180699) (lf 9371657637358869921808) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16711622809) (lf 9372026966613175435342) (lf 16711622809) (lf 16711622809)) (node (lf 121510330671253) (lf 882783596853772302) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672243) (lf 8781532974780047196196) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 270361) (lf 7600869292068403839004) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 1125988427059118094) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139091) (lf 9076743918260092289038) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243729007) (lf 9224443987032766529578) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1155085) (lf 3350935) (lf 137455329034356) (lf 1155085)) (node (lf 11142328850567662002190) (lf 9371864816135868874792) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5302231115) (lf 1125993373989027882) (lf 5302231115) (lf 5302231115)) (node (lf 1712289) (lf 1071941381091704854) (lf 1712289) (lf 1712289))) (node (node (lf 1243039678521868309) (lf 3506553) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 93091568025198314593222676) (lf 9371900852629469298742) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448525) (lf 17249026170) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731804368) (lf 1108019656671526934) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 6862900449933387776138) (lf 6862891440528599253016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001394393259) (lf 9372081032898448162936) (lf 138001394393259) (lf 138001394393259)) (node (lf 65426781003847) (lf 6272631653468280750094) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 9224281854147646013476) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 125906229469349) (lf 9371783744745506291740) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548449) (lf 1157552657516003348) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029609626) (lf 801722100888027156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105599) (lf 8560181070686570725444) (lf 2105599) (lf 2105599)))) (node (node (node (lf 95118293049477) (lf 3424585) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651726) (lf 7600896322462261133356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 13154656324) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 909820588183601174) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108525670533) (lf 963877532305375248) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 8043735281518988918842) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120410819158163) (lf 909804095509020684) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867093) (lf 108861986488346) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663781805736230924) (lf 8043699234030272217112) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124085) (lf 909815644810723340) (lf 4094124085) (lf 4094124085)) (node (lf 1108007568621101254) (lf 8781415869095107444750) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 8389615675) (lf 8781451913285289263146) (lf 8389615675) (lf 8389615675))) (node (node (lf 1333096279248805924) (lf 9372062967922403770396) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 178125984563269) (lf 141302814277654) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353243) (lf 6272631656766815633428) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 9076870048736472842308) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 1204357) (lf 3277077) (lf 9002920943954426413126) (lf 1204357)) (node (lf 1384613) (lf 7527046288075924013086) (lf 1384613) (lf 1384613)) (node (lf 125908377215173) (lf 141303753916438) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353229) (lf 90169885884436) (lf 16980353229) (lf 16980353229))) (node (node (lf 7526974222789667537028) (lf 3391821) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703085) (lf 9371846803936382615596) (lf 7583703085) (lf 7583703085)) (node (lf 114912724033677) (lf 1126007669787672644) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 1098971775351734294) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7822230220957885309074) (lf 981891931754414110) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638307680279) (lf 9298140900131284402234) (lf 34638307680279) (lf 34638307680279)) (node (lf 8043744303020015894674) (lf 7231889365801174908940) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1675407238955171892) (lf 8781559990880253329434) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 103914386137229) (lf 9372080980121890029592) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 1125988426924900364) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 7453286324582622838798) (lf 5973385241) (lf 5973385241)) (node (lf 8255135803) (lf 8781532978078582079530) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 581647) (lf 3490077) (lf 9224471024023693590598) (lf 581647)) (node (lf 102815948431499) (lf 7896044219945569435678) (lf 102815948431499) (lf 102815948431499)) (node (lf 117661167575234) (lf 17248239642) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967038159) (lf 8781541973183208931348) (lf 14967038159) (lf 14967038159))) (node (node (lf 113811198828687) (lf 3408225) (lf 113811198828687) (lf 113811198828687)) (node (lf 168228903354419) (lf 9371783754641110941742) (lf 168228903354419) (lf 168228903354419)) (node (lf 114912858300559) (lf 945866983227408458) (lf 114912858300559) (lf 114912858300559)) (node (lf 909387) (lf 1071964470836232214) (lf 909387) (lf 909387))) (node (node (lf 84628054252200188107210772) (lf 6346364587667236257808) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 9371927886321861476428) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 7305577264003856629774) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298262528114529304756) (lf 8560054952304818077732) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 86441664369572614550798358) (lf 9371657643955939688476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 1157540562485264398) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978075) (lf 9002902898769591320590) (lf 67626206978075) (lf 67626206978075)) (node (lf 14020102025499227619388) (lf 9224281857446180896810) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 9597722763) (lf 3506479) (lf 130855977467986) (lf 9597722763)) (node (lf 103915460059277) (lf 9150566932148176764958) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107668906183) (lf 1157522972178006058) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827025) (lf 137448886583316) (lf 1827025) (lf 1827025))) (node (node (lf 12013707411) (lf 3309941) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620322962) (lf 9371900851529957670964) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8781650092566125265038) (lf 1157562557281550418) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 1126015363751493654) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 87421711769739) (lf 9371756716550672252944) (lf 87421711769739) (lf 87421711769739)) (node (lf 67624193450011) (lf 9372026969911710318676) (lf 67624193450011) (lf 67624193450011)) (node (lf 9003002018649834406036) (lf 1071934784021905422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310421687) (lf 108862657576996) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1319057) (lf 7822239228152575868956) (lf 1319057) (lf 1319057)) (node (lf 516145) (lf 1157515274120101908) (lf 516145) (lf 516145)) (node (lf 138003676356819) (lf 134149948997646) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889919) (lf 8781541989675883348018) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1207006484530167821) (lf 3506497) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879702671) (lf 9372026945722454507560) (lf 11879702671) (lf 11879702671)) (node (lf 120410282221707) (lf 11946696754) (lf 120410282221707) (lf 120410282221707)) (node (lf 16242213058) (lf 882795691481792534) (lf 16242213058) (lf 16242213058))) (node (node (lf 99516071190675) (lf 3375485) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 9372062982216054931510) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948557) (lf 1157562559563251828) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 6567806586843004485658) (lf 16846332147) (lf 16846332147))) (node (node (lf 8043618172539877081226) (lf 6862900447727854010392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138001528610987) (lf 141303619682337) (lf 138001528610987) (lf 138001528610987)) (node (lf 65426780905495) (lf 90169483231246) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641238713) (lf 134151425392676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026915284316102788) (lf 7896161312436369653788) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1450145) (lf 1157560354097512468) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 9932292116) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 8560199085085080240196) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 106662426919044) (lf 3375385) (lf 8781596043866528170054) (lf 106662426919044)) (node (lf 1515689) (lf 8043564129339985739806) (lf 1515689) (lf 1515689)) (node (lf 125907840311429) (lf 765700457674129434) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376087631) (lf 7305676346494193844244) (lf 6376087631) (lf 6376087631))) (node (node (lf 7527046286980976582788) (lf 3195219) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702701) (lf 9371900847131911159852) (lf 11879702701) (lf 11879702701)) (node (lf 936861435992506508) (lf 1157552660871446598) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 128108474212521) (lf 909824986230177814) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080579607) (lf 878304193998700596) (lf 2080579607) (lf 2080579607)) (node (lf 12416639155) (lf 9371864833728054919240) (lf 12416639155) (lf 12416639155)) (node (lf 1744981) (lf 7453376395475658784780) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 8781596019677272358938) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414157133615939732) (lf 6641539521041959993372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107373) (lf 141296773808142) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 9002812826777043746830) (lf 14564384981) (lf 14564384981)) (node (lf 140204578660539) (lf 7453376411968333201450) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 11342651525) (lf 3195173) (lf 9076743951245441122378) (lf 11342651525)) (node (lf 95669055742090) (lf 9297996769550045495326) (lf 95669055742090) (lf 95669055742090)) (node (lf 57729259987013) (lf 1157560354500165658) (lf 57729259987013) (lf 57729259987013)) (node (lf 14966972575) (lf 7748542319452104507412) (lf 14966972575) (lf 14966972575))) (node (node (lf 927837191354318991) (lf 3514795) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 100617462112403) (lf 9150512897748741242926) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532717255) (lf 1157555959674814538) (lf 131405532717255) (lf 131405532717255)) (node (lf 614443) (lf 945864778902454294) (lf 614443) (lf 614443))) (node (node (lf 14563877013) (lf 6862891436130552741904) (lf 14563877013) (lf 14563877013)) (node (lf 12416639129) (lf 8043744299713359953998) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785941) (lf 8781316789903305113614) (lf 121510330785941) (lf 121510330785941)) (node (lf 69827109511223) (lf 9076563786369625047076) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 999887088878043278) (lf 9371720694350722990108) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8523341855) (lf 9530515470) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195803) (lf 8781559984283183562766) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067245789) (lf 9224317886243199926314) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 10403045515) (lf 3277107) (lf 9224444009022999085138) (lf 10403045515)) (node (lf 846773498580123812) (lf 9372062969021915398174) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027399365) (lf 945849391041364010) (lf 14027399365) (lf 14027399365)) (node (lf 1810641) (lf 738675003700232214) (lf 1810641) (lf 1810641))) (node (node (lf 14161436819) (lf 3252619) (lf 14161436819) (lf 14161436819)) (node (lf 29140480991253) (lf 8043618185729653817398) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 1157562558757945448) (lf 5436465169) (lf 5436465169)) (node (lf 139654017433774) (lf 15972810774) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 120407060603027) (lf 8043618164838932889616) (lf 120407060603027) (lf 120407060603027)) (node (lf 67623924883483) (lf 9372026971011221946454) (lf 67623924883483) (lf 67623924883483)) (node (lf 1761367) (lf 7305604285601620901902) (lf 1761367) (lf 1761367)) (node (lf 1144050661371822262) (lf 9224263839749136498724) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 160531650773029) (lf 7600896313666168111132) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564861) (lf 1157522970701611028) (lf 1564861) (lf 1564861)) (node (lf 138003407855819) (lf 9076870019049658892302) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099197104318) (lf 8781560004074392862770) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 95118293049483) (lf 3195205) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745452175) (lf 8855220876281263800364) (lf 11745452175) (lf 11745452175)) (node (lf 981896882577490058) (lf 1157559256599134258) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16443547845) (lf 1071946878649925654) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136283283) (lf 3473789) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 7822338323837052616762) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 7305550241306580729868) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 7231925402294775332890) (lf 16577880275) (lf 16577880275))) (node (node (lf 51129237069845) (lf 9371720692151699734552) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001260044443) (lf 725160913262510092) (lf 138001260044443) (lf 138001260044443)) (node (lf 122609976631495) (lf 9224110705267177717774) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302006923448) (lf 9076870031144286797860) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12215238824) (lf 8043744272225569259548) (lf 12215238824) (lf 12215238824)) (node (lf 1614019) (lf 141298250317846) (lf 1614019) (lf 1614019)) (node (lf 8389369941) (lf 1125981278890541076) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 9224281871739832057924) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1613957) (lf 3490073) (lf 130855172161606) (lf 1613957)) (node (lf 15637749925) (lf 8043591150937750011934) (lf 15637749925) (lf 15637749925)) (node (lf 8412634141899923931268) (lf 882794047985975322) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376054815) (lf 9224137730163476873236) (lf 6376054815) (lf 6376054815))) (node (node (lf 43432789811215) (lf 3342675) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686313) (lf 9372026947921477763116) (lf 11879686313) (lf 11879686313)) (node (lf 1695823) (lf 1157555959406379078) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 1071954575231434774) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 47832447000599) (lf 963877535123947578) (lf 47832447000599) (lf 47832447000599)) (node (lf 16577388723) (lf 9298113886230101524552) (lf 16577388723) (lf 16577388723)) (node (lf 46734814781461) (lf 9076689873965052117004) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 135250265948186) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 34636696870935) (lf 7526983236581629083676) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685058205) (lf 765700456868823054) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 8560172033800502018062) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501002938) (lf 9002902914162754109482) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 13490135185) (lf 3408169) (lf 130855440597066) (lf 13490135185)) (node (lf 24741897609229) (lf 8043699237328807100446) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532535098593321030) (lf 909817295487451172) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 761945) (lf 9076707892761608142868) (lf 761945) (lf 761945))) (node (node (lf 10035389090458612408334) (lf 3309935) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 133602810945683) (lf 7822239241346715402292) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405532717199) (lf 1157562556744679498) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574767) (lf 945866977925742614) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 50029859676187) (lf 6862900443329807499280) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622837) (lf 9371909873022863589454) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771141) (lf 738668406630432782) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537923153974) (lf 9224173767756588924964) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1318945) (lf 9371729701549977747484) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 1098966829294845966) (lf 17114325179) (lf 17114325179)) (node (lf 67626072629275) (lf 115458251046926) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606779068) (lf 135251339690026) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 13624369291) (lf 3359031) (lf 134156391448686) (lf 13624369291)) (node (lf 846773498580074636) (lf 8043618178033072422952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15638143177) (lf 1098971778372239402) (lf 15638143177) (lf 15638143177)) (node (lf 2105561) (lf 945840589646282774) (lf 2105561) (lf 2105561))) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 7896134305132256542774) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 16510099574) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132323012656) (lf 1099009158747635734) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 120407194820755) (lf 9372080975723843518480) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399648923) (lf 9372081016405773746266) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232641470535) (lf 8781343811501069385742) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 8781559996377811468324) (lf 2039929) (lf 2039929))) (node (node (lf 95119098552453) (lf 8855274910680699322396) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105535) (lf 909815645347594260) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029675210) (lf 693635708220522516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 134152364916786) (lf 1056893) (lf 1056893)))) (node (node (node (lf 95118293082253) (lf 3342661) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226767) (lf 7822230229749414133804) (lf 12819226767) (lf 12819226767)) (node (lf 44535388872717) (lf 945863684692525124) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 801734195516096534) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235077) (lf 3383707) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 8855364999165921312826) (lf 134702322458773) (lf 134702322458773)) (node (lf 185823505596499) (lf 7305577262904345001996) (lf 185823505596499) (lf 185823505596499)) (node (lf 16309182643) (lf 9224254827052323602458) (lf 16309182643) (lf 16309182643))) (node (node (lf 51131384569877) (lf 8043618169236979400728) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 801729253753634828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999917878962176198) (lf 7453250295785603809294) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827377979483) (lf 7453286339975785627690) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1384489) (lf 9298140883638609985564) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 141300398063638) (lf 1613893) (lf 1613893)) (node (lf 8389369885) (lf 84672327663636) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 130855037943876) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 11074183301) (lf 3326235) (lf 9003083073541012045894) (lf 11074183301)) (node (lf 3959791659) (lf 7379535385880762466334) (lf 3959791659) (lf 3959791659)) (node (lf 5839069255) (lf 945844442769276954) (lf 5839069255) (lf 5839069255)) (node (lf 14967070935) (lf 107762072190996) (lf 14967070935) (lf 14967070935))) (node (node (lf 113809185431691) (lf 3424599) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686377) (lf 7600896323561772761134) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556239) (lf 1126008766681628705) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117020815994978472) (lf 891820483057057814) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5838921751) (lf 1144031966183538774) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 9372062992111659581512) (lf 8120639543) (lf 8120639543)) (node (lf 64327135043605) (lf 130851279847436) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 7231889378995314442276) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 52231030431771) (lf 8043492070646436053020) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341815) (lf 891801246435426318) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 7748524301755060109326) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 8560199070791429079082) (lf 2072701) (lf 2072701)))) (node (node (node (lf 109961364504708) (lf 3522857) (lf 9003083075740035301450) (lf 109961364504708)) (node (lf 97318390292645) (lf 9371900839435329765406) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 1157559255659610148) (lf 128106595147973) (lf 128106595147973)) (node (lf 729121) (lf 127553281785876) (lf 729121) (lf 729121))) (node (node (lf 14026940557) (lf 3482023) (lf 14026940557) (lf 14026940557)) (node (lf 837769598330101906) (lf 8043618184630142189620) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 8781650092566125297862) (lf 1157555960211685458) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584177088541343790) (lf 1098989367538040854) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1270064574955225115) (lf 9371702673355143708688) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1531963) (lf 9372062995410194464846) (lf 1531963) (lf 1531963)) (node (lf 134705007206549) (lf 909805195020648462) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204444672215) (lf 9002893903664964468772) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270353) (lf 7822230220953321111580) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 1157562552718147598) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439131) (lf 9224317870850037137422) (lf 121510733439131) (lf 121510733439131)) (node (lf 69826975227999) (lf 9224471008630530801706) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 24740957921293) (lf 3375425) (lf 9224480053213180903534) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 7896134297435675148328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6107537483) (lf 1157562554597195818) (lf 6107537483) (lf 6107537483)) (node (lf 9445732885817342951584) (lf 1098962979258581014) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1243039680132481045) (lf 3539321) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 134702591025331) (lf 8855401025763917086774) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027448521) (lf 1157559260625666158) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731607728) (lf 1126034055449444374) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 8043492070650799079562) (lf 7526974227183351070744) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 138001394393243) (lf 88520216551438) (lf 138001394393243) (lf 138001394393243)) (node (lf 47834326425623) (lf 7231862345302922264590) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 115459727441956) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 99517413499013) (lf 7822320292945868685340) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105533) (lf 10805739540) (lf 2105533) (lf 2105533)) (node (lf 9224362949183415074970) (lf 891794094777614356) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105597) (lf 108864805060676) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112710479093893) (lf 3457353) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719377) (lf 8855274919476792344620) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 17248583748) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500509225) (lf 945849385739436054) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136348821) (lf 878288799225069596) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 8043744288718243676218) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 133604958691475) (lf 9395421196) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867061) (lf 8781541976481743814682) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86322065875085) (lf 9371864807339775852568) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124061) (lf 1157552656979132428) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568553951430) (lf 9002776797980024717326) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727731871803) (lf 7305793452179133595690) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1333122668064800809) (lf 9372080982320913285148) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 178126521434181) (lf 1318934) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853149) (lf 7231862348601457147924) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 9224444001326417690692) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1204363) (lf 3293461) (lf 9076707920249398837318) (lf 1204363)) (node (lf 15637749925) (lf 8043555122140730982430) (lf 15637749925) (lf 15637749925)) (node (lf 117111478853765) (lf 137449758998550) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832738461) (lf 8781388850795878055956) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046280383705464964) (lf 3457357) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288670225) (lf 9371864818334892130348) (lf 3288670225) (lf 3288670225)) (node (lf 121509793800333) (lf 909835987185123398) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388457) (lf 1107978974740693014) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7822230218758660702340) (lf 963877534184423468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633258007) (lf 9371927876426256826426) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929188018558074372242) (lf 7748398199865981878284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 9002920919765170602010) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572181645) (lf 6198817663272125448220) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107757) (lf 1157562552583929868) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 8560090969007209201678) (lf 8120901705) (lf 8120901705)) (node (lf 13946306041455445753914) (lf 9002893906963499352106) (lf 13946306041455445753914) (lf 13946306041455445753914)))) (node (node (node (lf 581655) (lf 3359007) (lf 9224480031222948347974) (lf 581655)) (node (lf 102816082649227) (lf 8043618172535514284062) (lf 102816082649227) (lf 102816082649227)) (node (lf 117661570228418) (lf 1157555956453589018) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587351) (lf 9002902902068126203924) (lf 17114587351) (lf 17114587351))) (node (node (lf 783713206245908618) (lf 3440993) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 168229171789875) (lf 7600959373956556062766) (lf 168229171789875) (lf 168229171789875)) (node (lf 131405666967751) (lf 1044946175029739594) (lf 131405666967751) (lf 131405666967751)) (node (lf 909355) (lf 1107993268392067094) (lf 909355) (lf 909355))) (node (node (lf 10330573028833030774806) (lf 7526956208386795044880) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8120639513) (lf 9372026965513663807564) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771155) (lf 7453151216593801478158) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040562678857908) (lf 93469494558756) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86441664369572614550798350) (lf 8043537106642709839900) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 1157552657113350158) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195859) (lf 9076689875064563744782) (lf 67626341195859) (lf 67626341195859)) (node (lf 114852675792889672658288700) (lf 115460130095146) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10403029131) (lf 3162419) (lf 134154512400466) (lf 10403029131)) (node (lf 97318390243469) (lf 9298140884738121613342) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270279) (lf 882798996258062378) (lf 14564270279) (lf 14564270279)) (node (lf 2105567) (lf 9003083046053221351444) (lf 2105567) (lf 2105567))) (node (node (lf 14161191059) (lf 3342709) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 9372026952319524274228) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 17248878696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139654084813006) (lf 15570108438) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 102815008792731) (lf 9371765723749927010320) (lf 102815008792731) (lf 102815008792731)) (node (lf 32439015923739) (lf 9372062998708729348180) (lf 32439015923739) (lf 32439015923739)) (node (lf 9002984002601856041108) (lf 1098956382188781582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805995245751) (lf 8781541981979301953572) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 8043600157037493141532) (lf 1351717) (lf 1351717)) (node (lf 1056831) (lf 765700457271476244) (lf 1056831) (lf 1056831)) (node (lf 122610245066907) (lf 135249460641806) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578824415) (lf 9002902918560800620594) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 86321394720907) (lf 3522881) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040468655) (lf 9372080988917983051816) (lf 16040468655) (lf 16040468655)) (node (lf 981897982156300482) (lf 17248436274) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16443580645) (lf 891802890870751254) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108257235091) (lf 3391869) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 9372080996614564446262) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432081) (lf 1126035157578367094) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 7231889373497756303386) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 7822131139562495524888) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 137449759055994) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038939215151126) (lf 8781388847497343172622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360920) (lf 135250937036836) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1026919682362613892) (lf 8043735265026314502172) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 2105521) (lf 1125988427461771284) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 1071938082556788756) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 111063828348996) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1155205) (lf 3408153) (lf 127556637229126) (lf 1155205)) (node (lf 15637881001) (lf 9371729702649489375262) (lf 15637881001) (lf 15637881001)) (node (lf 125908377182341) (lf 1157518573057687578) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523604059) (lf 7453250299084138692628) (lf 8523604059) (lf 8523604059))) (node (node (lf 1171471) (lf 3227987) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 9150548925446248644652) (lf 11879702697) (lf 11879702697)) (node (lf 990906280989769868) (lf 13288874054) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905372803273) (lf 945853783786012694) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 30238650343447) (lf 927848737702264884) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669491) (lf 8855365006862502707272) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972369477) (lf 7748524300655548481548) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028021) (lf 9224317877447106904090) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8117414157133615939724) (lf 6715326497336932417564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 725164211931660302) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 9224173755661961019406) (lf 14564384969) (lf 14564384969)) (node (lf 138005018534075) (lf 7748524317148222898218) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 13490135173) (lf 3260709) (lf 9224317903835385970762) (lf 13490135173)) (node (lf 102266125508746) (lf 9371783745845017919518) (lf 102266125508746) (lf 102266125508746)) (node (lf 57729796874309) (lf 1125988427864424474) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114587295) (lf 111060607123476) (lf 17114587295) (lf 17114587295))) (node (node (lf 927837191354310794) (lf 3539297) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 133602945179827) (lf 9371927869829187059758) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813078204559) (lf 1157559258209747018) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 13288128534) (lf 1957999) (lf 1957999))) (node (node (lf 972878685320454292) (lf 8043483056850111528976) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16711622839) (lf 8855401038958056620110) (lf 16711622839) (lf 16711622839)) (node (lf 134704470319301) (lf 9002677718788222386190) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 9224137738959569895460) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 999903581619609754) (lf 6715398554930970476572) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819325111) (lf 17248141326) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 9002920913168100835342) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245757) (lf 127554758180906) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11476787339) (lf 3309875) (lf 130857453863016) (lf 11476787339)) (node (lf 792728653582860428) (lf 9372080983420424912926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564270277) (lf 1157552658992398378) (lf 14564270277) (lf 14564270277)) (node (lf 2105565) (lf 801725399422943254) (lf 2105565) (lf 2105565))) (node (node (lf 945853788618653843) (lf 3309943) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 64324987412517) (lf 9371783759039157452854) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 17248927854) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 16375513110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 102814874558603) (lf 9371783738148436525072) (lf 102814874558603) (lf 102814874558603)) (node (lf 94905178124558541550600218) (lf 9372062999808240975958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106587207) (lf 7453178238191565750286) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117028513516011702) (lf 7748542328248197529636) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 160532187643941) (lf 7822257242551085383708) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564857) (lf 882794047583322132) (lf 1564857) (lf 1564857)) (node (lf 120410684874907) (lf 9224443971639603740686) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881518900173848766) (lf 9224281861844227407922) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 112710479093899) (lf 3227973) (lf 112710479093899) (lf 112710479093899)) (node (lf 16040452267) (lf 9371729710346070769708) (lf 16040452267) (lf 16040452267)) (node (lf 981897982089117834) (lf 1125997774183022642) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443547813) (lf 1098968476816801814) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339658901) (lf 3506557) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025301) (lf 9371864826031473524794) (lf 134702591025301) (lf 134702591025301)) (node (lf 1522266157846528083) (lf 78074720927756) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577880243) (lf 7305793443383040573466) (lf 16577880243) (lf 16577880243))) (node (node (lf 33537051025421) (lf 6862999526919656341528) (lf 33537051025421) (lf 33537051025421)) (node (lf 7010609527555859234970) (lf 141296639590412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 135804116164807) (lf 6567806580245934718990) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854496202495295672) (lf 9224443983734231646244) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1425576) (lf 9371909845535072895004) (lf 1425576) (lf 1425576)) (node (lf 1630403) (lf 93469293232150) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 6272586620770541846548) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 8781596042767016542276) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 10000375941) (lf 3522841) (lf 134153707094086) (lf 10000375941)) (node (lf 1400875) (lf 6863008537417445982238) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 891801247240732698) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523604047) (lf 7305712375291212873748) (lf 8523604047) (lf 8523604047))) (node (node (lf 43433863553039) (lf 3391829) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 9372080991117006307372) (lf 11879686289) (lf 11879686289)) (node (lf 61028197556295) (lf 1098987171535028294) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117024664621449416) (lf 1098976173398310934) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 3691241495) (lf 981891933633462330) (lf 3691241495) (lf 3691241495)) (node (lf 16577454263) (lf 9371900862525073948744) (lf 16577454263) (lf 16577454263)) (node (lf 64327135158293) (lf 111060070252556) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461493) (lf 137449289236506) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 52228882915351) (lf 7600770212876601507868) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091061) (lf 801729253887852558) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 107761669537806) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663316666) (lf 9076689890457726533674) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 13490266257) (lf 3424553) (lf 134153975529546) (lf 13490266257)) (node (lf 33538124849165) (lf 9371864810638310735902) (lf 33538124849165) (lf 33538124849165)) (node (lf 12101532535098593321028) (lf 1157552658589745188) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 761937) (lf 115458653700116) (lf 761937) (lf 761937))) (node (node (lf 10035389090458612408332) (lf 3408241) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 102816619585683) (lf 9371765743541136310324) (lf 102816619585683) (lf 102816619585683)) (node (lf 131406606491847) (lf 1157552661676752978) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856700463) (lf 1044946171204288534) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 50031738724379) (lf 7526983229984559317008) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416524441) (lf 9371927887421373104206) (lf 12416524441) (lf 12416524441)) (node (lf 119311307415701) (lf 765690004797308942) (lf 119311307415701) (lf 119311307415701)) (node (lf 1684412239320891446) (lf 7453367401470543560740) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 270367) (lf 6862999529118679597084) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 1157559254183215118) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357895706) (lf 8781596013080202592270) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204125884) (lf 137450362978346) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13624500363) (lf 3359035) (lf 135255903092846) (lf 13624500363)) (node (lf 1433647) (lf 7600959370658021179432) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 1157559256062263338) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1777825) (lf 1044919782924828694) (lf 1777825) (lf 1777825))) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 9150512902146787754038) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 17248993398) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991730552880) (lf 1108016358136594454) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120409073901723) (lf 5829873772398985314328) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393267) (lf 9372063014101892137072) (lf 138001394393267) (lf 138001394393267)) (node (lf 65427317907539) (lf 9002704740385986658318) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 9002920925262728740900) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125905692598437) (lf 9150422815860589019164) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548473) (lf 945844442366623764) (lf 1548473) (lf 1548473)) (node (lf 8191345281055680184474) (lf 738671705165316116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056889) (lf 7453376426261984362564) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112710479126669) (lf 3162439) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 9371765739143089799212) (lf 16040583343) (lf 16040583343)) (node (lf 12249052440094493458444) (lf 1157540566109143108) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528037642313) (lf 882798990016725014) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117110136316053) (lf 3506559) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 9371873833230728282170) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120410953392339) (lf 81373255860236) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 7748524308352129875994) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280084) (lf 9371783742546483036184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224218816401005428890) (lf 882794047046451212) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1108007568621101266) (lf 7748398200965493506062) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827377979451) (lf 7748434245155675324458) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57727649128485) (lf 9371927859933582409756) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 108856349040662) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 8781343814799604269076) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 137452107808836) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 13221666949) (lf 3375389) (lf 9076870049835984470086) (lf 13221666949)) (node (lf 1342104577880981547) (lf 7527109338470707314718) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1468220762757857351) (lf 1157540563290570778) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070927) (lf 7453376399873705295892) (lf 14967070927) (lf 14967070927))) (node (node (lf 96217938927759) (lf 3359067) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 7896044228741662457902) (lf 1466419) (lf 1466419)) (node (lf 61029271330887) (lf 1126008769299300422) (lf 61029271330887) (lf 61029271330887)) (node (lf 1117024664621220008) (lf 909834881834975254) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 10256777044239291973655) (lf 1144046259834699888) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 3825639449) (lf 9372081006510169096264) (lf 3825639449) (lf 3825639449)) (node (lf 102762089264516544363790356) (lf 666610811652964366) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618513076) (lf 7305676355290286866468) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 34636696838159) (lf 8855148809891132719132) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341807) (lf 909815644944941070) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 8560181040999756775438) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084829) (lf 111062083518506) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 109962438246532) (lf 3326251) (lf 9224444004624952574026) (lf 109962438246532)) (node (lf 97318390292621) (lf 8043744273325080887326) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 1125990077601628196) (lf 13490512069) (lf 13490512069)) (node (lf 106390194915959185433296928) (lf 130851816718356) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 14027202705) (lf 3506545) (lf 14027202705) (lf 14027202705)) (node (lf 1089973376620331187) (lf 9371864822732938641460) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8191291231262545068174) (lf 1098993768604794962) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735759) (lf 1107996566926999574) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1270064576834273307) (lf 6862963493724590800912) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 67624059232283) (lf 9372081009808703979598) (lf 67624059232283) (lf 67624059232283)) (node (lf 134704470204565) (lf 945833992576483342) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672183) (lf 9224254832549881741348) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1319071) (lf 8043591149838238384156) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 141297176461332) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139083) (lf 127552879132686) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634616894) (lf 9224254840246463135794) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42333143965709) (lf 3408193) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702699) (lf 8855364989270316662824) (lf 11879702699) (lf 11879702699)) (node (lf 1486237360290627659) (lf 882803394304573490) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1990885) (lf 1107970178647539734) (lf 1990885) (lf 1990885))) (node (node (lf 1243039680132513813) (lf 3187075) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 103915996995749) (lf 9371909859828724056118) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948559) (lf 1126030759531855982) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 1126035154961088534) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8043618172539944263826) (lf 7822122132363240767512) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 105015911276715) (lf 88520619204628) (lf 105015911276715) (lf 105015911276715)) (node (lf 65426781003799) (lf 7305649321597894688782) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955257345633878072) (lf 9002956954059747770404) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 125906229502117) (lf 9371846795140289593372) (lf 125906229502117) (lf 125906229502117)) (node (lf 1515697) (lf 17248190484) (lf 1515697) (lf 1515697)) (node (lf 9224371956382669815962) (lf 909808493555531796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105593) (lf 8781541999571487998020) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112711552835717) (lf 3490121) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703087) (lf 9150422824656682041388) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849541) (lf 1098986072023400516) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621361844068098120) (lf 1044928579017981974) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 117110136283269) (lf 878304192388087836) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 9371909862027747311674) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 133605361377491) (lf 1071933684510277644) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 9224263834251578359834) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 103914386186389) (lf 9371909843336049639448) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107771) (lf 17248124940) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 9076563774274997141518) (lf 8120901719) (lf 8120901719)) (node (lf 8523833435) (lf 7453367404769078444074) (lf 8523833435) (lf 8523833435))) (node (node (lf 10920940896786848227364) (lf 6862945487022662680606) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 178126521466949) (lf 2105366) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832804045) (lf 7305649324896429572116) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 7748542346939895201862) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1597579) (lf 3326229) (lf 9224281872839343685702) (lf 1597579)) (node (lf 1450153) (lf 9371720695450234617886) (lf 1450153) (lf 1450153)) (node (lf 125908377247941) (lf 141304022384662) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353181) (lf 9002749779680795328532) (lf 16980353181) (lf 16980353181))) (node (node (lf 7527046286980976582794) (lf 3490125) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703081) (lf 8855364991469339918380) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989769924) (lf 909835985037639750) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136904835899593) (lf 1125993373518610454) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230220957683957892) (lf 878300895061114926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11437260579666835947542) (lf 9372026955618059157562) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 8929206032956583854226) (lf 93467883945996) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576181) (lf 9224281848650087874586) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6936696433977169445004) (lf 6346391615862070296604) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 725160913396727822) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 97866064740366) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140443) (lf 9076680883258471776298) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 11342585989) (lf 3490079) (lf 115462277578826) (lf 11342585989)) (node (lf 837765199746654346) (lf 8855274911780210950174) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1646665) (lf 1098966830100152346) (lf 1646665) (lf 1646665)) (node (lf 14967038111) (lf 9076689878363098628116) (lf 14967038111) (lf 14967038111))) (node (node (lf 927828394321764490) (lf 3473761) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 168229171806259) (lf 7896134300734210031662) (lf 168229171806259) (lf 168229171806259)) (node (lf 114912858267791) (lf 1157552661139882058) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007691) (lf 1126007667169984534) (lf 1007691) (lf 1007691))) (node (node (lf 10330573028833030774804) (lf 5829873768000938803216) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12416639157) (lf 9372062994310682837068) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785989) (lf 7748299121773691174926) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 8781415881189735350308) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614550765582) (lf 9371702679952213475356) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 9529729038) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905947) (lf 9224263827654508593166) (lf 52232909905947) (lf 52232909905947)) (node (lf 14020102025499227422780) (lf 8781596028473365381162) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 11476770955) (lf 3195187) (lf 135254024044626) (lf 11476770955)) (node (lf 103915460010125) (lf 9371927861033094037534) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012103) (lf 891806195512819754) (lf 15638012103) (lf 15638012103)) (node (lf 1826977) (lf 9224443974938138624020) (lf 1826977) (lf 1826977))) (node (node (lf 12013756563) (lf 3162487) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 9372062981116543303732) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465225) (lf 1157559260223012968) (lf 5436465225) (lf 5436465225)) (node (lf 139654084812974) (lf 1071984262045827094) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 120407194837147) (lf 7527109330774125920272) (lf 120407194837147) (lf 120407194837147)) (node (lf 67623924949035) (lf 9372081013107238862932) (lf 67623924949035) (lf 67623924949035)) (node (lf 9003002017000365523092) (lf 1125977980355657742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310192311) (lf 9002902910864219226148) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29140078370853) (lf 9371765730346996776988) (lf 29140078370853) (lf 29140078370853)) (node (lf 466993) (lf 1157518572655034388) (lf 466993) (lf 466993)) (node (lf 138003676356811) (lf 137448483930126) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578824383) (lf 9224263847445717893170) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 95117487743115) (lf 3547567) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403519221903) (lf 6862972516317008347180) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043708269824413548682) (lf 1157555958064201778) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638241477) (lf 909817289648668694) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573461) (lf 7822320309438543102010) (lf 134702322573461) (lf 134702322573461)) (node (lf 16174948553) (lf 1157562559697469558) (lf 16174948553) (lf 16174948553)) (node (lf 16443662515) (lf 7453250302382673575962) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944730714125) (lf 8043492068447412797464) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001260109995) (lf 725157614727577612) (lf 138001260109995) (lf 138001260109995)) (node (lf 119311441748167) (lf 9002749776382260445198) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360888) (lf 137449960325156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1026919682631049348) (lf 9298113862040845713436) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105505) (lf 141297579147286) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 1098959680723664916) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 8781560013969997512772) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1220741) (lf 3424537) (lf 8781695123058330501190) (lf 1220741)) (node (lf 1908905) (lf 6862999530218191224862) (lf 1908905) (lf 1908905)) (node (lf 8412670172896167502018) (lf 801729254693158938) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087583) (lf 93468420816916) (lf 6376087583) (lf 6376087583))) (node (node (lf 2080514063) (lf 3277139) (lf 2080514063) (lf 2080514063)) (node (lf 11879702673) (lf 9371909854331165917228) (lf 11879702673) (lf 11879702673)) (node (lf 990904631520952460) (lf 17248600134) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905372803241) (lf 1044932977064558614) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 47830836387863) (lf 954870335466537012) (lf 47830836387863) (lf 47830836387863)) (node (lf 16577405111) (lf 9150512912042392404040) (lf 16577405111) (lf 16577405111)) (node (lf 51132995625029) (lf 108861046964236) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205941) (lf 130852219371546) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8117414157133615890572) (lf 6862900449926877265948) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091067) (lf 1157509776159227918) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 7305793436785970806798) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663513306) (lf 108863060230186) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 13490266245) (lf 3309861) (lf 127556905664586) (lf 13490266245)) (node (lf 102266259726474) (lf 7822320294045380313118) (lf 102266259726474) (lf 102266259726474)) (node (lf 57730333745221) (lf 1157562553523453978) (lf 57730333745221) (lf 57730333745221)) (node (lf 778329) (lf 8781559987581718446100) (lf 778329) (lf 778329))) (node (node (lf 1187857) (lf 3309929) (lf 1187857) (lf 1187857)) (node (lf 102816485367955) (lf 9372026949020989390894) (lf 102816485367955) (lf 102816485367955)) (node (lf 131406606491851) (lf 1157560357721391178) (lf 131406606491851) (lf 131406606491851)) (node (lf 8523751535) (lf 1071965570347876374) (lf 8523751535) (lf 8523751535))) (node (node (lf 1269787) (lf 9371648630159615164432) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 9150548944137946316878) (lf 12416622761) (lf 12416622761)) (node (lf 117112149942421) (lf 9224038647673139658766) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 7305712384087305895972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140627843104910) (lf 6862972507520915324956) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 1071945231530573838) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 9076707889463073259534) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067049149) (lf 130853293113386) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13624270987) (lf 3326259) (lf 135255500439656) (lf 13624270987)) (node (lf 846773498580123788) (lf 9371729708147047514152) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15638012101) (lf 17248370730) (lf 15638012101) (lf 15638012101)) (node (lf 1810593) (lf 891797393312530454) (lf 1810593) (lf 1810593))) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 9371846809433940754486) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965261) (lf 16375881844) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913457) (lf 16509747222) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120407060603019) (lf 9371864802941729341456) (lf 120407060603019) (lf 120407060603019)) (node (lf 94905178115550791936065562) (lf 9372081014206750490710) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 65426915254355) (lf 8559982882616152113166) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050661371592886) (lf 8560199067492894195748) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 160532187676709) (lf 7896044218846057807900) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564849) (lf 1157532866306408468) (lf 1564849) (lf 1564849)) (node (lf 138003407855771) (lf 9076897040647423164430) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 115460666966066) (lf 2105473) (lf 2105473)))) (node (node (node (lf 112711552835723) (lf 3260741) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904783) (lf 6862999537914772619308) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679437) (lf 1157562555134066738) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 1107975676205760534) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525703317) (lf 3539325) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915996881045) (lf 7896134307331279798330) (lf 103915996881045) (lf 103915996881045)) (node (lf 185823237144659) (lf 9002650696090946486284) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846315731) (lf 7453367395972985421850) (lf 16846315731) (lf 16846315731))) (node (node (lf 51129237069837) (lf 7822230218754297856024) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029098) (lf 1157509776025010188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804653068487) (lf 7231889366900686536718) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 7231925411090868355114) (lf 2056315) (lf 2056315))) (node (node (lf 1491112) (lf 8855419025868775440412) (lf 1491112) (lf 1491112)) (node (lf 1663171) (lf 141299189956630) (lf 1663171) (lf 1663171)) (node (lf 8389369933) (lf 7305604288900155785236) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 9224317900536851087428) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 11074117765) (lf 3244315) (lf 135253218738246) (lf 11074117765)) (node (lf 32438747504683) (lf 8043600158137004769310) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670172895966150788) (lf 909815645750247450) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6375989279) (lf 97866467393556) (lf 6375989279) (lf 6375989279))) (node (node (lf 5301985295) (lf 3424597) (lf 5301985295) (lf 5301985295)) (node (lf 16174686381) (lf 9371756733043346669614) (lf 16174686381) (lf 16174686381)) (node (lf 43435743043599) (lf 1157559257941311558) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621449384) (lf 1107983372787269654) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 5838725143) (lf 1144026468625399884) (lf 5838725143) (lf 5838725143)) (node (lf 1107989974287311026) (lf 9371909869724328706120) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 51132995510293) (lf 9224281840953506480140) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664330421) (lf 9224443978236673507354) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 34636696870927) (lf 7822131141761518780444) (lf 34636696870927) (lf 34636696870927)) (node (lf 12684992669) (lf 882794047180668942) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 8781532962685419290638) (lf 14564368537) (lf 14564368537)) (node (lf 1135045111048782010) (lf 9224263843047671382058) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 13490266265) (lf 3457321) (lf 135253487173706) (lf 13490266265)) (node (lf 11068316686594672508940) (lf 8043708244528061857822) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912455614661) (lf 17248321572) (lf 114912455614661) (lf 114912455614661)) (node (lf 729169) (lf 8781596016378737475604) (lf 729169) (lf 729169))) (node (node (lf 9731956877) (lf 3441009) (lf 9731956877) (lf 9731956877)) (node (lf 133602945163411) (lf 7822257255745224917044) (lf 133602945163411) (lf 133602945163411)) (node (lf 122609439662223) (lf 14094180434) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735119) (lf 13556596758) (lf 8523735119) (lf 8523735119))) (node (node (lf 50031738740763) (lf 8043492064049366286352) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622825) (lf 9150666037728258162766) (lf 16711622825) (lf 16711622825)) (node (lf 134705007206597) (lf 801718802353143822) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684415537855774774) (lf 7748515306650433257508) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 270365) (lf 7527082315773431414812) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 1157560353694859278) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439179) (lf 9002956941965119864846) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 9003083058147849257002) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7453250302387237781643) (lf 3506491) (lf 137454926381166) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 9371846801737359360040) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663051) (lf 1125993376136511530) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 10334978070) (lf 2105553) (lf 2105553))) (node (node (lf 46732801187861) (lf 3473785) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 9371873831031705026614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965201) (lf 16778535034) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161131920359472) (lf 1126030756914511894) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 120409073868947) (lf 6346382606463792283672) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399583387) (lf 9372081028500401651824) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232641470487) (lf 9224065669270903930894) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955258445950943288) (lf 9076707901557701165092) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99517145063557) (lf 9297996768450533867548) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548465) (lf 1157540562887917588) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675162) (lf 765693303332192276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 7748524331441874059332) (lf 1056881) (lf 1056881)))) (node (node (node (lf 112711552868493) (lf 3211591) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452239) (lf 7527109346167288709164) (lf 16040452239) (lf 16040452239)) (node (lf 12249052440094493409292) (lf 1157552660737228868) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66528037642281) (lf 891806189405683734) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 99516339626117) (lf 3539327) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 7896161328929044070458) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211795902611) (lf 765688905285681164) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 8560181047596826542106) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280076) (lf 8855337958876459368472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 891801246301208588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1108004270019068102) (lf 93468018163726) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389615707) (lf 97867943788586) (lf 8389615707) (lf 8389615707))) (node (node (lf 57728185999397) (lf 9372026939125384740892) (lf 57728185999397) (lf 57728185999397)) (node (lf 1459212463857270853) (lf 108860308766742) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853197) (lf 9224065672569438814228) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 9003083072441500418116) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 13221798021) (lf 3391773) (lf 9224444002425929318470) (lf 13221798021)) (node (lf 102816082665643) (lf 7600896314765679738910) (lf 102816082665643) (lf 102816082665643)) (node (lf 118211393167559) (lf 1157552657918656538) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587355) (lf 7748524305053594992660) (lf 17114587355) (lf 17114587355))) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439284441139) (lf 8043618181331607306286) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197523471) (lf 1126008767151816774) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052578913616040) (lf 1044942872669356054) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1253401) (lf 1144052856904466556) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 9150539935839179931724) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632852) (lf 6051198666989325418510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618382004) (lf 7453250307880231714852) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 52228882882575) (lf 9150296715071022415900) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 1157536164438687758) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 108861181181966) (lf 1794139) (lf 1794139)) (node (lf 68727732084797) (lf 8781559999676346351658) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 109962438312068) (lf 3391789) (lf 9224471026222716846154) (lf 109962438312068)) (node (lf 103915460059301) (lf 9371909846634584522782) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035271) (lf 1157562554194542628) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827037) (lf 134150351650836) (lf 1827037) (lf 1827037))) (node (node (lf 7674638256168252850316) (lf 3539313) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1089971177462849682) (lf 7896161325630509187124) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8781587041621250719886) (lf 1157559258746617938) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203907735727) (lf 1126010965704917014) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1270064576834289691) (lf 9371720687753653223440) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 34638576115739) (lf 9298122900026426048596) (lf 34638576115739) (lf 34638576115739)) (node (lf 9003002018649834406084) (lf 1044913185855029262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775308983) (lf 7453376408669798318116) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319069) (lf 9371756723147742019612) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 725164212334313492) (lf 17114325151) (lf 17114325151)) (node (lf 121510733373595) (lf 9224416950041839468558) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186097745982) (lf 7748524321546269409330) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42334217707533) (lf 3440961) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510351) (lf 9150512894450206359592) (lf 97318524510351) (lf 97318524510351)) (node (lf 120410416455883) (lf 909824992068845618) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876163) (lf 1125984577425457174) (lf 1876163) (lf 1876163))) (node (node (lf 10182981059645553180693) (lf 3219847) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 103915996995733) (lf 9371927874227233570870) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027448465) (lf 1157562559160598638) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011328954544) (lf 6272631660065350516762) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 8043618172539944263818) (lf 8043483061248158040088) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001528610995) (lf 141302814277665) (lf 138001528610995) (lf 138001528610995)) (node (lf 52232641372183) (lf 7453223274187839537166) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775554793) (lf 8781695104366632828964) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 810742502202318980) (lf 9371864809538799108124) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1515681) (lf 1098966829697499156) (lf 1515681) (lf 1515681)) (node (lf 1810525) (lf 945837291111366676) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 9002902928456405270596) (lf 2105585) (lf 2105585)))) (node (node (node (lf 112711552966797) (lf 3539273) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288703017) (lf 9297996777246626889772) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 1157559257807093828) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621361844068098088) (lf 11408850966) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 6641530511650192507012) (lf 981891931620196380) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 8855419042361449857082) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 120410953375891) (lf 6272586616372495335436) (lf 120410953375891) (lf 120410953375891)) (node (lf 1675407239156768852) (lf 7748542322750639390746) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 121506572230805) (lf 9372026936926361485336) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094074909) (lf 1098966829160628236) (lf 4094074909) (lf 4094074909)) (node (lf 5973401625) (lf 9224137726864941989902) (lf 5973401625) (lf 5973401625)) (node (lf 8523833403) (lf 8560172049193664806954) (lf 8523833403) (lf 8523833403))) (node (node (lf 11879653541) (lf 8043537107742221467678) (lf 11879653541) (lf 11879653541)) (node (lf 117111747322053) (lf 141303216979990) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 7453223277486374420500) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 111063962566726) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p34228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a640c68adf049d05263ec87df15c21f7457186d10cee294401a8945006e25c401791432282244432b864d07ce0f6c0a48491091a0ffc2008b7d029e29d402d89c7153208de0c681a180a6002a0a7c7d90fbe2b843ee8ae30cee29443ed83e507b6094c0a781d10e4905263ec87df15c2135c3ee8ae30b1206e43ed8ae512221f3c32683e707b6016405a87f70ff21fec3f387e90fd6207c41f88e5101e21844538127024a033c0d089c700fe01b40c58a75001603240638149070a08dc89c8c65159a0d1c3d141a18fb61f6457287cf0c8a0f9c1e985f3070e18f40bb83c9034204bc85246d18fb21f7457187df15c21f6c57287cf198a111c22791410da222dc3f488d3228644fc56c86f90b021d7289fc7d90fba2b8c8a18cc5088e113c3ef8ae122821b4445b87e9106a44fc2c48971006e07ec528514386460c94528803712e144fe6628447089e1f643ef8ae122821b4445b87e911a6203c5b087dd15c61f6c57287cf0ca619343ae875b0dee1bec89f8549156a049407a89708da31f643ef8ae10f9e195c32686450dae1b4426784c909ae1ab45688ad7128a124405b84c2a2830a1c1448a51006a251289fc7270fb2194c3228cc5088e323c2bc856315b944f614484d7016944ee1c087a8a2731f643ee8ae30fb62b94329864d0dee1be42a18ad8a26f0e1c2f9875d0f5244d6468913391ce2392898c6f90b0217ac3ae90eb8a3e43ac468512f8fba1f7c34b4c55905e30fe44f887094331a54663414f8fb61f6457287dd15c62b6437c87df15c219d4567867714a200dc21e8a1918aa30fc082814e902b1fbc40a512d90d223744634be397c61d545ec512b826a44a63bd8c2ea24717cc0bc50bb818e002a65fd0bb11a1325e6278b7d046630da0a7c7d907b619341f3818f138e2e045f08167029e30a2635c00f001531565c087d91532271c62a8c2902ce2f840628c96953319341f383db18d528663ec864d07ce0f6c54c8a19138e31ae0c780c1031928663ec864507ce0f4c50c8acd18aa30a409890a498ab1f6432983e707c20f6c06380c105f204b45f08ab501a225c250cc7d90c8a0f9c1e99123185230040d68a19032207c41358bb495332e043ec89110cae19341f383e507b6053c614818d138e3154005804d176a442c05f8a19128a04c402d8091159a29d410f8a9898ab053c6148b810fb219341ed83e7031a271c0b3800f17c1053e3ec89110c9a0f9c1f083db029e2f840c789c72252002c0088c3b05fe315455a82cb18d60aee1b282ba98ab31545c087d907ca0f6c65f8c3aa2532e043ec865707ce0f941ed8051009602fc0f789450406016c1248a74829f04bc3ec87db15ca2d8c3e780cf029e271c893c5f3070e44960ba8ce390461fb447687a895bf0144005414f801e1f6c3ec8ae51222002c0a6814f159a2b7c3bd879519c532fe124823314e9325e6008cbf0fb2194c3228c970ae6156c56e51238fb2194c32683e707c2052406480c1138e04b42a18be112e2034c56c51218192002a88fc6f106d2031c161511d9942125466f42e58cda1b9c172511b868e422288cc04b0015445e16981cea22b1f64314865aa2271a3c3b651118faa15f4304863ca21f0fb4212510da1da05e2885c3d30c8a06ba0a6c14d0292002a478c63d0f7a23c44505103837e17ec88150f7a1ee1752884c66903c9441e3718662a20b0a2c12751038c3a196a0afc5930a8505760af800502b91b7e3ef84e70dbd4406322864707d143fe3748316a1fb1f7c36f50fb88be12f287cc85d079143de28185050dde176287ac3eb082943a687483c8a1e71b843a550f18fde22b2877c7e911a543b631e881f11ce228a875c8e7112922a63f688a90c79221e4558886a1d3216c478c8f311e1439e22f85d4a1cb239c42850e3827e223440bc8cb102d3dbe1a48f6ea1c3199c20a50df86be1bc418882bca1bb14f417b50db86be0c4437882c2a1b31a4c3b64c3f85260e440e88248987b30f461f83e8a1af1ba433150d587220a4c1f441a9837a06a2869c7c70d8d43461d6836ca19f0ba410081e4a19b1aac7074bc7978a2f1c1f450cb8de2198a864c3872179431e1f7846ca18b155c2a8863ca1871f043a850c191e6215285fc367045d42f63e985f3079205e442e90bb91ce207a85cc7d70daa0f2445c88bb10c142de47388b491c3232c47050b58cda198a859c6ed0cc542c632283e707a6054c0d650af8c9a191406580c70bad42b632b864d0016004c41ec00d09211f963f2883ca157004c00550a98036002a853c7df0fb21b12440c8cb110142960d68a1890631f9441850a388de0ff2850c3ef003211fc20b509f8fc220a40e7509d8a22426e278909987fa425e8398888a12b0074005509381fa03ac005480191ba200209ec16702794246152908fa10e13c2846c89f1121223e458888ea11710ec34a508989e60a9c843c891113e2132842c0d517c1420e0b380dca1030314005507f859a41e483ec1cf108a41ee46e8828a0f30b3415250778fba1f6c298871a909722c442550758e5a2cea172c7dd0fb60b9438e5069803241a2839c8dd10d141c63ee87d90ada1d22837c043016e02a2836c0cb058541ae00690698086002a43bc8df10ed419e6128cab0b5e32ea832c5730e91418e3ef87d904da1b1a830c6a5189d417e189874aa0bb195c329841f08a9) (ReplayFast.packedGroup 6 0x3f20a2c7d90fb62ca43e78a4b146a05140a38aed16460d042f287a494971f6448b839f14952b363ee87d9164e0c7c3ed8b2907021f7c59282890376245c3e7885d079205340058aed02820e7c51a4ac78fba1f645938589063e1f6c59483810fbe2c9426b82890376075c02c81c50f9e19141f383d305b221443f387f7101a21740588123079202340ce81b11469075e0e287dd0fb22c9c3ed8b290fbe2c9432683e707b62b1c33a86771616296401a894f03ae06ec56681d1157a0e04568818f13be0c7c01b897b0b12034409382d921ca2032568c7dd0fb22c9c18f87db16520e043ef8b250cee296433a8b0b019e0b6442887e7101a00dc4bd8acf8b12049a566c1d70fb21f7459387df164a2b1c33a8b0b0cee296401a894f0c9a0f9c1ed8a8516fa334402d866d13be063c179801b03cd075e3ec87dd164e1f7c5928ac70cea2c2c33b8a59006a253c3ed8b290c9a0f9c1ed86fb0df22af459081d103ae2a1449c89df01f6063a563ccc50cd21f743ef86970426331255ac6690fbe1f741028696952f1bec55e4a758192150a527c3f918aa072a525c14d15d928fe3ee87d9164e1f6c59483e107b61bdc37d86f9157a2c8417f80cf01f603d44ef897b036e17cc1c381790b120c9451dc12711cf207c473880c941b1fac45c49c78ede1f643ed8b290c9a19141ed83d306e61764576877b164526fe2c4913683b70f941ed89bf03b6003412949bf8cae0f9c1f283db001624ec0e8803d00ce02fc026824e92770f941ed8253008e092a49cc1650462016c0458b7c8da31f7c3ee8697006e1a5234fc7df0fba331c61d827d84261a7204ec0fd021a1a7c06783190fbe1f743ed87d90f9e19341f383db013a1bdc13e8a4d1492292c33a91370eba268c469818f0fd222dc36b82830512281c039893884fb027437b80fd021a1a7c21381130da2033c18c86530c8a0f9c1e981b1035a09f449d8709138e031c1618155141a26fc28485790c8a0f4c1f381b10842028c0f84a0d8fba1f643a549c78fba1f641f083db05ea00443a5804b0da244844dfc7df0fba1f643e786530c9a19142a0857507e62d2c5a6867512e31d7421a88d7128722ec43d493b884e03f43ef87dd0fb61f64329864512761c7437086e50dce1a542ba8b4b169a19d46308305199124ee3ee87d90ca6193432e866b0e96150466a80c9060a0afc632427d8dee03f408980cf06321f743ed893b04fa1c96392865d0e3d24ee3ef87dd0fb61f643e780d316862d1c5a28675226d09f6213888307a619141f381ad0fbe1f743ec83e107b609f417a86e7018e0b0c0a28cc513ee19d44fc427d884e220c3ef87dd0fb61f6432986450cda1c6c37086e50aea2d2c4a28b4c813b03f4086869f0226033c32283e707a609f449d809d036124ee3ee87db0fb229345258a3b12231be4668409d81fa033c08681130d3e09f43ec864507ce0f841ed83d3035a0274063814105f224444f480d11585244606a80d3137d02761e9864507ce06b402580fd019e044c36883e107b602740a482fe8da31f64329864507da0fc42b9891a813b03f4067810d02261a7c13e83d30c8a0f9c0d686d106321f743ec809d168a0354563409d819e1f643e786530c8a19d4668809d0dae22dc3f4887911a610d4219875b0a361064393857916811b4602580cf0fbe1f6432683e707c20f6c48e8b4301aa034c56289f705fe063c0a0801700151a7e3ef87d90c8a0f9c1e984d309aa131c52489511672027c0d8427d8ca619342a483eb0a861f7c3ec86570c8a0f9c1f283d30da209f40d88a3f149213dc1418289140e24e405f806708ef0034005427d8ca619342a483eb0a861f7c3ec8477147e292427b827d0512283449c8099215511de329864d0a921a7c2a1409d8fb61f6413e8283050e0a2423b86fb12a6027455844778fb20f841ed8911013a250c49f8477127524463ec83e107b62a5c5368477149d1b461f9864507ce0f4c368869f03611b463ef87dd0fb21f3c5248a4b0cea10d436b887911aa22da34fc64507ce0f4c0d6804b01920fac85541498022002a07ec7df0fba1f643e786530c9a2b845718149159e134c2c2867515a21b444e3897103720c9407e8a7505061b5c45b87e9101e21e40938ad9086903f63ec86d115a21f7c57087dd15c6052456786750fb62b9448883e507c20f6c56686fb156a331434f82ff0496094c07580fd15bb011c005469f8fbe1f740ee81d10d3d2b661f98a51819e15224e3cad10fb21f745718a5115ae03d40778ab5138e0c7c56c4a5195a21f643ee8ae30fb62b9437d8ab501ea2b5a368c7df0fba05243688a5095b31f643ef8ae10fba2b8c0a48acf0cea16143ed8ae50f9e44da56bc65307ce0f840964ad18fb61f6457287dd15c62b6437c8acd829229444418cd094a31f643ef8ae102922b3c3ee8ae3128b19d466248838fbe1f74368c6650d2912663ee87db07c20f6c33587250e36105c373801d003e0bd223bc1d105fd01f603e800a829f012400541498fb21f7c57087dd15c61b4433b8a510ce61f6c57287cf2282450c01b8035005e25c44a281b90b12135c0a48ad10bde053c02c80b50fee1fe43fd87fd0fce1fa43f587ed1106203c45388bd08ee11d4092863d0da60fcc24c8ad720ba2b743a7856119a9053e3ec89110c9a0f9c1f283db16fa017402f89c714ea)) (q (ReplayFast.packedGroup 6 0x32e46328b210ae233542ac891a85ab0b54298850b197231945718ae116431f743ed87d90dc21d243a5871d0a960c041628b0b89de2bb684382a295c714c465c8c650a161f743ed87d90cba2b8c0608c2315c21d243a5854b060213bc44887e3109a0a9c19d83490f223362571ccb9001e002c63287dd0fb61f645fe8ae10e921d2c2a5830109de22443f1884d054e008419d8bad0f22013466c8347189d2b865fe8c6507c20f4c18b8cd5060a03f216ac2d50a62142c24c86530c8a1b9c17380c3057e0c04189857519aa108c63d8cb917fa109c2ae8737225a0fea56cc045221524ee49d800a85ab126432b865305aa1154438c66510a90b5624c88710a621f743ec86530c8a0b5432e866518f6323c662842b20ca2b4216ac4990fba1f6c38e86e115a231ec647842b05a921c6298850b001e0bcc07a803f03e60b1463d8c8f197230dc0e68829105e1f843f1888910e213bc20d83fa89330fac24c4ad18c8a194c2b887d9162e2b366478cb90ab23352563c5b10b5a308c654805308d52af63ee87db0dce0b9c38e4a978b5a446a542c67b14c5296633681e494af19dc52b4a4b8fba1f6c07780ed0e4928fe4c0872d12f924e63968b4a922f1f743ed87d916b21cb45a748698fba1f6c07480e70e49126629e8498869f04343968c0283af1bec8424145828a1f743ec8b270fb62ca41f083db069e075c17b8a9719a1075e43481f31272075a441c6650d2d21a60a28c3703ae1f6448b87dd164e1f6c594886916421be466887250932220c1628c7b084e277c1fc4869869e31940a28c3703ae1f643ee8b270fb62ca42858a3f18f60ff450c8869058a1bec16587e119a22f7442288890cca1c7429886e10dc632e466a8cd909de13c4396877b054d28fe1a78c65028a30dc3ee87d9164e1f6c59489c7157a1bec1658cd10a7a2f724e3c3e107b6437417a434f828a30dc11c8059069e075c3ec89170fba1f6c51f8cd10cca1b9c38e871b058a142c4e381f3143231ec51ac44f082528661fe89df98aa07324e3c1d7028a08e402c8a3f19a224e6332912e90ab1f7c3ee820f0d2d08e61a781450fb2245c32683e707ca0f6c1298a85192e21544a789390472277a42ac1450fb20f6c1f28253150a325c0eb865707ce02fc41fc20f0fdf09ac0f6434f83ae05143ec87df0fba19341f383e507b600341298a8516fa003c0c789df00b6253c01380290d390b663f787fe83af05141f283db03ae094c00687d905b205140eb893b122e002a16cc7dd0fb22c9c3ef8b2505b2296433b8b5f050e0c8c1ed83e5028a075c12980590fb62ca432283e707a6000c41f834f019e030460f8bf9035a28d40c990c913be01cc0708038869f1f743ec8b270fbe2c9416c8a590cee31840a28c3507c20f6c5ec82f5069d20fe00187dd0fb22c9c3ef8b2505b2296433b814503ae24ec1ed83e504a6193432283e707a6030c063818b183e2fe40d689c701050b660a281d712760f6c1f282530fb2245c3ee8b270fbe2c9432283e707a6003400582d9161619d441f8c1f10aa31840618ad717f206b401d89c7946a02dc4bdc1911749215641f87dd0fb22c9c3ef8b2503ae05141f283e105b22c2c33a8b5f09a616141ed8253001a24ec48b800b00b21f6c59487cf0c8a0f9c1e9829d10aa0bd407180cf01d6039c01d8b2113be2fe40d680b70bda0e1c8868a35033e2e9242ac14507b60f940eb825300b228fc3ee87d9164e1f7c59282d9161619d46638b5f186a1614006893b122e002c3ed8b290f9e2af43928381063e0b2c3ae8bd911a203a43f389df103e448a41fc1450fba1f6459387df164a075c1f283e105b22c2c33a8c3507b6094c006893b122e002c06080c717b20bd4630834f85962af216cc3db07ca0514129800d12761f6448b800b00b228fc12582150fba2c9c3ed8b290fbe2c943e7864d07ce0f841e98035006e253c041897b03760a2426b80b50b120c943fa87f90fe21fa442a880f11a6049c3ac80cf0e4e062c09780c7029a052c17a831715da2c8c55e80fd06fa0a7c3bd834e83af05143ec89170fba2c9c3ef8b250c9a0f9c1ed8a85198a19d433b8b0b14b200d4017894f1272277c0eb8c9704732a6456f818c83af1f7c3ec8b25129e135c3ed8b29150a2d841c28283028a1f3c02c8085147e02d40238049008a1fdc4e387e711ca1e8a0a2c7d90fba2c9c3ef8b2503ae005c0a28a590cee08e40f18669198908e63ee87d9164e1f7c592814514b219dc66287dd047207743ef81450d2d08e63ee87d9164e1f7c592814514b219dc0eb80170fb62ca455e81e50df619b43348cc6828b075c00b8059038a1f6448b87dd164e1f6c59487df164a1f3c0a28b0b0b0a134c33a8239150a07440ea8abd08261bec1c0831f0eba23443f3885105b2033c50c83418fba1f6c329864d0e3a1c94372854085ab1f7c3ee8695198908e6141838504721b5c85b883e828b075c02c81c50fb21f6c59487df164a00d44a781bb0512135c05a87f70fce20fc0a28abd03a22a141c28238828b1f6401b897b006a253c3ee8b270fb62ca437d8144828f032c00541458fba1f64593831f0fb62ca41c087df164a0a240dd81d7002e071448b87cf0c9a0f9c1f083db07a6162456380cf01a2277c0c58045159a1f9c42888e505aa0a740a283c910be1fa446987590e4e0534576829f062e) (ReplayFast.packedGroup 6 0x21c417f90c9019e2fbc005804500921f845a180fb13ee0e1c41447e18fb61f643ef8b570fba2d543e7864d0c8a1be48988c29195a13ac2d785d516a101ce3ef87dd07c20f6c3f08073156a220c17b47eb902207e645d883680e71f843ec87df001a1f745aa87f712fe0c942c480590fb62d5c48e83e107b600e40f781f90dee1fac17a866d03c601cc4fb85f3070e20a40698b430e131c243314829837222423f5c7d90fba1f7c5aa87f712fe16240dc87cf07c20f4c067882883f31f643ef87e114c632fc52487dd16aa1fdc4bf83250b1206e41f083db05f20bdc06781c5024e2fac40891390fd62a4c41b827f03f144e63ef87d903de32fc52487f712fe24740ee8bfd021e2d2c5f9c7450cc52fbe3ed87d90fbe2d5c2f985eb13ee03ec5a147e187c21f841ed820305ed2fae1f083d3062e03f40868c0117f21d546014a198ada0c5a3f0d139019e07cc16287d90fbe32fc52487dd16aa1fdc4bf858903721f3c1f083d30dee0bcc16a846f22761f8408680fd10530c5c3938b228fc31f643ee87df16aa0c942c481b90fb62d5c3e7812317de2fac5f9880d102628643f387ed039a17ac44a88d91052147c3ac87e109d61c9c4228939054544ee3ec87df197e29243fb897f0fba1f6c1f083d30cd6271c89b871b0dc20c5c07e810d127144e61f083db04060bd2879c7dd0fb243ca49cc7d90fba1f7c5aa86530c8a300c2ba8938a26f1f743ed852d0dca1c6a876c8d5101d42de3ed87d90fbe2d5c3ee8b550ca619341f083db216d32fe56c87d90fbe247465f84770c8a0f9c1e980c7035932fe1f083d321da0c5c56c87d90fbe247465f8476a25f1f743ed86530c9a075c2a08724997f1f643ef891d15b20f4c32283e7035a44b409787270fba2d543fb897f064a16240dc80590fb62d5c3e78141019227dc0eb85f3070e1bdc0bb8cbf0eb144b600a80c1001543b656c87d90fbe1fdc4bf891d0fba43b43a586e10dd6075c00a800b0182446a0ebc7db0fb21f7c5ab87dd16aa194c32683e107b60be42a181d6a1db03f456c87d90fbe2474876847691cf27dc2f980d115a2239c091512390be0f22876c7d90fba1f7c5aa86530c8a0f9c1e990ed0e5a2d2c2ba80c903592b661f3804315b143b63ec87df0fee25fc329864522360324601857521d9446e32283e707a606b20a0c64d07ce0f6c0a0818aa21b0dc458350ed82262d2a872c7df0fb219141f383e107b60f4c17a82ab018e03f40d6810d1491437608680fca1930f841ed82f701860bfa85bc54905fe075e5a181d7158942963ef87d90d8d421606582f8a0ef06e409380b518ab203c46a87f896c706e446988d90fd21fb43fc885f102602c41e4819d0245292e5a180fb1589244632b864d05aa41dc335848690bb1f6c3ec87df16ae1f745aa86f90df62d0c07a8ac4860f1f6c3ec87df16ae0e1c2f981b70f9e193432283a3060e05dc40e88230fe21fb441288ed03461e94307876f0bb22d42183c3a30fb21f743ef8b5506361f6c5ab83870be61f3c326864507b60f4c099813116a22c1c2ec836d0ede0a743d2830711c6214e47988528fef003402c87df0fb224743fb800b07ce0f84329812d019e1f6c3ec87df16ae1f745aa87cf0c9a19141e980c1018a039407180e1035a2d0c562872513ee29242f586f907022d8c5688c29104604cc3f68b5111da20ce2eb876f0f491fde1f383e10ca604b406787db0fb21f7c5ab87dd16aa19141e98043036229243fb89f701de292c4888b428fef06d4022804700b21f6c3ec87df16ae1f745aa87cf07b617cc1c38ad1103e1f9c419885d0fee2a4c62a8a63064609fc1e483a3073e03f458390d1055207e40e38ac498ab1f643ef803700622c644a8828118a91fde3ed87d90fbe2d5c2f981b500b22b4440f87e70fee011c1f283db00ce01bc4a8814509a202d41428a630406092a62ac4d5036e2d1261dc6570c9a2c940248486968b1fdc05a4b27a1da05da592c7df0fb2195c32683e707ca0f6c2448463009e014c2308b51017e06348858b3912a227dc524809302662e3a591c3250eb2049c46c8b1b9156204a58ac04f00152b8e060911895a30e1c0bc4ac7818a1412542c6fb2275295e18f875c92371f7c3ec891b0cea2a1248dc7df0fb2295c58c48758bd2228211bc64d07ce0f6c11b81008fc71fac3fd45e991e6209224ec6530c8a03142b944998fb61f643ee8b59168e160448f84cf19a21f3c32b86530c8a31ec1fa8511163a32e422a80c50ce6215432e868b0a0a299414383230dae22dc3f488d30eb61c9c2bc42d5819e05143ef87dd0fb61f643e786570ca6191437b8499001e0b5439282c505e6246c571865d0cca31ec5b08c37198a1f8c647845508562c5458d8b19163a17a42c084cf0cee073441487e110ea1274541893b018a4194568449d85060e143d488e511d21f9c3f488a3116a225c31e86d30a3e12742a9841c8fc72b8c32e82d50fb61f7439282e70fc641c45704891824e239c0bc47e395c6197416a891b0fb61f7439282e7058a1f6465c8c6515c21d243a5854b06020a8c42687e3112213cc2cf878f158e336246fc8471193237c4644ae385aa1f6c3ee872505ce1c6c3708ae095a331ec3ec86570ca619142b88acd168211541fa8ad092371f743ed865f0cc21c6a16ac7d90ca61914285853105aa0fb432f8abd191e))) (q (q (ReplayFast.packedGroup 6 0x247400548338fb21f7c1e9864500e60f9c0d68a490fb62d5c48e87dd16aa1f3c329864d0b120c94087810d169603f427a85750bae1c9c3a2876f0cc620cc37b86fb0a7e2b1433782a9138d20ce1c385f30f4a203689a875885af1f643ef83d30c8a01cc1f381ad149204c458381950fb62d5c1c385f30fba2d543e7865307b60b5c1b8876f0b96033406784c7168603ac0728ac512fe1bec18f8589021e1e945a588e50aea14863f3872711a21d62263c7db0fb21f7c5ab83870be606dc03587dd16aa1f3c37c85810f4a239447488ed0fce1fa43f6880d1146225c411863d0a422b44239823908be2ce426584c712a22c6401a803314c625fc1918126869f1f643ef83d30c8a01cc1f381ad149204c458381b70fb62d5c3ee8b550f9e194c1f08011069e2d0c37c8581001e04b44bf8013021a034c59190b701fa1c9c39282a9062d0d3e3ec87df07a619141f381ad149201ac32b86530c9a0d3c079801d12fe043c5a584f5081b14fc24882d4869f1f643ef83d30c8a0f9c0d68a490fba1f6c329864d07c20f6c096897f021e2d2c27a85d70a8215d42a186e906ce103417a871c85af1f7c3ec865307ce0f8415a80c301fa04b416b4307870e17cc3e7864d0c8a1bdc335913710650b5e086897e80e71f643ef806b07b60f9416b82531526193432b8307091a01cc3f388e50fb62d5c1c385f3123a1f745aa87cf150a1ea464b8ac50dee015486490ac860f0b5c03587df0fb20f941ed814504a62a4c0308b7c85af0c1c03987e7112a1f6c3ec87df16ae17cc03587dd16aa195c32682d709220fcc1ff8b430df216041a785208bd7015400542d780e61f9c2f58145002201ac3ef87d90fb62d5c3ee8b550ca619341f083db05ae1bdc37d8ac510a2033c2a182f901961fde5be806b0fbe1f6448e865707ce0f941ed805d00c21fda428c7d90fbe1f6c5ab87dd16aa0b5c37d8ac500e61f9c2f581450022207c2f981b700d6247432b83e707ca0f6c5688bbd00ba018407587f792a22a4c05f824f0fc3013400541d78fb61f643ef81d68bd723943ed87d90fbe2d5c1c385f30fba2d543e785ea869f034c1a745eb96861be43d444158cde1052183c203060d0d3e4bf83e707c2033c329812c860f1f7c3ec87dd16aa246c34e8bf885af1f7c3ec80730fce23943ed81d796ae0e1c2f987cf0f5101ce3ec87df036e1f745aa880d00e625fc2c48325024901ce3ec87df00e62b14468891d0fba2d543ed865307ce0f841e9812d01c6217400780f518022d0c17382f305aa16040eb831b01fa0c5c00586e1187619ac38d41d787ce0f84329812d10ba01ac5b683e507b61f643ee87df16aa1f3c3ae81d712a2016c1298a9283af00c4019891a80e71f643ee87df16aa2034039897f0ca60f9c1f0812d0fb61f643ef8b570fba2d5437d82c500d62474600800f0e4a0b5429e80e5164a002a039c31f036e1624068812280d71f6c3ec87df16ae1f745aa80590fee25fc0dc8589064a01ac562807311ce01cc00687d90fbe32fc52487f712fe06e448e864d07ce0f6c16b818b025e01140a681d700162c1c471814b073e1fc45a888250c1e068a16bc0730fb61f643ef8b570fba2d540358ac50df6003448e8307001621a460041d78fb61f643ef8b570fba2d540358ac50df60e04006891d0f9e01140a6800b160e052c5a885e50ef61e92039c7db0fb21f7c5ab87dd16aa01ac56286fb001a32fc52487f712fe0c942c48059123a1f3c1f083d3021e04345a580fd00e60c5c39387450eb223443f3881f069e27dc16b804502f6002c06481d7225e19ac38e434f837217cc0688ad085af1f643ee87df16aa1fdc4bf83250b121f3c3ed8b5700d62b1437d8cbf1492043407e83e107a601cc18b87270eb223443f388e510a20e04006891d0c9a0f9c1ed818b019e0b5c183800b10d203a46148b430bd61e943b7834922190c1e3ed87d90fbe2d5c3ee8b5500d62b1437d806d05aa3342039c7df0fb21fdc4bf8cbf1492043c5a587db16ae1f745aa806b158a1bec006891d0ca6193432283e707b613442ba80cb0de6002c0218045009201cc4fb818b12223342039c16501a203fc5e08191171101ae00687d90fbe32fc52487dd16aa1fdc4bf83250b1201643ed8b57123a194c326864507ce0f6c039806b09a20d3c17286e70fc2002c022818b13ee17cc1c3882901a62d0c183810f021a2d2c07e857509ea0aa45a88793160e220e0999128860f1f643ef83db00d619341f3800d123a1fdc4bf807309a20d3c17287e1001601140c589f70092011c37b8cbf1492016418380fd05522f9c0988b068fc3032c15590e5127203f21a7c073001a1f643ef8cbf14921fdc4bf891d069e1f8400582ab21ba30023f0c7d90fbe32fc5248043008a2ed4614819118010d3e03984d100d61f8400687d90fbe32fc52487f712fe1f6c5ab891d0fba2d54329864d07ce0f6c37c8b430a86032c0058045031627dc441813102662c1c5a882a909ea03f41a78b4a9107307c3aa8c2a90e32f8c5f044d18fba1f6418986ed0e9501ae039800d0fb21f743ef8b550fee25fc1928589037201643ed8b57123a033c0618bef0016049c406880f0fce1fa440f87f915a227dc035806500da2a4c4a881450502134405a47e1801a1f643ee87df16aa1fdc4bf83250b1201643ed8b57123a0f841ed8673156a) (ReplayFast.packedGroup 6 0x2fc32683db031a1f64246814505aa10345be8175125d10366118b7d02ce2f721a7c7db0fb227ec3e7864d0c8a1ea43d185e50ede17644fa4307887a00f2158c1350262291a11cc2b100aa191432b8221214a1304111864d07b60f9c079818d07da07c421281ed0602152c183866b226e198c2ea86e30dce08e41a78c2519be319c8338cbb069242221a7c06b0fb21ad46118cd9195216cc59a43078cae193424482d505ae07540e8834085af0f941ed825285630f941ed824e84731f644d987db0fb22ac4556912b154503ce32b864d07ce0f941ed80530096014405f809f031e03cc0ebc1450fb20f941ed8b7d049e05d44978061127d05d602e805f135503ce32680530561027e32b864d091a0b52039c43d007501ae1ed806b0c9a0f9c3ec87df00e627dc0c7809f05aa003c0c68a99123a195c00580530919027e66883db00d619341f387d90fbe01cc4fb818f0fb62d5c3ee8b550df21bec525407380e601ac32b864d047206dc3ed87d90fbe2d5c2f9838701e62d0c0ba81d702ee027c4bf87dd16aa1624192834f01a22b14035865707ce0f941ed805d00c2254454980bf049e094c0e887ee8563195c24641d780e601ac32b864d03ae08e6246823883af1f6c3ec87df16ae17cc1c380f3168605d404f897f0fba2d542c48325069e033c329864d03ae1bdc2a180d1158a0f841ed82f901961524009806b0fed075e41187ed11da075a04fc1750fb61f643ef8b57070e17cc0db87cf0ca60f9c1f0812d10ba027a0bac07300d61f7c3ec86570ca6193432283e707c20f4c09781ad149204c40998b0716a217642ea878d106625fc096885d122214bc5c08c7f195a1224238814481e701cc3ed87d90fbe2d5c1c385f30fba2d543e786530c9a19141f383e107a61be42c080f3025e06b4524813316a217642ea876f09d61e9447487e9112e147c06780d305ad03ce3ec87dd0fbe2d543ed8b570df20e1c2f981b70f9e194c1f383e102ea25fc096809f819e4492039c7db0fb21f7c5ab83870be61f745aa865307ce0f84079812f00e62d0c0ba897f025a030404f41758b0206dc19280d3060d027e3ec87df01e6014c48e8c6a80e703cc3ef87d9013e2d442e6805300e601ac32b86530c9a05d4158840d0a810ac63ef87d9123a42aa0bac5cd0ba21f7c3ec891d0ca619341f383e107a642bc06090b1025a15042a18a4912fe19ac086810f01fa2d2c5f98316813f03cc02987d90fbe2474329864507ce0f4c2cf81750c5e18c4305860f0c122ce45248b4b0362023404f80a3095a254455785730af209ec06486eb0e4e002c28381b70fb21f743ef8b550f9e194c32683e707c2003c00980b3025a15243fc897f0dee1fa419288d30eb105d62cf80f300a605943ed87d90fbe2d5c1588b0702c21dec06381748563167c0798053025e01cc0b2806b0fbe1f6448e86530c8a0f9c1f083d3098e1484063815b03621c24096846312fe03440698ac516860aa415880fd02262d2c3ee87d90cae194c32686450e9615e425684670842002c20284908e13167c0798053098e148406383650fb21f7c035891d07ca0f6c1278a930016006c64b452181e6014c097816500d61f7c3ec891d0c8a0f9c1f283db07a60dbc863852108c603040ad81b1014608ac005801b04a5118e3ef87d90ca60f9c1f0812d08c625fa290c7df0fb2247432983e707c20f6c067812d12fe03440698ac516860bd417c866d0e1105d6079812f08ae1f6c3ec87df16ae0e1c2f981b70fba2d543e783e107b616d444e87f1103a238c0ba87a5019e1bdc37d82f91589131e2cf80f3025e115c03987db0fb21f7c5ab83870be606dc329864507ce0f841e9876f06d216d43c7889d0dd21bbc3f883170aea207407e8b4b02ea044c06782d7825a25fa079c45700e61f7c3ed87d90c8a0f9c1f083d3035a29240798b5102660b5c4bf810d01fa118c0688ac5098e30bc3ca878f055243fa263c7db0fb21f7c5ab83db07a61dbc3bd8b0705520dc2231c7d90fba1f7c5aa83250b121f6c5ab83870be60d3e0db8307947605d216bc7d90fbe0f4c32283e7035a292430781330fb62d5c1c385f3036e01ac32b86530c9a0f841ed812d019e21740ba8c29103a0b543f8889d0b6a1dbc3bd8b0709220dc43358abc81e71f6c3ec87df16ae0e1c2f981b700d6195c329864d07ce0f8407982d712fe04b4067885d02ea30a441182d50fda23b4183849085af03cc3ec87df07a6191403983e7035a29243ed8b570fba2d54329864d021e04345a580fd05ae0d3c5a184f50bae15d43a28790869f0c942c483870be606dc3ee87db0f9e0f841e9850b0df2034c614817517821c94173881f0a420c5a16bc0730fb21f7c1e9864507ce06b4524810d021e1f745aa858901e6167c3ed8b57070e17cc0db833b10662d0c37c80d3185205d45e0872505ce208460887e92112225c28f40f38fb21f7c1e9864500e60f9c0d68a49123a0f6c0ca8131160e0b5c0798b4308c625fc06984c70ede0dcc02a834f0015118e3ef87d901e62d0c1e9864500e60f9c0d68a4902622c1c0ca865307c20f6c096800f019e214426380550ede0dca079c7d90fbe0f4c32283e7035a29240988b070ca60f84419897f025a1f643ef83d30c8a01cc1f381ad149204c4583883312fe064442e80f310a2013c23182d51769214616b87d90fbe)) (q (ReplayFast.packedGroup 6 0x195c32680eb0a7a1242075c06f0f261f743ed87d907ce195c326864507ca0f6c1e987250e360bcc372824901d60154028804d044608842ea818d017e06bc1588ab112a629340488b8e81d701bc3ee87930fb61c6c55e80ea81c7038c078800a81d7191437286e10fb61f6448f83e707a605d4526800f001603040d6406f85aa033c37b87db0fb21f745ac891f00d60f9c32283d300b20054037807700fe254c4fd828909ae048400580c5018606b452681750dc203ac5a3871f0b02038c4c1832520ed03ae06180c502ea1c9c03584d70512033c3ed87d90fba2d643e780eb01ca2b244c1831f06fe16245b18758846b1b840bcc6650cc504863ec87db05aa01bc48f912c81e7024c526406d85aa027402c83ed013e0484024806d00d203cc0bc82d50fbe1f7432b864d0cca1a5421d848682f333143ed87d90fba2d6416a806b0cae193433a8b1d087a121a079c6f700d61f6407989ab125e0a0c1c281bb09ae0d3c47287e7168903ce06786f70f9e06dc1c380f282430fb437b809d013e005406780590fb61f643e7864d0c8a0f9c1ed83d3001621a406280c3010206b40908a9513560e1c0db85f302f2208c3f688ed0f4a1dbc1b885d708cd048604e8059024105d63ed87d90fba2d64329864507c20f4c2ba8317169e03f439681191805051613580ac82430f4c32283e7035a1f743ed87d915c2308c6328cb90dc21d2c3a483010a9604844fd8a4d026604c48444121870a033c37b87dd0fb61f3c5708b6118ca32e437080f30242199440f41218fba1f644fc806b0fe23312079c5f319c62b4204fc045225902761f680f3013e027416a80c1212a0c6a04ec64d05ae0f6c1f3818f024205141f6809d01fa0f841e980f3013e0c6c0ba83170dc21fa20bac66b0fba1f6c37380c70e361024005414587ce0f6c326818f028a2df40ba866b02ef0fb4009843d082505d665c8bdd0fb2194c326854118f6144c4f480611515048604f80f30c8a0f9c1e980c905ca0c6c0a28b7d18f611c465485cd02b614840d8409d87ce0f84329812d05ae027c07983ed0fb20c0487981770dca0324172823512d60c6c0a283db0c9a0f9c0c787d9046a2f745fe8b7d024205d4005809d127e00a4541431b8cae193424842e58cd644da11acae105ca0b0c1b28c9682ef0c0487983e707c2194c09683db0c9a063c16b86f70fba1f643228575063605dc4fc89ed0e5a08d20bbc30121e6194c32285750dee0b5c1ed864d07ce063c1f0812d063615f404f812f0fba1f640bb8b4d02262ff22bec7db0fb2245c11a8b4e82ef162418c81b900d61f643e786530c9a449c2f983870fee034c3d486770cea239447687e70fda2344411875902ee1cb45478b4114c22c5c02d80610a8200d41ff894e86371f743ed87d90f9e25ac4b08981130625f42f783850be60c6c2be880d0f51207e590850b0e35207606090a88fef0c944df47a1887a00fa2f7c7dd0fb228fa16bc2d705ca1e4c1f68ae1081b1b8433142358226300a04fc3ed07b60f4c04f87a106e20b94373864d07b60f9c0c686f700d61f743ed87d90f9e095c3f4814505aa133c2068b7d186e27e44fd89ab02ea08d42f78283125e1fdc3d447a187da1b8c3f486e30ede1bdc1f682d504ae01ac0a284cf0c9a0f6c1f3818d0fba1f6c3ec87cf081a2df44fc89fb135605d42f787a1050624bc3fbc8e50fce22d436b87f18cee19d44d3803513b91fa632b864d0922131e3358662813f19341ed83e7031a1f6c3ec84c7013e446c1588c2f0fd227ec4fa877b13b10ac615889f513b204dc4d147e981e6131c04f87e90fb2195c32683e7091a14848858c2305630ac4516813316091fa632683db07ce063416a840d0fb61f644fd89f513b21dec66c479387ca0f6c244c66d04a5027e04f80f30c9a19142eb86e5091208b23c6c3ed0cc51c265bd8c1f02ce2f62244c3ed04af42d416b409f8c9a03cc1f687dd0fb6191404f8489098e175c11c86e504ae19b438d84f90291131e3ed87d90dc61e42244c09f0fb61f64373879107b60f9417282490dce19341f3818d0fb242bc16082e7192e10344d5425787b60f9412487d9192e2a0204fc64d07b60f9c0c687d90c8a0f4c244809f05ca131c3848b0504ae2762384c3db07ca0b94124864d07ce06343ec8709192e2a42384c3db07ca09243ed87d907c20f4c09a89fb13561dec62d8b85046630f2263c3db07ca09243ed87d916de30346178c0904662a54548877b150112263ed87d90dc61e4a04fc64d07b60f9c0c687d90cae0f942448239160a027c05f910b129a28b40998b6f00b6093c233409f8fb208e4582864d07b60f9c0c6848901e6194c32283e107a6131c6178521013e30642d68c1d025a06b45f38975145a043408780fd14322bf2290c3ed095a11b228fc3ff0921131e3ec8b050c8a0f9c1e98257826606b451642398472095c1a4834b188512263ed87d913f627d44ec877b0472095e62d834518dd08e66068c2f068e3042079c2390c9a0f6c1f380f3031a095a233c7db0fb22a545038a9111062a02231c3e1025a00ea12bc04d009e0fb432b864d091a05140eb809b19522df42108471087a31ea11cc64d07b60f9c079818d0cae0f9405f823908c601540eb8461214e0f941e982790cae0f9c05f87d9189e2df45d68ccd04ae25044d9805b14d9118e32b83e507ce) (q (ReplayFast.packedGroup 6 0x43c5a785790e4e1d6c46988d711b2235445d88ab114a21ec409863d086a049c28c83f303b7033c0e3c549168d068e65384bd092e2cf2090c8bd01d722ac3fe406f8512135c058406d8362067c526402b80de19cc075806d0dee1f6c3ec87dd16b21f7c3e783e70c9a0f6c015812103b6063c4fd822313060c942c4875d11a623543fc81c7036e01ac3ed87d907ca0f6c4a980390512135c10981a2844701bc07586d083b701bc07587db0fb2076c368898283b7016403786730dee1f6c3ec87dd16b201ac3e781b9064a16243ae88d311aa1fe40ed913d12a5076e3ee806f024203ac3ef81c7806a1a5a04ec579169d00b63ee809c805701bc33980eb00da1bdc3ed87d90fba2d6448f806b0fbe1f3c1f3864d07b6000c009800d0682063c4fd81b7005a2c7434e84d30b0a00ac013898312a60c94144875d11a623543fc80b500b6076c54a402d8fb61f641ed806d0c9a0f9c006818f13f606dc008806f0ce61bdc3ee8b5900d61f3c1f2802d0052260c4a983250b120a2426b875d11a623543fc81a3816a016c1298a9482e32a5414186d682431f7403780eb013b1f7c34a406f87b601b432683e700de063c0c58045025e03ac37b87db0fb21f745ac891f00d61f3c329864507c20034005814d019205040a580c7161229345a9812d02ea0e7c0da860f13061c9c37083250b121d6438d88cf0a8223cc1f98825038e068c58e810f087a0e12037c2230fb21f6c0908ac913f606dc03687dd16b2247c03586570ca6193429083250b1201bc33a8677163a299422a802f006a02744a980590512135c83b80b501a61fd43fd8b4711e622ec2a08841102204940b8800b15b22934087810d169e2b9482e81e9167a2ac404983a70d6a09620b8c3e107b60014065808103a20bd2037c7db0fb21f745ac85210b120c9411189fb036e01b437b891f0f9e0f9c32283d317b201bc3ae80d311b22d1c4558813024a05c4006831b0016032427c81ad183e2d4c0998a4c86371f6c3ec8ad9008a010c526897b183d05c618d87db0fb21f745ac85210b120c944fd81b70dee1f3c3ae88d91156204c09288d311aa2294036822300de1b9463b8bd902422b2432b86530c8a0f841ed809d16f611546458171163a10a431e855f169e080c2bc905f05e90c6e3ed87d90fba2d6437b8521064a16243e7875d11ae22ec41b88d311aa22dc036822300de31dc08f8121159201ac32b865307c20f6c532828703fa071417a80cb0636027422a8c8b163a10a436b431b8fb61f6448f800d0072002c0338069063514863ed87d900da119e1f3865307c2119a037c7db0fb2194c326854100de2d1a111c7d90fb601b437b87dd16b201ac3e783e70ca60f841f98223163a071c1928467825a260a172c5af16a5088e3ec87db13f61f6c3ec87dd16b2088c16ac323064a299401b8982844710f4172806d0dee1f6c3ec87dd16b201ac3e786530c8a0b544c1858908ce19dc532803512a60a2426b85210eb21c9c2b88b4f0ac22ca41ff8b4701a62f5c1118bd08ac306dc2f8805d016a1ffc3fd8867117622b4408863d0ac20492290c06b09ae0a243ed87d90fba2d642c481b711a6236446a88ab0ff2204c05a812700ba034c59483ff168d119e3ed87d90fba2d6416a89830b1210f417281b700da1bdc03587cf0ca619145ec8cb50eba034c46988d9168e235445583ff114a204c5948125099e17c486283858ae62d3a16ac43d05ca06dc07586f70fb61f643ee8b5900d61f3c019803712a6299414484d70cee32d4645822319921d5c37088d30e3623541ff87f91652017405a42238fb61f6432986450e4e15642b88b4e838f134c33a858512e1048607587dd0fb60b1438e86e10dce2b82075c06d0fb61f6448f87dd07ce194c1f083d30cba19b409082d5001a088c0e38a951276032c27b812d0e92260c18b80ea838f1f643ed82d5001a0484036891f07ce19341ed81c7069f062c0229120838f0b543368665001a08c433586570c9a0d3c243804901021f6c3ec89fb04461c64564806d0fba2d640358385163a19d461a8bd9038e034453280311305088e16a800d04450e16336866505aa00343ed87d90fba2d6403580350446299438c86771592071c61a434f84621f6c3ec831b8fba2d64035808b198a19d433b8b1d006a299216ac66b00da1f6c3ec83e70c9a0f6c3c9831b031e2a545948b7d00c227ea111c12107b601b41f0866d0fb61f7439282f50196199433587d916b2247c03586570ca6002c111865d02421f6c3ec891f07b601b41f0866d0fba1c9417a80cb0a0e0f9c329864d0c8a02740248ad9008a04b45fe8a4d0bb2260c086879105522b92090c6650cda19ac03687db0fb21f745ac806b0cae194c32683e107b615045a3872505ea01bc33a8677163a299422a8037006a260c4a9802f051201ac26b87db0fb21f745ac83250b0201b448f83e70c9a0f6c04e805920ee034c4fd818b008a42ea037cbd918ee144c65a406d8fb61f643ee8b59123e01ac32b86530c9a0b54037806d0242197433586650fd2121c22a801500922c740058675018a127464582d7996a2fe42ad8b4e824321543ed87d900de048403687dd16b201ac32b8653044711544a28b1c824301bc03687db0fb21f74329864505ca14f438d86e10ae22b345a740f195ca1d3c2be40eb8afa2b92037c06f05aa) (ReplayFast.packedGroup 6 0x67405f83c90512254a0a1c02b198e30d43ed87d907c20f6c1c240f380d61f6c3ec8b1d09a61f745ac858500ea106433a843310fa22ac46c806d00561f7c3e783e107b61a5433380f305fe0a0c52b8ac881e71f7403a87db0fb2247c211806b163a134c5ac8585083219d4219887d115622f446c80f3018a1f6c3ec806d123e01ac3e7800f127605c2079c7db0fb21f745ac806b0f9e194c32285750e4e1d6c1e386d6815f2ed45d28755176d01de1ff81d680db01b406781c50fb61f643ee8b5900d601dc14380af006a00cc53289830cee0c8c06b81b90b121fac09340af8fb61f643ee8b5900d602bc33b820314c902be3ec87db12a606ec03b8075087a068c143806d019e07143ee8b5900d61f3c05786ad0daa22e445f88bb10ce204441d80d714ca00dc4c18325159d035e19181fc815f01d403b8447174a01b43ed87d9123e0f9c32283e507a6080c0f6827903622fe45268191183e014440e407780da006c0e2802b0fb61f643ee8b5900d62c7433a869f00ee080c01e4077815e1f6c3ec8b1d00da006c48f83e70cae0f9405f80f301ae19bc00d8415082601a403b909303cd035e03587db0fb21f745ac86750056194c3268c770a7e035c5a340f3815e01ac3ed87d90fba2d6458e867500da006c48f80c500160c6c5fc40d780d61f6c3ec87dd16b219d448f83f50a222ca465a8069210102be3ef87dd04f901b60e2807500561f6c3ec87dd16b2247c03587df07ce195c329864d07ca0f841ed806d12a602fc00880af163a19d434f80d704fa050a06bc66f082a104c2a1806900ee002c84281e6815f00ac3ed87d90fba2d64035843d088e00d40a18a650cee331a036c07500561f6c3ec87dd16b201ac1f386530c9a0f6c036818f13f602bc21e84470a92050c5a38cc717c22e0406b867700b62b2453281d1152902be1f38011015e194c231406d80d6135c14481bb00ea10643ed87d90fba2d6402c80b50ffe1fec43388bb115a21fc408806d163a19d42c2843280db01d401587db0fb21f745ac806b0f9e0f9c329864d0c8a0f4c21e84470a922d1c2c080f302862ed46638c7f0cee145c532863d006e260c192806d0249050e3ed87d90fba2d6401586530c9a15245a380f307c20f6c28a81c70dfa31d463b8ac90eaa0be464086f320e103ce5f08bcf10e214445eb809d8dd641c203ac7db0fb21f745ac891f00d60f9c32b86530c9a19141ed83d300ea19cc33a8677163a29941438455006e00d4017898312a606e4192858909ae027405a90770ffa1ffc3fd80cf1156219c45d8863115a204409281b1149a043c5a7857301e60d3c067802b0fb61f641f083db13f6034c0688b4715920ffc17f81d1011503ce3ed87d90c8a0f4c1f381b1149a033c3e7864d07b62da40c7819d033e27ec1e481730c7902763ec87db00d61f745ac80750cee2994101805900d61f643ed87dd16b201d433a8b1d0cee299401a895309ae00dc4c18589064a06e401786570ca619cc22a82870056247c1f3864d0c8a0f6c04e8127101e23543fc80b303b6084c11190c90016040411b818d097a050c0798b3c8447041454c8108842701643ed87d9123e0f9c32683e507b60ffc594805d00be27ec54a80e9031a2b7c12441db80561f6c3ec87dd16b20f841ed887117c20bfc5e184d115920b345e5409d80561f6c3ec83e70c9a0f841ed80cf031e0bfc4fd80d1159101d63ed87d90fba2d6411182d504460a1c04e844f03461f643ed807512a606ec0ed88ab0ffa02d424c88bf10ce20ec45c88bb11ae204c3ee8b590f9e0d0453280370426260c2c481270eba033c141449980d61f3c36b434180b21f6c3ec86570c9a0f941ed81fd038a12441298b2900be2a520edc7d90fb6088c04e82870fba2d6441c820f14ca0c8c0fd40758446027422787db0fb21f745ac83e70cae0f9401480bf006a00cc5328983064601d40ed87d90fb62ca4015806b19a231ec24c81c717b9076e3ec87db00ea2ca43ee8b590b120164015891f0ca619342a4853f019e0314005806500ce27ec54a85f1070620a203ac7db0fb21f745ac858900b200ac48f86530c9a01a403b807500162a544fd838303b62d1c2a480c50a7d076e06985ed1051068e01587db0fb21f745ac806b07ce195c329864d07ca18dc31a84d7099e254c59480bf006a00cc03b807500b229944c18a9513f60c8c1c1882901a6076a04ec223050e01ac3ed87d90f9e0f9c32b86530c8a0f945d2845519160d0404e86d509ae13242678953167a2ca405f847f0979027632b86530446115400987db0fb222e445d809d0346260a1c2cbd905fe0b4c56441a387ce194c1f081a30259027640888d716be322c3ed87d90fba2d643e786530c8a0c942c4875b024a1c9c2b1809c850f01ac3ed87d9050e0a24532803512a50d063ed87d90cae1914356849f09862cf20e3c02b0fb61f64329864d07e6146c0e3428380561f6c3ec87dd16b2194c32683e107b60bfc2a48ac90dfa2d1a111c7db0fb22c7401583e70c8a0f4c0d88a4d0682260c1418cc7174a088c5fc42838fbe1f741414223833e088a1a0c3e70fbe1f7432983e1025a003c0d18283841e1a720d1c7db0fb219141e983e70362293448f8657174a322c5fc8191183e030400580530345088e0da87db0fb21f745ac858500d619d4269802b0f9e194c3268645064a))))) (q (q (q (ReplayFast.packedGroup 6 0x119c67344638932118c64944058fb61f64326864516662cc420287750bae0d9457744998936127c644449786ce1e42233c5591985118e24b8caa80e301c412944318192174a202c7db0fb22cc4599877316550fd665d855b17fd0f1e2d78b2a870b1acc59b42878fbe1f641438aa6869f00945fe43418fba1f640358b4d0cea2c5a191cad30e562cba18fc7df0fba2d243958ada8637009460342e5846e1f7c3ec8af30d662bd216bca5d14be19d452a42d58fbe1f745558aa90cea2a92168c6450ca615e43ef87d919be339c650911d180e158c143cb330d662cb2141ca6b0d6229a213ecc2306963362124c42b07f108de35c86b500d5088e612834b19bd084e0498095141507f60db80d30642049a0edc7050e26198a07cc0f9072e05c20ebc295017d074630f87cc838f04a408241a587e2058c28486270361068e26c90fa833b13842fb865a831f1f5c36a417589d202fa0b9c7db06661c343b44171837e063a0a1c21f220905061c387a68213004c3338a3482070424001810281db0cac01640758b1a188c26d865a80db18f443a81a6806f006c8844031859a0b4c70a402f8dca0fc406285310a0d00b62c8812c80571f643ed802b13062b5c3ec87db0056260c036802f009a247c1f3864507a6003c00580c1035a09ac0f68031014900ae036802f009a02343ed87d90fba2d6448f806b0f9e0f9c32283d303720c942c48075024e204c40788ab11aa23643fc802b001e002c06280c3018206b452681750e4e1d6c33a8677163a2994143803512a6135c059402b80da00bc026802d00561f6c3ec891f006e2f840058011050501d6016802b0fb61f641f386530c9a0f6c067854900ea063c0ce402f805e01d4006806d00861f6c3ec891f07ce19141ed83d3225a002c06180c506da06b45848a4d047201dc0ba4075801a01b4021808d0fb61f6448f806b07ce19341ed80b70016254c03a81bb0512135c05989fb0fea062c0a68141029623cc0978b09149a2d4c412839f0c1e0692017c64d0cae00b4248802e80ef1ba43c84075805a00ac3ed87d90ca619342a48b47006e034c23340378fb61f640158653005a19342a48b470fba2d641f083db17c22f3c37e8511159242145eb402f80da1f6c3ec891f07ce19341f283db1652093c54a8b7d192e018400889fb153244640c6402d805e113c0178667005900be036808d00561f6c3ec87dd16b2247c03583e70c9a0f841ed807500ee2d1c2c080ed0cea19dc58e8a65006a00bc01b82870016254c4c181bb09ae02cc19287fb1176204409380cf01aa034c56489fb05f2031c0c540ed80ea03b43ed87d9123e322c0a18bd9003a05cc00541438fb21f6c03b8b470fba2d640158cc70dfa2b2403a891f07c20f6c067851502860be465a801f028d01de03a80ed0fb61f6448f807702e2068c0a1801f0015068e076807702e201d43ed87d9123e42520b8cc8b0fb61f640b88bd902e7031424e82d682e300ac66387db0fb2194c32683e107b6033c2a180cb02e501de03a806d011a00ac3ed87d90fba2d6448f806b0ca6193433a8677163a29941ff8405006a0a1c01b8b290016254c4c184cf03760c942c480b30ffe1fec43388bb115a204409380cf0a8613dc27c8b4f16a6178c888407580da02343ed87d90fba2d6403583e70c9a0f6c021804b009a06344fd81b700ea19d433b8b1d14ca00d4143803712a6260c26b83250b1202cc3fd88bb102201dc09340758fb61f64326806d00860f6c1f3804b031a27ec026800500020f940b88b7b189a1c240d1852f020e0b8c61a824900e9068e036804f194e012c60f87db0fb219343228cb50baa0b92078c48d082103b61f9806d0fb61f643ee8b59123e01ac3e783e70c9a19141ed8419087a2c7426986750b0a10c45af887910f6235445d88a51132004c076906900162dec025804f183e063465389fb0e1205bc0b3863d0b522d4c2ea84eb0a5e14745a340ed802603b403587db0fb21f745ac843d163a19d4015891f0ca6193406580c30286150c20a40ed80d61f6c3ec87dd16b210f458e86750056247c329864d01da05c400f866f082a002c078881d14e903c603587db0fb21f745ac8b1d0cea01b448f83e107b60f4c07881a306e209ac33190ff03e1068e078817100da067e135822e81e3307c63087db0fb20f6c1e980f0833b2d1c06989fa80ef034c03b8b4682e3318403687db0fb20f6c1e9804b009a05c2078cc4d06da03c20b9c2f918c20b3c564417186da307c62680f1868a2c2203ac233152901b65d6807500da111c07840f3802a2b72078c06d00ea1f6c3ec87dd16b201ac1f3864507a6331433b8a65006a00dc4a9898303622934048809315622cf40f4841f01e103b60158cc7186a1f6c3ec83e107b60bdc63082cd159101b6036807508321f6c3ec87dd16b201ac58e84d30cea1614219887b117620440798b5f0286033c0768983064a049a076c7d90fb605c4564806d00d61f745ac8b1d0cea03cc0a18b5f09a6161403a8419086621e446a88a50f9e0f9c32283d301ea03b40d88bf9168e27ec526819f0bda18f20b8c06b0fb61f643ee8b59163a19d4079806d0286003c0678b5f0056331c61a84d30b0a01d420c843310f622ec408887d1156218c48f87cf07ce195c32283e507a60c7c37e82d1024e2d1c4c180e5001606c45fc831b149a) (ReplayFast.packedGroup 6 0x12fa409c3eb0cce198a407c2cd0545203618282a290130c04403c1f303dd201610181de90071d5438047ff860a1ef23fec35505811fee194831685d70bac1008a588fef0b3c15147f585de079a3f9c201062d1fc63e286c48fdb09943f5c1ff03d91fa624284168fcf137414d90fc8f9f10f420847cd84ee07b23e5c4b908411f261cc855e8f7f0b2c3d447bd8a2a0b3c58547b58dc61eac3cb47b38a261e823d8c2cd0f5341f415144c787d61b8c26347a7915223d23d2c6f106d2031c16047a3a11a13ba3d0d09909dd1e4e37190b48efb0114060817b02c11db60fa81ca8ed716bc27941a581920692078c3eb01e111b60db90bc863f014c23641fd8b0607f20e3c00f038d01ae18f806a8ed3004c3d0430780260c1a0a0c7d302811d9e3ee91128ecb0cbc86a475d8fba43623adc7d50eb91d663ea875a8eaf1f443de474f8fa21efa397c7d50eb106ee3e987a2816b06ec05a40b1837602c2093c1b9024d048e0dc8122824b06e4092472d8fa61e92395c7d30f4d1b4e3eb86d28e5322ac413471f90b2213a38cc85910351c2642c88088e0b216440346fd913e206236ec89f10091b6e45d88848db3235444d46d791aa21e236ac8f311391b4645888028d73232c3f946b791ba230231ec8ad0c791ad6453863c8d3f229431e4679914618f231bc8a10c790f2643183c8850f21841e441b587d641a2059c1bb0165069e0da81a681f31a84143407980f203e20d1c61d034507463ec81d083af070c0eb4175838605d2016c1c10059105600f841482870e2c0a1406f837601ba31ac3f1158d17be1f590e08037006c867418b837e062a209c3eb082502fe0e180be831306fc0c44187837e061a0c6c1bf031911a61f78468836306f40d841ad837a06b22f1c7df0db916063ef86da8ae31f7c36c441187d6104220bc3eb082d14161f885048a070fc4281450187e21402207c3eb081d108e1f6842288430fb4210450787e2141a284c3f10a1111961f78464825b0704096446b87de11aa2afc7db0f6914763ee876c89931f643e644c58fba1daa25fc7dd0ed1127e3ee8766893b1f743b241ab837a06aa0d7c1bd035d12563ec87ca88cf1f643e444638fb61eca212c7db0f6104261f5810881db0704076440580aa431a1fac1fb0792217c1e3c8d510690e161e4863d21e221921a0c85b07910c8e1e4886710c90c6e02180b701090b5e1f684b908490b5635386a91f390b4605b80a4850f1a947da4155898a190c25f41458d4632a207ec8f3108100ae6478257107e00aa057c301054d01de03e82528057323c01580af0fb21bac83187db07ce195c32283d301fa01dc3c7836b0b9606b425d8257009a051207ec0af00561bac07e815504af00940118b8a82ab0fc4329864d07b60f4c026826b033e08ac0f683710192002c0138013001a003c05282570a920554283419f809a067a07ec4d1015d00ae05787dd0fb2194c322802b0dd24192015c28720c6178c05780fd20c601341358585045e0c0419d802b050f1a8418d402b99be319c65d83f521121df43bb802a81fb1f743ec86530c8a157a057c7db0fb20b4405780fd0dde132207ec0af050e0b4402a858107b60f4c3688371045e09ac23340af8682125483182d100aa0fbc16a84690682160416b85e30ca619142b887df0fba03f424f8ba3176e156431b86b1169202bc191910681fb0a1c16a83410c8a194c2b880fd0bdd0b5e16b8cde86830a1c31a43238a3a1adc1a042d5a0c60a1c32286570d710a1e168805507de160483186570ca619142908ce719be332c16a86f30196198c34f84c3177611a424f851d0af20a1a16ac5810a42418c66f82d10cae191416a84c305af2eec24f83c685ab01541f7826b0b0a08bc15a869e85a3418c32b86530c8a12ec19182d10c6a118c202857901fb0f841e9831701f90a1e07e87df0fba0b5c36a81e9050e0b54394838488cf008c5dd44058d4632ba1e3c6530c8a15c43ef87dd19ce332c23380fd165e0a1c596867703d2296a168c5810cae418c32284bb0ca614846738cb3078e447437980cb0cf20b0c2bc8c0705a2158c55381e909390f1e2c0852119ce0c8c32b90630c8a12ec32985710d6a118c2338405078e03f40f4836509390f1e322864d0baa194c2b88cb31986119c1e38c2e8d6b194c32285710cae418c25d804d04d642fc6598467223a1012191c58120c6337c83185210d6903f607e87dd0fb20c8a36ac7dd0fb201ac59d867516211a7e135822f03da0d9434f449580462e92231c463092a2e7a368c05507e2418c32b864508da1ae631a84c28d6b18d42f1469f87ce19141e9826b001606b401380a48cf3032c37983f10ca6193432283650bb215e428445818d42160231bc7d91666127c5d6463587c20f4c18b85848bdf008c5db45e380462ec22c2c26b03e116068318ccc80ef1f6c3ec80768afb013405645618d4233320e4c2cd0391157e37690648a431f6c3ec86f1092d147632b86530802115207ec7dd0fb2147483a80fc8a3b1ca43978ad48a331d5439a42d78fbe0b5c28c867b0cee2c3228cc7df0fba2cdc33c8b0e88db173423645178cae1934269c2410921133e3ed87d90993172c3c7449d8fbe1f743ed87d915de2cb45998b2f1662296c33b877519950c8e1918b32880b0a1c2028cde85af1f7c3ee82d6893317443c744679942)) (q (ReplayFast.packedGroup 6 0x239e37882be9173010c05b800d0636020c1cb818a91431cfc431487b8b1e131231dc6330c7218ec3ba83a111711d7619b875c907b189441e4283815602a431383b7050520f61dc874708cd1f7e37382e1057916762ce812c8fbb43f43edc4630fb305e42af47b98b3a14720f0c66903c11c1e3838662889b04ac226803a8ecb011c11583af0459196e2fb85fd0a0d170e106830f03dd00ae01588e687d300ac4504377805621ea1bac02b0b850676015819c80eb00ac03a42fd8056440a17dc02b0ec9095e015865a847300ac1f4414d86ea0f2c1bb414585fa0f5417d406b8ab21072015c02b00d64184666406ba14e095c0a2402b829a00ac0a283ef047201ac8874239847205120a6c145029a429c12bc4b3129a095a358c22314891a0609989d68caf0fbc331465393be0fea322c20303dd158630c83ab11e101ae03586530c8a15844b886628c9b14443d0456180d6148637786628a2f03242e7815a89a3261c50281351401133e27a85d4893302dc01d440b86d608b20a2c1451952418c4bf440783e61a021f3c04708ed0f96022847684af095c64743e18dd21e32111cb03026227ca035c06b195225fc83182228637003418d43db8b5e13c21e9c401090d0d3e33d83f885cb43bc34f422380d605160a28ccc813b212c151406b80d602744a68ccc813b323c0358ccd0fb21f7c36284b304ad01de02780ac80d72ff4356806b1846053432e87db0fb21262035c65d00ee32e404e87dd0fb61f643528c4f00d61d2c18082e5044633643c785210b3e42246324223997216c4844822285cb19743ed87d906761e4466c834904471344632406b9972194c32285750cba0274356806b18ca14840a6c56119b101ae66a83e107a60a7457083170d5e01aa04ec7dd0fb2152c2ae874919a901de3ec864507b60f4c267807704460b946278bfd19b205340d6837318460d2c1a7809d095a33545d687b9032228b20a6cbfd00ee05342568025191d0b9603b8239805612b411c8bac829b05340d24223844608e60108bfc834b014c2e6846a829b195c326865d00ee117c0648507080e1244230865f07ce19141e981b1034a056c03d814c844701dc11c8223123601dc2598bac84732ffc2598b8a846f288c50a811312c5088e03b894d128101de267865f07b60f4c18f807706e60dc402a84690196197c32b864d0016102c41e40778c8a0f4c32f831f035a429c267865d0cae0f941f083db00ee19bc33589a704a609f464b82390196218417f801d0016013c13c80bf0d6208dc1118c4e84fb0154116407784fa313c0158055045a11a428b8077221d09f6172865f063e133c13e42e58c8a0f4c32f831f035a429c32b864d07ca24f417289ab042a26ca4d5c93d05ca19141e9865f063e06b485386570c9a0f944d5802b136709e402780a708d202dc24849aba21e313c02a822d00ee145c23440778cbe0f941ed8055080a08b423484ff00ed24f68538ccc923b0154117491b804a324a172c2e512391ac6500823714ce24f40488bb084730f6c1f2824b07a60dcc3ef87dd0fb61f641f0823905ee29e45408a7b14fa29fc53786b11235269e024847f08d1268e01c868b0075260e1258080930330fc1fd434f869e323a4bfc6ab189d25f6120801703c525ee0088203007d25ae008896a92eb06dc1c18061164d25c6374857492d7080c0f1496185a607324a9c233222d25462ae85188e631d5439844cf8dde133a4a0c4ad1281253e1668aec929b1f7c3ec84ab0d8925160f98231039525065d8802117fd24fe23783f890ff423461f887e89db1444276487f8a220fec43f84ec9277032c2844939a26619e2497c05106d608ba48eca9b0fbe1f6448e8aa2923f0d94117491d8d622a82359d08f05450a0e02581ac846f1f7c3ec8237050629b211bc2370fbe1f6454386b31511246e37d8cda922f1b0c2644911865a1312479c001017e0a6401f48e98c9219042cb859121ed007e00f841291cf0db41f4830b041a07ba472c2910b01237613c828d03dd23565cb8b990cb5234e37785cf0192141a33fc7550cfd234631285749197047c01f48c1840a22440f781e5064e22ee1da831691731cb489990f8916f0c040f748b1840a07ba456c0251d2522ae2e780c9106d229e2438086914b080c0f648a3860a0a9a450c39105160fa244fc4210b1a15d244ec7990f2217e4433489b84ea434a381c5110e0522663278659037e070c24380828ffb1bc416e87fc912f0a5c2c0489589ba1082448c20503d92216874874e8fff15743ff488389de21fe213854b084517be22785ee8f8f0ca43e3487d987e0ff2045ce630042356a043c08b0002021a43dc6ef0a0e14142b385c290f3129441041d18f2e1e441dc81d090eb1e643c7838f0abd21c6006803e90d31a2c0f64867872a157a432c447041e108421181ed03de159c360869d10c70cb425f443f894a10fc210486181960b023e3c7c7062d217e237841090bb10f4211485b81060a2c1cb824a90b30314295850690ab20ec28345c38b72170c32d48518f2e157c1e584c8909f19ac20948418a5a141441dc003082d20de3778508906b13742c0483384ca20a610481ec904f12fc34e48258a2a13ba0bcc6e302f1203e182880e9047004c21e90f4904310dc210481f887610822f7c0130bdd1e8e3d188cc903710ec21148198b1e) (q (ReplayFast.packedGroup 6 0x259c1728ab50262185c3098195125a27844f5830904f61b0c3a389ac956b1ab40e181bd126e063c13d8a410d7e282a4b3c6ad038606f43f18131126e063c2658a410d7a28da3f1c6ad038606fc496818f099627bc35e89e08f3b193c1ec876f08c606f40df878111fe27cc3ce8235199d1e0609885f314891dce0de81bf0382259c098895e85cb1f54192858905ca1d623b3c6ad038606f40d981bf038228944a58b0313a225cc58087d30be60c942c4875911ae2364506818f15fe1af45788617099622a2358c64f07b21dbc23181bd037e0ac435887670c9e0f643b784630ee22c0a347c65907c61a3c87e40b38d6a1f8c059428781661f8c14346b1837a06fc3c087750d611d9e0de81bf0ee61a063408a2a8d13039409641b786261bb43e090c30e962b6c2c781b721be0afc00180090196030c0f881ef0cc6099419b86890472440401681c30ae61b7c01d841f0d8906de37683130f822b6c3a5911f21860ccc55a81b70f1e0d7c30d81ef0ece1c3c33183ef07e217540f8864f04ca08e255ac7c106261bb43a5870d03de1d9e18986ed0f821d2c861858f0a3a06dc1af8adb14ca1a243b382090cc61b1411c910107de0fb432c84bc836f0c4c376874b0b1e0af4161906d0f221e64004870d036e07bc331868915692b6e1aa8adb072a0af22cec20f03de00fc34d832b0b392cee00285cb11e214042fe8b39958a095a4c1c3e307b206fc0e18982966f0a2c1294b358842443c213854b155d2cce5998e070a263cea1e6c0c3018e18ac0d683cb079a0edc1d882ff05792cce28885151bf50d4e0638353058106e611981ca836f186c2b940df837206dc1fd8aa901bd2cc60bc84668c4f189c0d6487190e202fa597c07f02e114de19987110a3914ce299853704ad2cb6138822e9657108c26d910e965316442cb8500964f2b5c2d890e2964b11ac26c90c69647004c20843658bee123218fc36504f909be1f7831e84bf09bc12f82388fd300643f44b2185962c760e782a504620cec116493d89b21bbc32d86ef106e24f42834b198a2613c258bc56d221d2c461199083039e1b444164b0f825200e2586c055217e0d9c13e828b0de2101458687990472245c186c30d05b60af2586c3cb06c62a245414b0b8876199c34c4b05838606fc1ec86590c9e0f8c2438087160a092a584c00301052c1e1809088960b070c0df801701052bf63e086c489db144453a84ec95eb15748444af3838606f4577c4ad014d27a606389e895db0b2c572d07d05491c763af871c91ab195432386590c9e23542898ba095c343b48914adf870e1cb256ec6e7057d2b6e37883550f212b6610588b100812a2e26f8a8a865f0cbc19381ee899f17d430d84ce95af16c42794ad584720d4c18b4251888e1082126c24d07ae0942569c3dd07aa0c9c12781de89d300fc01c858d09d2095a0c7c28909ae063a2bdc3250b12049462a80b28aef15ec320857695a302441d381a6959f0c943974acd8c5a06c2564c8c90e6d2b1e2d884f0958b164c2c58422957b176c2ec861d0ad6443a55ac7510e9615a428e42b38cba0acc0f34ab18c7e192c260424795162292122c245048e08e2557c4ef14eb425c1fd4895808609cc05283b703e1105602784ad08d1007e1f6841f14ea007c2fe84148dbf1b7c44a90fc955b12cc2344aab8ab613ba554c70510e52a9e26e8570954b080c008866911222a8e0f2896b03de0ed419383e895430044458897a95370904116497b807205d44bd4a99884a157c31f85f909921e6254ac5f908c52a4e1dc849495232014193864491630cac0f741e19162097410f81e0951f08b4117823f047629be134823891630814334800103c6088444841e1840a08ac11688b103c209a41938a6e92fb09044be45e389ba178c115823b21f925f6115822d0eca25f2545c28f014202fa3c5c63f0921187e30f878b08cd2a261de83b312392a1e1da83ad12392a161de891695071e54540c7990dc6157a53fc6290772119a53ec6c514f71b2c53cc29121f929d603a8623082a162c12b4a6b94be1014534c421221e067630d819c92fb005c120897d14d229ac0f34a6f871208e249cc9390e5929ae1c48a6a94db0dac0b04a6b851a08e20b8c60502e129a6120801712fa0cbc0f34a678022080c5304a6584ee07c2531c5fd04ad29860f1839103c9297e02a8468891f1364260448b891e192c24548058022201252ec0171009296e3148494922f18a448b4a598c3a188c2844a5788560fea52ac04d04d6286650c819e949b172c41b4a4b845e0e2c1154a4984ba28fe14d81ec8c0f28fc303815c948f083c0f6419d8b1a067251fc05106d61e543cc822d0dc61f2251dc3590459281e0f68a07045d28d623e843904ad28b602a891d143307b4503c22b075a0ca44fb4a05845e27dc1154a01876e189c0d841af84da27e40d789fb876206c20d7c26d13f225fc11783b7035d27e6315862d0d9506be02881ae93ef0a4c1c5823893eb146c1fd49ed89e21c1444949df8386070400889de93d306f40df836502b1277e101803893bb070c0de89d984d602924e3c89309dd26fe84b84f093670dbc0ac49ab8de614122f1c4dd0d820a442f1497f84da07c24a6c4e70ae1250631381aa927b162c311825692371f043a447e78d8e1b2c3f381ec91e3172c23542958de20b02038c29500e1) (ReplayFast.packedGroup 6 0x34e07e8309050e05cc0e1894b02321a3c06984d715fd0c2648a81bd144a06fc1d583a305621afc5654287837e03f44e881bd144a0f64327837f070e2aec38b822281a707044b981bf13a2070c4a581bd144a19540d983c921f22c6c899828715d21d741098af90bda160c0698385032a048a143cb1b01d6161c2b242138dee1c2c11185f30e5905ce0e1894b050a0a24529868f15fd03f608c81c3037a06cc0df877301fa04c41bd8903126e05cc31786390c66160c2bf85870b1228e451e8a311486084c14082b1050e0c241918285051227fc2d18a40861319540de8321063a27fc50987110eb90a1e32a83df037a23dc47787570e4e12fc37b870b0db10a0632a864707be0f4439d8237898a2cc425f4213837a240c0df839b0742285c35f82b082e706f407e8131038624dc481837b0ee604641ef81b3037e0f640b989ff050a0c8411b82b1042629043eb84d705020e6c50b86bf148619dc1439077016a033c06887f9142643bc1e3875b01ae1bdc0e282fe850f0c8414281bd037e0f641f1805900b6059c268812704a620440e281f901ad0a06190828507920c2407582808427070c0de8937036619641f185810d7a185451b80ab1416132c109839d16b60a1a11bc7730642070c0de8131126e0a141bd81b30cb20f8c3e883a106120c8c1e4816711ee03ac05a863109ae1d3c52086ad0b0105ce0de80fd0262070c49b89030ee604640d981bf07b2193c11b85ab07820c64192831d142e290c509868f1482135c35f82b102e61c9c39f8a3d0c221d5c47a88a90f021c5e386855e82e706f40df813112061afc15881c3126e135c1bd865507be06cc0b984c510c61e0452287950ce61bdc672872d11d623b450688a90f76063a35fc6550c8e0f7c1e8873d098a2cc443145ab81fa04c40de85ab073a0e6c50581e9142d185632c83e30d7e16022d5c0fd026208dc0e181bd126e04640d981bf07b2196432783e30b5609ec1448a0b148216042d186ad0d821afc5188a3705622a0c26a861508c61d3c3c087a68db31cb452245ab81fa04c40de86d914261dcc0d9823706f6448c876832311de0f6432785ab0abe1c5c3588a388db306cc07e8131046e0dec89190ed0ee6034409346b181a6049a2d5c0fd026204640de8781028229122d1c65907c61a4487e456589aa0e7e093828182ce02d211bc1bd0fae1f54520868f148503f63b981c3037a06cc0df83d90c9e07044cd892d073e03f44f9855f046e1c3438589bd020627941bc831d01aa160c5ae8309134a1a3c4f7828905010c26142828195c2049a11bc64f07b206fc07e89f308c6157c37181bd13360e7c47f87730cb20f8c4f8823721fa27bc140830906f226f41a0c7150cc50c260df81c3125a135c1448589064a1f5437b864703660f4419188db117e2b3c39384c90d5a1b4a140c1bf01fa27cc32783d904b32a042314237837e193c1ec84630abe1b8c47f87990377191c1e88235166103f60de81bf13360e7c0e1892d0ee619643cd837d046e27c41848795037619cc07e828104f60a244d489b113de1afc44b40fd8f361e542c483250fa606fc0e1892d037a266c32381b307a20c8c1a088db117e03f43ac872709921ab43f190b913de1af435f89e11362024c12c41bb8f360c942c483090f2a1f4c0df81c3125a191c0d9865907c60f4487e89ef0512135c19188db03761d6485c87270d5a13220ddc8ef0f3604640dd875519a61ba43cb43098232335a11bc79b023208dc172c79519ad08de3cd86550c8e0f7c1e8823708ce12fc3718796846f1e6c0de81bf13361dcc08c87390e7a271408687971809046632381bf07a21dbc358846705ca1cf439d823706121dcc2b2813113d604644e24565837a285c51e811317f50c260de8a2515f62b2c08cc11917f508de3b7864707a2119c39384950c9e0f6423181bd036607042d185b10b560c241e286810fa61e7c0998767046e288c2bf869f0db215923cfc1bd037e263c19ec9c1021a2fea184c1bd037e0cf2172c6b10c9e0f643b78463037a06fc18482e5067b04dc09a877b13410b963b7864707a2119c3938495038606fc429833d05ca1d9c099892b09ae132c4e986bd13950b961e28589064a193c1ec876f08c61a043e985ab0b46070c0d981bf0cb20f8c17288a90ce6236487e872f0f3e0e143ce813312560a244e9479d838606f44998289144d0cf63b783c50c8e0f4424a86ad08ce1c9c3ce833c90a706f40df8a2902662752340c1bd037e1a023cec1c3037e1d9c09983a7125626bc26b86bf13a51d9e0e181bd1266135c2658a270d7a287a1e2c1bd037e07044ac813312c50cf61e183c50b56168c0de81b3037e19641f1858905ca22a433988bd21fa1b4c513813313a50c263b7864707a21ac424a86ad0c9e0f6423181c3037a06cc32c83e303820c2487e8853067a28944a58b0312e62c0457f87d3070e0c942c4828909ae1d9c16c88150646065c0c9834380de059c091433d838606f40d9833d06861dcc0988a43148a24dc3ce8a4090a7070c0d981bf038227444f989f1125a257c4f7833d06861e763e983250512135c1918767917e1b4a184c76f0c8e0f4435884670e4e125432783d908c606f40df86730ece0d2419e83430f3a0c244f8813114850c263b98727038606cc0df87d5064a16243ac88cf11ae236c4298a0d0646)))) (q (q (ReplayFast.packedGroup 6 0x7044aa88fb0c122664140899f064a070c4938091133a135c14481b3217219d44c8841f01a220f40f8409180de01b409a8137037a06fc32c83e30b020244306860b05621af44ca409180de01b409b8135012a02440de81bf11f619641f190fd01d626841be85e50fa619cc0e181c1023206cc454863d0d3e23b441c88150dae1cb40498991086a0fcc055899f0d1e0102055c6f7037a07040df89550caa193c19286f9024e29444cb40938dee02540de81bf11f619641f190fd01d6268433981c3124e07044aa83df07b2024c2d1899f130a0c9437d828501ae262c09381c5019e0bfa04ac1bd038206fc4aa85870b122644049899e812301b40de806f026e04d40df88fb0cb20f8c2c090fd01d626841be87d30d5a070c49381c112aa04640d98631099613544ca899101561b0404982b11312267c1d0827b064a2212036c06f0232070c0de81b3037e0f6432c864f07c60f140368901131e24cc07e809110a60c9404a863109ae132c5138a1f0b0202ac36087dd0d5a0ac45048681075209ec1c38884812b01bc1e2809110a6162419280fd037a06fc036898f0bce070c4998119036619641f1809505621834454863d11ea02cc2c086ad0e9e0f0c05a40b380de0f1404888530b1206cc0de81bf00da263c2f380fd012a0ac43068122812b03f403783c50122214c2c481bd037e01b44c785e7036602cc31e881505b222a446c8325038624cc480865907c6050450f816921fa185433980eb14121d6c340827b012a1be42b280b11442034c50d4169837a01b407e806f078a02444298589037e263c2f381b30166048e31e83250386048c499414181fa01bc1e2809110a616240de81bf00da263c2f381b3016618f419281c3126602ac091c79d016b205416c839e816701bc0488853037a06fc036898f0bce0f1408c86090b52169c3058a23143e02ac51380b3016a048c66b80d18f820342091c1bd083e12ac50d86751949034632a86470af102d62c481bd037e263c480864707b2193c1e884c9092a1c9c3a087970cc6157c38a86f70e26283c5678a2101a243aa059c06d037a01bc3058a1f0156182451189010c8e0f6432783d1016a132424a8741046a02ca05ac67300da06f4513806f037e263c2f381c31266240408c86ad01d6063c34088b522660502055c65907c61af42c0409181fa06f4036890100de06fc05580b5012218243068a2305020ac207ec1bd00da24040df83d90cb2193c1f187d70fa21f4c51382b1145643f40dd855e816b06f403681bf131e240403783c50caa0f7c2c1857f0b0e28845118a1b05020ac4049879d01a602d4262851d0a6e1cfc3858a0f142a1a041c080d1063a0e9423640b581261e740de80ab038624cc339869313fa0c8405a87f9078e07ea069c1bd038624cc0df898f0cb2193c02c805d0a3e2872049c65907c6024a055c1bd038624cc32c83e309ae13545138a1b01271a3487e409180de06f40df806d131e179c0d988a90c7a23b440a806f037a06fc036898f0bce0f1408c83d90c9e024437b855f02821a02048c1bd037e263c1ec864f15be28ac2af870b0e1a2884507831d0d6101b61ec864f00da0964036811905c901b60e181bf00de04cc49581bd0cb20f8c03689d30b02185435e89af015602445d4406d837e01bc09988fd078a046432a864707be0f44036809301a6214c35f89c1021a30143e0823681a7070c0df8133125626bc26b87d70c1e0f140d9858901fa18dc2f4810b15a1024e03781330c8e0f44049406d81a601bc099864707a201b4049c4c9092a1c9c374809310a603f403783c50b120c940e181bf026624ac26b87d70c1e06cc1ec864f1152236439786f70167157c3cb4093837e04cc47e83c50d7e0cf2036c1c3037e04cc49584d70fae23f430783c503661b0c4e5809301fa02cc42986bf050227044e7810d0afe01b2059c589016503f60df88fd07b2193c2f285e113ae27340ed855e8167070c0df892b09ae0a243eb81b30165034e0e181bf00de04cc49588fd078a06f41e183ab032e064c1d383a3056226bc4e086150d7e274c42984d70af501be0de81bf01fa28940378aff01a60eac1d382b10c2a2a7a069c1bf01fa27440de8a25122a19641f1806f15fe160487e80eb04460e1c2f986ad038225cc0698b010b120c940b981c3129604640d98123056218643a788f511ee22a419184cb04f62bc43608a9e824719641f185810386252c0de8a250366185435e8a9f15e209ec30b84cb070903ae1ec864f0fb501be0e080fd12e6034c5808589064a05cc0df89d10386252c0de8a2503660a2426b80eb00de05a40b6907681d707044b981c3129606f45128197032615ea037c19909ae0a241c283c902d605bc0758b1b00de064409141998512066c0cc8195079203ac58d834281a705cc07e8915038225cc0df89d10386252c0de8a25023219541ef81b307b2193c14380d306420c6418e8a5315962aec34786bf15fe0ac426b861903fa157c25f875d04461c9c57485f30b0e15820fec1c112e606fc4e881bd144a06cc37b87110e1a2be411185ed0b0624e20b9c0fd122a06f45128119037e0f6432c864f07c61f5c3e98b6515fe088c3ec90fc81a703f4184828702e607044b981bf13a206f4512811903660f6432783c921f22c6c89980d314a607f457c82130abe088c1bdc5f30281) (ReplayFast.packedGroup 6 0xf2400a872b0ada031432f80150016012407983f30ce221943b9475d875a1d72306c65d0c1903f63c080fd131604d450940fd826e03f23c0c9b5157604cc50746d3888a108a314c38d03150f261e486d28c1b159c562850487931a342f383c9078e1dbc30643c98bce1a341f986710c522ea4024865d0bba29ac1448615150a0f223b9c7731b561a946b947738d461aac6bc4767a1a20db43aec3af03e11d6e151811301b51d6613a81f107721b2a39cc73904711d3e31f86410a911cf632586510a911cee3e0878e8e730c3c10581ee8e5f2ae4507810f12d91a1e28286870a111cb61dd81b08a57031400a852b030a041a386c1c1037e03fa34ec41f0e1a1a72395c0c50cba18d48878b2b0a1214ac562861d05fa095c0e080fe8d7f1afc69682cb1b151a7620f869d09ba1b042c046878bea1522221c5670886108a314c65d0ada108c8878b2b0d0e1a2c221874d0e9207b418a86c30c52296c260804911e212042e585490a011c5e32d84870ca2138427188268e27011c1214711839a027604e882c8e1b0a4434e470b82ca0222383c26d14951bee474812c8df3137c26146d98f6e1d2a319c0cb0c65179e34685e71b6518de118833b04f9179e6e18d6307e618dc2f386708daf21cc34fc8310e3e19da34bcd3b0d5634d22f3c6d30bce1a7c44490730d2e0b346c346378c6e358a369cba91b521a8c3558dc11aee011c35ec26d051118de1f986bd0ce1179e32e80c30c6e111c21184210c4615d42c585e68d7f0b341698d208d7b34a435e886f111e1a7a35ec2d307f6109c211854b09de222440080db001a083c46546b1859a19da34fc4ef0a96151a34bc04907fa0fec237842701d611a42cf84ab094221fc41788c3039a1c040f9875303da239434e469588561a4e4df83fa8d1f41ec83986b7039a0fec33d87008d1b367c344c0251a811a062d78345212119e6417884d0cef07340f988b7054519d640381cc8c7b2224449907b0c771c7c59046399b3e156c6a04637818618ce18982be8c63151c2238251041e12840f681ef11ca066c34e462f841e00fa30fc3370a39186622084208c2f359c2888d608b07160c69446159b8218463508dc68ac315846d9460f81960afa306c0490cba2ea46e383c90b9623c48638b25127a120425491150ace2cea305c567084518263a48a930e99147e2cf851e8be717d42fe846a8bdb1aac6bb45658a162ecc28d85648bd312ac88745e78b22179600a81048bc30d9c0b744778cbe11da2eec0490899176e53490c68b57172c478893d218d16a62fa82568b07146c6e14547888e108a2a2c5470c9215122bfc6a70d5635fa2bdcdc70d4e36a22b2c1c1037e040c5c345618a22370a29bc84d0b3e30fc28fd0a308d5135e11887be8487090c51d44d5869216c484444d18902095a265c27d048608e488084bf8c9e12662eb806c88db0b34231c3490b624242226c4ab086b10848878469033a431a205cd270a3636da1e4c04907910466024865f08d2046404343c98b9623c42408874878f35dc3548dc6878b11a4863846f0b3e426a1e1c5110a2634b21e0c59f075711bc235426181ba445c0b28231011108f611e826104550ea6101897a874b090452e43a3875a2b521d0c5f112e904862fe8120873f080c550424789be091a00fc66f003d0e7621b8a348513281c0f840b189b202c2055c28901550e1e1948ad287030074226437f84d207b21bcca2d03e10d0e12e87ea8683003424c433d8cd6210219cc5f315bd0c8e2cb8688863b1bcc49d42b380060aca186c04f15dd0c26373830c85cb0cac09642d994aa2992158c04d13b90a1e02689d8850b1ba448d428184da1b2a13dc051123d09661db8626846f0e5c5974223809a2cb2109c04f15e507fe1df8acc83fb277c55241bb80a227a20d9c3390f71066e2c788a0833301442054197819626aa0c7c3b30c3d05ce379906c82df1bcc43040798c0201e20b6c46f08d105a60f781f1040207fc5374141866a04b2098c4df017d049e02a846a8243150432884908163192c32884db0826104433585428157135c05881210155048e2ee863f0bb5046626f8477017d03f609889bc81d7012423540d787a20f7c18b40d38f2e1e54374891681a3009460a40b58dd615b428440b38966431a055c2890da5025602d89c880db06f40df815d00da3082049c6650ebe1a52048c26d03d901be332875f0d2d01b608c83d90c9e02542af82e5037e01bc0368137037a04d432783d90abe26841be85e50126070c4938091133a135c3eb8119036602ac33c91330e5502ae0df81bd11f607044aa857f0b122664140899e812b024c0df806f00da04dc0e181bd026a249c048899d09ae0a243eb88fb0382255408c81b30dee02544d085e506fa1cb447688a90b0615fc2c489971332267c388828113160ac418e863a812b06fc037806d026e06f409a88fb07b2193c23186e3068201bc0368137026a06fc0de898b11f607044aa81db132e040c06a8bda812701bc0368137037e06f409a88fb0382255432383d90c9e0f44304860d13320ac404984c9092a1d1c3a0898d0cc61e5c2af87130e2a265c4c58103057a035414f8bc8812706fc037806d026a04dc0de88fb07b2193c049837d06f226844c5855f0e2a1c1a049c06d00de04dc09a81bd037e1834158860b132a1b0c4c4839d0d5a)) (q (ReplayFast.packedGroup 6 0x2fec7658183068123ae2598d4091d319b476648db8cd23b12174c66d1c7d084610882e903bd1f7620c80230fb9236618781f091af0b140e648b99cae216e0608de28fbb038434680e9004a0c6c1e6cecb06831a9473f431b800a0ac40c141859fa21a947bb418384d628642c2414b90621c7c2df40e9816e001425990c70fba1902073c5110789038634683cd000a11a425180eb0c3a000c05b831b0296020c04280e701c2060c0c280e905fa03141a080390bae1664149872504961e240cf4815861e27da349c5110d251fae01d8039084e07cc5274695822a42222dfc00516390bfe2de8256810b000c002814b010a020c1cb82fe897716fc06644538a261a521e6c003000a028434680b708a602dc32f809f000a214c32083cd218e070409584ba88a703ac23480830946038417e83cd070219c2050c003000a028434680b70296214c1e681c10fba431c258847b08a6083c01e47dd800a117c0a980a68297000c00280eb0296020a050c0810d1a001432e80b70142214c06683cd0382190486384b1165211ea320c45f114d12ee258847a879b000c4d140a1816e000c00280eb102a22e2040c0c3018e1a34050808107990f560128eb687a7144c1fd43cd8fba18fc321864111720f4c133c0b70006099a07dc3670459020605080c70186020433580fa8103028406380c3019619741e6808081f7000c00280b707aa12ec052862b035a0f2c1e7824b01f512ee42d84d9090e09dc46743d5800a1fac31581ad0762028c11740818006001405b80a507aa216c26c808108020d0401e8335025a09dc32084ba8103020433843d5800a02dc05280030fd609c405888cf097622e4320840104cf0d040a0c141007902060018005016e029442d84d9090e1924467860504ce020412583d5025a268a42dc0b70006001442d831a8fd7001405b80a504e2233c3f588b8919f18fc32584ba917f2aa41fe48bd823200e2050c8bd0142032c80448a7800a229a45ec0a1019622d60128ec0902b17ec041425f8d42410a050c8150cd6097c0508fda914f02dc3ee8621014d028612f80c301421f5c71048a1851e08e2050c25f0966028444bc6a120250286259825f102a0284442d01311071a947c7487d8a263882434c0750681028680c80c70186000c002824306ce42fc11680a105fe020c240845f00da2c3212fc25f10291f7600287dc90cb1994431c7c114f62bf212fc25f0cd621043eb802510c3030c6f1425f84be19ac420c0251d41097e06187e30cca12cc00280251082167c235846f0f66156476586a10d4a2fec7678ed104be39fa420c5130d26209e2158ec4902b1e7c0618815104e214c80a88411c41214e23f867090831454075859f09e22224400907b04c3000c00282d304c1209e40a879f0cce3f6c0618839104e0f1241cc5110a263892413c0c31c42144c80a84b3018e030c001800520261a8435290191f1e090c1b390bf045a028411882ff222e020c417846f10f920563cf80c30fc620544138833804a3b32413c003000a0b4c28a867108fe03ac2cf84f11112200483d8260902b030c00180b7041e203601c81ef06160462403c24304711f8e0128de2861300946f2425f84860d9c85f830904bd1f7605b906f014e0eec0d647d78a260f123cfc7171e850f1600283c48e2f00947344687a17e0c4c32e836704d20af4116830907d119d6136823d0b370c2c0f843c984da368217fc18b00fe17ec0754119825a166c01e40fb81020214302818a81c708e488086550ae500ae1e4868d07e6038c01583cb0ce20cbc16280fb1ac604643f183170ce904662b6854681f70fcc01586710ee6183432e82df0d3a1a1a015c671065e1dcc08c865f05ee0bfc00a809f0016012438b802b06220c4c15480fa8e2f0f8c3278659037e070c3ea88a681f7197c00a800b0092027c197865d0472082441981ed0e2e2a641f4828f03a2021c0c280fb157a141a015c1ef02e608243ae802a8233197c02380f3028a1f7417f40e38232038c02385ec8d3b094410781ed03de066c34e40e387e619c423b80e30fae151a071c0050cbe038c3cf47d7865e00b43cfc20f0fad1e0661f908d0723220c1fd42af800a0abc3cf8391071208b208cc3f30ce20cbc32f80490f02002c00a83c305fe0f2c1eb83d90f3a113408c827910d2108a3c0c0490cbe000c3c080e3088e18ba3fcc04908f6095c25084688fd7136424347e3905a212c6e28d41101a361a08cc54b07ae0e4c1c8811908de0ff4437888f09de36ca3eec351072208b23edd0c708d2186c2fb85d68fb312a423d47d78006111c01f47d58722092a032c0150b221634080806500751f4e0128d348aff15fc6d887d18d5235ca3ddc1bf038602023dcc32f04711e9e2c58548855f0514157832f045a0e4417f479f81860cbc17b479d87220e2413e4781828a0aac20545ed8bda36a23b9c0cb018a05122f2d08709dd11461da83e8879311441e44583868a159638f811b054d14ae182880f11be1462228c5650a1619742c18561018a18d428385e50a56164430d825707e61144338472b9b4614446cd4451801a083c05d8451007918a61de874a89a308b42688629090e0222268c22d0c5202242728080847b0014383826d047a07c411783ad047111ee23d84d08bcf07c43fd81ec8817083c0f743c38786102a1e4c5e70d1a) (q (ReplayFast.packedGroup 6 0x30478448db9c06030477048bf9c7e030478848b59e4a19b47d8488f91d239a2437cec10192395a436cfa501923ba2435c8db1cd118f628d863c9097423433c48279f5a19947d8481d9ba604bc06486b88fc73b143328ecc8faf0c6c6d44777a05e199481a43db8a220f6a36ac8bf2105114e0b389b68673009473c406380c61b540128e690cde3a82031c33900c6032c22943398fae19b433480630192008c01283391d8a10ac76687e30a360b3c1fd88730e3e1dda3f1c0c51bc51f5e36a87168d1f146c34746d5804a1b5403180cb1d21018e03188b48dab009449b8063132208cc76080c9018a1b540e7882d10961dde15283451cad1b561658de28d73377c0608e528c730c6c6d940eb8c5606b2042cd5106363ba2031c025010a018c3378e6880c7018c4204085926e0094031808501d6030c0638ea10cd63b3467d8de305a614545888e5681d7009427580eb1d2116d63e087988aa70c6c6c3406389d603ac03180c308a70094748406389d603ac49b80251322018c33486650aa63a440638e691bc63b3436a8e5682430b4c7e940638b6a031c27580eb004a04842a98991126e00141e284930eee1f5c215845307f6167c435886d10e6008c23588770d7220c4352846f00d6018c31c86451d9d018e119895300c6059c72d47d789d603ac01281210aa60f1449b86a5004626123bbc4eb01d600940908553078a24dc0118d1d0d4a12cc18445b58b6a13ac0758025126e1f5c01186a51a6e12cc7e846d585a62c422dac4eb004a03ac6ec45538a26144440e41218fc600942758827024110662888aaa867325ec73f415f9c120c6c69041339a020c6c67441218dee144c1fd886f111e0fcc0428457083200142778b190aa6167c2358b25024212442ef863f0c92180c302845513b62c4c3bb833911c61b542da812f026a04cc5738a2f076206b2075c15f11ee057c33680eb004a1a947658ecd004623ac073415f82be1c5a31cce6b096634ca075c0eb0cd218e23eec1671375061e0c3838d072f0e5c116441d800a1f72070c00501c103ae20e86390cde03ac33780250636008c69c463982be18e40128e608c73057c012898c883b057c4ba8025132a19b473f842b004a10644b980e710d2124c011886b10ee107418d8638932b39844c6c023063634ca4bac025004625d473e480d8a2620324c4c5130a2238fa4a5c31b1ac50a5e14b90fc8fbb09b43d8c22b03aa07b21e9c20b0471057e0428937004a057c06083d30cca1ec21e9c989004a02141e987b19d9a395c67d82cd068a08cc57243d3987e00143358ec51d42008c1248d4108de11a4259816d8d4a3b2a0afc16d0cca057a0b6c937131200944c886a5004608cc61f816d02bf0a740e28145126e26244c886a5004608cc8468215010a001412683d305961efc18087b10a2a13bc539841b0be6057c53847b1a0a629946e143d39c7e38f4694894b0f6105b6002866b07a60d14576866b1c7a38ec70d8d29049212cc0b643d38fba3a841e98ec4931321344178989018226440dc802503e6263472b4991810a262e0128cfa9313213441789890372262c0f9898d868a22dc153498b905e08cc0e7802505961f724c4c085004a23ec67849859d8e12cc69f49818a2a2aaa49bc93712bd25ee18d8d4092eb0c6c69f49738636008c6a2496d8f8209b43f343d388560f4a4b3c2cd059638424b1c29d12ab04bc06648698a22295a42dc30112fd2056136822b045e07c40f683ad1029214e3338ec48c7b260423d451f8a2618ec31e88730a3e2c62406c5111c211f7642d8df281c309b4383822b03da0a4c1294085810a19ac337866701c10ba609f86fd10990216042884081c3008c20c885301c1021601182e9018a032c3ee8085000620340128d37016e080c0f7803906560462406c41901410ba63ee82e9101a030c419c0251d19203601187dd05d220cc43480250006033469e80b704062032434c0c71f9d20ce01187dd05d210640408fce8fbb24dc3ee802310d220cc06280c912aa10ac4af87e30a360b3c1fd88730e3e0a941a280251cad257e0128e7e92ab19a4002895f0d4a1aa46de904d12aa41424afc6691f5920ce042883292ab172c059494b8602299249ec5d10f2d24ee06280cb074924e6002800304821eec1a18211842220141778238874b09041d28a910df31e7417c447b859a16fa074c5d1218d0216074866d0006001443480c9010a24dc4c1847b120103ae0128e74810b031420c800501d611a407080850b82023437c49378832008c346c31b0d1921a617488b48c830b2c0e644818cba1d843a4447b890219740028641218e12c423d85250a0216444344933804a39ca074c66d0832008c34680e901c124b60128ed092570094743491f818a41022dfc82f109a16fa48dc2cb0295245e0018005090203ac2fd80888c7720c431d490180461a2247fcf891de60d147de42b5800a000c12087bb056a0d440b448fd9f021a947f948fb859619e2453c84d105e2c82174c2e9114e23de3378840847b08f413688ef83e20ca40f648a780460ba420c80e108fe21021a0c349164d0ba617480050fae009401183408c8b0c4c322481d9bce030c74a42e9800a23bc8638023004a1f7417480e7000a002440e866d114e3512174c8ef0fba039c17448f184061f32477c023004a00141a0c8eb1a82) (ReplayFast.packedGroup 6 0x33b40c381648423039c4f78669067e0f1425584730042361c6de8dc10f46371428782110d4a35da108c0e713de2ea400188a5068609a439c823f0421143e07389ef00420cfc6c3847313a21c7c382829f1a5114362e8846a88e7039c4f7866d07a700846e1433f81ce27bc33684eb00421582073c0630cda405407380211b3e12cc8098a071105090e12e873882571a74121844502561d8411c402b90fa0084015833e870b12e481987d70d4a3e7219fc7d71b523e7419f8b3509720bfa19fc5131c5a0304181c25905ff1a9481942c98a222744163c2cd029500ae4f7802b1ac50a7e16781f581b60444151419593de064e0198d76805700ac4f783f31aee04de4c180338d4a3702015c137006627bc1e289d109561c14015416582ce036408589968057031c0618d291aa205946e182d3210600ac67641659b822ea44e4882f0cba001430880fb06ce42fc118828b039e0b1486f82bd0d0e27f209bc033026d04ee545811d047104de1e284a9094212ac4e489ef000600146c38ba91b82147c23d85bf0e1e34a46e182c506f21844134825d026e13c4444907307fa0fec237842708d6108c2de82570b1e04ac392803f0f5a0f4a09bc9ef13920f142558dc1000a11ec6e186110b7e0b24163851f1a52284c459884d105e0fcc2cf85a108d607d42378a0c806704dc0618032826f144c094c9ef1a510476001820b161d00ce2758513142604bc06689ef0ac2361c5d4886514d61284254811d0dfa30fc846803309e6152c08b8423027e111419d834904ae282c6e3403393de2ea41bc825d04d229ac250812f07e600142cf85b108d6371c23783f9084e00cc1ac823915b2082c094887080670014235837914d6128432e87990f6a2a140198490823b27bc5d484eb0ac219946de837904aa144c509812f10ca370453584a90942124c5d38bab0a1e143428583f3000a20bc42688b30b7e0b1c1648611026e07d408e854b0aae046c21182a7088a0bfc0c9411d8b7e0b140ca87090e3204fc09d829f02ca047408f810283eb27bc5d4837904ba095453584a1092613ac09788651b8219946de8ba7175600142cf85a708d6064c4518dc500661ce424883590f69064e32e833b03261e6436687b70d75065635085bf05920b1c459884d105e0014449887309e6167c2d3846b08de0fe421688a911ea064c45182a706060e143ab86ce83270cec19f822d070a08c43b6413793de13ac2898a13025e15844328dc10cca36f430885bf05920b1c426882f000a2ea453584a10ae22e9c5d5850f0a1a064c0ca8115022e042c153833b026e08b427982311112072c83981f5070a10b436683f908e633b434e8445025625da367c6cf0d75284e4f78d2901823542507c1c107b206fc1ef82f7020528362a887a0941716f43da487d8042281c0318fff10fa018c6cf8f8f078a12cc504487d80c6144443e80c11b3e3e3c80a8665135b26b4504c6a52025281e010868c93ff008425c8d728e7309a439c49fd861607443d6823893e71c543c849f187321e424f7c00508291fe62a5859f084611ac213846f07ed0ad600282b515351f660108d888d3b1f642e385bd0ff107fe0ff815c8afb1a742a342d7805633a2141c0211b0909c6031802106363602111c2d7097209dc53287cd050600d601a842082a3088c13884b902a215f23adc7b307fa21cc382871f0eb51e8e2ae83050f4614624f5c0211ae51f6686387d908d51b4e2b486d293d306444f2d0e309e127861348a8f043e08424eec0211aa5276e0108d4e882b084c20a49d9818235524ebc00513be11324eac4ad042629aa4e9c0211b9124e60108da28ecb09043b2893893a3224c43983909397144c3c043a18f7e321c1d049c9800a30fc84689c587fa0f0427848998042357a12cc00505ae09dc53284b904b202b2070c003000a08f444c80e0938300846cc49bf987210546b249179aca30e448b4865800a12ac226910f0cb2191c32a87db10ca15d24dec063063626c60108d5c935b001413b84b30fce1d6405688078c5a06b23b0c20b007d189e0108dac8763001425c822305ae09c405683b10c4d12067a086651e8d00ce002828904ba09a4535865d006611ac3ec85690ec212043a68a5b061e201a4c1c003000a12ac22684690c9e19644c18490922f12b45354809a01e199480d467b8cf6072a265c021101100ce00289ad08d21284254870f051209a412e84cb00651c3e002870e8997001423484a90942167c275854b0ad213cc12b82fd112614ec2de89170296087c16284cb0252040a4d7c74d0772296a4d6c45f14d126ae2b484228e1f17cc59c40338846001423484a9094211ac226865d00061b4c3fc82fd0b7a020c24a80330e921c3c08145db800a17cc5628540882b105425685da935327e40d649a581963b024d1cdd9018239324d0cfe50cde3d424cfc6ab204d267675b899b8d5639fa4ccc6db0d69265677480c11c1d202669580c11aa50a8640482a0923f247c7164991841e1f324c6ce0d01823b9a11ec23d01c126168398868903b3d4433690348d73207406286b892f737740628eb292eb25d406280c11dfd25d671580c91be124de6f080c11ca9018e49b802500c625ce3558eb692a737740608e50923f030478048f79bc6031476048eb9c5a031481348e9923e38ea471c8e3019203146f948e39c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197400280cd17f611ec7688a6b05121c9c36785cb09521284459447b819a3b3c7688bfb0e1510be0158eb6885b0b3c28d802b123611ec31e8873118a1b74216842f07fa1c0484180db01ba17c41d2c325024a11d436d881084e30014449887309e21fe4277426794d61284254865d0e720d643d68a850f2104ae002828904d20974001812a83d313cc0efd09707f107563b283a483530b3c28d8005025221cc38f87f7054a0c0419d822d03aa07ba094c3fd07f611bc2138129024d028628989d0810b2fa42268e6a8057018c0ef81e91f1e07a401581a9019609c2015c1e90056018c04284b7201102160428457014219a433681e90056018c001800507e604bc80a9009018a388428d82cf0aa6343c12084d10c92192c22a82670b7f00846cf40a183d2077c0508063137a3c72042c1df010907a60ef80a103d23c940f480a1060700844a541e9835203140ef81e91c1e0c6c0108d2883d3077c04281e9004216fa0f4c1df0352021418180a1005621b445a851b059e154c68381e9076300846bb4303819606547bb425f8042361a11ec25f2091077e35581de83d30324062820303d207ba0efc0210352077c0508063047a3d0c00284151722113435289be847b032405080631e7e357c12c86a51ea5077e01081a903be19a40648063047a26b46cf423d80c63ffa0efc021035219b410a8005047a275c20a80cb018a000c10188a503de0ed413c83d707ba0a2c17c81de847b03241818da8825313fc211408583520314064802b0c720ec40108085025208f43eb8f9c847b19b406580c50192000c00289ef047a2ea46bb8d871b8612a425082890e1e0d0c167851b1276061c6768a8b02ce26ec0ec832f02320ea2094c12911d50ec631c80a1076200846b1463980c6281c7c74631800a1ec21d8c9ef06363c7a16bc183136106a60d486ab0ed9098653e886311a108f600289df086905460a883b0835300ac31c8fa4826700846cd40a1826600ac05080cb038a08f20afc2d30a36154a099c02b0142032c3668132826f0c2c15e41338142032c3ab40a18042098443e80c50d7604bc05081370352057c169851b0aa60b5c35586f7038a0fcc6b6813303d207bc10786708aa711c436a42d7838a0c6c37b82d682bf06a4010887d018a0284355815e8353008413086bb025e028409b86f707e606a42a98d831ee609643528fca8aa7071400289ef172a113431886708353008413081370dee071443e8773018a1aec09780a1000a08540af82d30a3606a46c18c5f030506a600289ef172a06a421a84a909421c3c5088115022e042c5598abf01da25ba130c0a100c63f02050c137131225dc05041f590621c7c35840a1805600842a989fd018a0b3403186790dba30fc05081f500c6382c3558e1c8143154c01082cd00c602840fac51b03ea420c1fe884508de41ec1308d0e81430b3437b81c500c6382c1a280a120f233cc4228233213d27f616680631f1a366c1a29079108a41ec0e681f30f9a1a948054989826e281c4bbc6f7038a22561f9869d8afa19c231cc021005618e22a9c02b00c61a7425bc0c91df1111678580c11c6d0e163558f7683d3000c05b8895070a07a401e8039088a0b921c2c0b7000a41bc05284b7035906560108552826f1aec097819500420e1409b88f584b2001420a86750ae30c0c7ce41378bda35dc0e283f3026d0e1643e8195038a00842b8831b070a1a8c6d44385863600140e2865d1752370c1c28289086a184425484a10d9e172c39c88b38ace2a1412b87ab0f1d22a66de86651b8506a60de81a904d20a223cec79d05eb0cbc17a470b8ada1b3a346c46f0e15065635d8063032a018c45480210d1a3e3c0318673025e367c4d68ffe9153018c441d00d0cca405243ec1c5005608f43b644a7896e129c12b48718ade12dc88747b5a08609646d9423d8d461aac7d28cb7047a410a3b6c75700561b3601086cc8e73097432e87390da60d643d682570b7a1e5a3b0c49b20151d5e031802b20111b3e8878b2b0cba12a459d46bb8d9e1aec01086ab01091aee36780c90d7600840158db30c721c2611186748d7700ac35d46cf8d9e1c240108f0113de3542384c0631df11b3e064802b00421aec366c0051b66105481346bb81921a7603190088d0f0c043df45619dc60304704450f8bf2175219fc11705d30ba41534211939623ea015c02b004215841088b35067e143a33ac6a30d563eba19fc02b00420cfc2dfc31b083a169e3518dc08ac30cfc3368021005613ac288856106361aac7d8433f84220cfc06080210056115c2d386a30bda1aac12c8fae8b4f008401586a30ae30c6c1c2cba9047a37020cac02103290cfe010802b04220cfc59a83850a1f1aac6bb84b9078b1a8c7d74385805600841088385067e2cd41e282150926031c01580850b5e2c64446888108ba1a8c238831b175233b433a8dc0878b34a425c86a31c790e1601586ab04220cfc4e88b35004200ac1c289cb078a361c25c84738d463f421e2c3c511f63c921e2c0050c76252a1c2cd290636383a19fc0210056144c694831b21990846010802b00c6065634681658d563e3a073c56f096a443a015c02b038a039c0318fff103a144459a8021070a36a2073c0e713de19b427583f3000a084406180c70bb626241e289d1095612a438281ab004234a46a88195056a) (ReplayFast.packedGroup 6 0x24fe2168eca927b1a943548ed691671aa475f408590fe22cc042802b085a000c2f88e6a810b115c35689d7010922ce459893b92761a9c3508eb892773afc3518ed692371a943558eb8916724ec48d86a9116524ee00286bd04da22945f4491b8056000c468c5f11cc122ce0158891800630141458e708257000c2f8812a911f000c7348bfb066521fe015800921ad21f6488872090d713243c7486580423afa42bc0211ce507ee0fd8e7a906b0c4c066416b8a2613c40b583fc8c6f20c438f81cf0c6e0a92303c36b0ba2181c069481185961fbc2c281f30602027604e86408ff325fc3c682b70b451fd60108d6c8fbf39cc0618dd68faf3dcc0618e0c8f73045c09f45a3800a25fc13686bd01ae1d143a181ed0d8e168c21140d981b203140648df6888b111406280c91be91ec6256910e8eeb3aec3718ebe88f7001423d40d7800a1af406b897e8ee700846be46799cbe03046f54481890212e433c476d93d639e23b2ce4901823c623abcf170182391a0f4c421221e109c2a581e88e7327646964723935e1d22385c75f01261a6c14d88348df338bc0618fca8db739740638e968dab39740608de88d9b0084735416b8b3e05aa35dcd590d630084730468d8a221e8a0b4c009219605a211fc23f0fe912fe00185f082d3195c0b482b9097d19e669280c11a9918f62ae85e5114518c600284810d7a2f4c0608c168be3277c14545db8a262cd22cece99018637aa2c4c75f0e41161e255844d221e198c3ed86470caa25c22b0ce5f018e3a62268c5610186031c6f644b79e0a030471844819c5e0304781447b8fb6443a217c0c117a910762268213076700845d0416982d2195a1d2c4470b390a2e53388a5040625ac0f781e505160ed43dc4245840a09121bec4ad04a10cce448820515450c9619783e8864300145f2844d1c8d09160f6826d04890b261d984c8849f12e413b86c8848b07940f18a6103de07b4197828b049e0ed4582824485671c8c38d833310f505a615b82b3047e05a20eac12f019e0752163c0211b990ad612c80211b5d09c60108d6884cf109c49f41fb804235d206cce3901823c32015c0630056036475641f9818e393a09bc4810cda19a4808411d859e3d1a070c9a30186031c6e940d9823a030c06c802b1bc5036606c802b023a032c07087e30a360b4c76082c70142272c38288311186036c88b8701064209fc2c48125102207e40fd40e1805609c428980e1026e2cd425583cc826f09c428980e1023a19cc06c81c500562cd4255865d07e62fec33882671d960de4393826904ba2a1435081371da1099e5fd867104ce3b3a070c0e100562672070c0d9038a00ac1f982b501c10b1e06c89611062028215ac6a31d6d09c608e80cb00563b02133c27106f104de1b382670f2208e438a813684e30c4c12183510fbd047608e802b1d210366015811d01b2091e6f180c31d21036608e802b01b2090672b80c71d210366015824701b23adc35186ab1d96107473f40d980560474120824701421c142898b35019e13ac09780cd000627bc2558ecb0d4a39fc15a8cfb02ce036408f83430751091e0158e688483269474841299d26031c72c411d8056047409488b883bb396c0608de6825737540608e4a825304a4108812a82d711bc0934129800a00ac14e811d019e04ac2898b3502521bdc16789cb11861c0c27583f30a8a028438280db0e3e0a9438083250fee0e6c2c4816b1cfe04ac09482cf1396230c0678513166a028438f87f7054a1c04002802b053a047437b870309d60fcc2a2870501b60c941cd858902d61aac46187030f3613ac015833b053a19740668e7f0d4a0d1c0ee84ab1d6d077675c893d1dad05ae19d837d042a08bc116816b03ba0d343b7877515860ef43618a5a83bb215c58d812482d707740a24085800a0214733412b823a00ac437411d823a09040b582cd025616bc43f867882d7090408e802b025613ac1ed8511111241cc1fe84710d5604bc14e80cd1cfe39a43b28cfa825704ac0b54241823a115c01581290d46266c01581c507e603860708eca82570474355812a827715b4211412b8256071408e845700560fcc73f80e10d463b2a095c11d005604a428d82cf0aa639fc7348cfb000600141208a9b06760a9442686dd187e037434683fc825300ac447411d874a04ac288842f04e21c7c015811d068a41e473489d71d961a9408ec12b074a00ac08e8e69059239fa08ec42f025200ac001800517f639fc6f18a6b0eca0d0c3188247023a2782095c12b042a00ac75b888f038a0b1a095c02b1cfe04a4015888f0fc63adc5fd80050512097413483a509d60fcc0e286730ce204bc4328ecb14d6378c3508ed10256099c09d442d8d423b421d2c12902d700ac47b4129805604a41a2842d0a360b3c152884d108a1b7461f86b72106036c06e83fb07fa1c040b58587099a0e92216c02b1d6e223c0e28129042a0b1e1f9898302d904a609480cf09d6258a0eac29d019906a66b1866d1b8504a60158e7f085e033c097829d005611ec28d81a910d60b1c4398129019906a621682cf0a361bdc067812f053a00ac00283f31cd207540c381a90bb634640b389bb065e1be223dc42f00560fcc3f1888f0ce6071433882cb019e04bc14e800508f61dbc1a482a5108a41ec0e78231045a08ac1d7837107b21a842268eca88f7)) (q (ReplayFast.packedGroup 6 0x7560108da881af0c840ea84b909920e942ed80d7004200ac00484d1219612b46bf86a11af113460158009219625da264c4b90642075406380d7010a00ac00480050b0e1f5c4ff85da89730c840ea802b001212e435186a70cc61bc47dc44b988ae075406b802b0012432c1d285db097225c21d2c1d50642030c707432183aa035c0158009074a1aac19085db0cc61bc435286a9134612b481e43218186021401580090d4a1aa433186f90de20c821d2c1d5018e030c06b802b001200142c386ab1c5a176c01084b91b5109660f68a8b007907560ea80850309075604281d501ae021435583a5025e09643fa43a589a2176c25c87f4870b1aac3518f7886371aac3538e8681af0f3404280d683ab0014631844d1f91035e12385db09563adc12385db095600ac004838521960b52042c31b03aa021406b83a50b461324067829d019a085440885e50332008447586a11b75179611887bf060a1792264c31b0b4613241d244d78a361f72264c00512fe09b418084d704550e96264802b0636033c1d244c98636035c067829d019a04bc436808501ae0c6c2d182cb0d3e23140158009208e410420e86a9208a441c824441d8a36200a0eac41d03aa0c6a20ec0d710dd0c6e20e80d709920c6c4c645e5804236e22d1c02b01ae000c2f88f5a8993035c2648fa5025e107406b80210d4a1ed2264c0d711c5107606b88f686070efc26442b58d5609c63518e8083d3157428885e5101d035e0f482b50606021425f829d01ae084400280cf019a0c6c13885130aba13bc449871f11460cec1178269045a0c1415182c5111241cc01580090cc6176c3d083fb150a11bc21384230c4615d40d88651158a163c26081270c0e1bd4392839915290c0e0f482b50606120420e831b0b460c142ae84d50042371c010831b0056002433186e31b85168e042831b099700846e2441d810a0a7406b841d06361a84265441d8e060c0c240802b0012198c371831b00421ce2181c4bf06050ad60f482b500560024331829d085a107215ac2b5090200ac00483c18cc61b8c76642b5897e39a20f4c4bf010a07a415a82111e4a0f0410883050aba1ef428984ef11261c7c451834700563d8c7b385718012441a1e0c2111ec90ad60f483c1056a168a1a0c11506810ad615a8021025e23d46bb42b5890204bc0158009000a1aac15a83050aba135401086a50ae21f942c390568fcb40f41118db08ae300ac00480050ae2161c33189ef0dc637222b8c5711b510ad63558481010a0ad43f286a90d4a416a3f2c02b001240dc4f786630dc600846e742b5825e02140158009000a161c15a45a3878207a425f802b0b463c9425f80850d560d147b283050aba228c26a884d211a13bc7a887e50d4a3db23f2c02b0012198c4f786e30042185a2d1c12f001200142c382590b4600846ac45a38d5622621e0c1e9097e236c2d189950d4a0f022d1c995010a22fc3f285a2917f00ac004800513de161c06089528fcb1574182802b0012198c45f86e30fca1c0a45fc481117d1f9654b891e8b4739040608f1283d3267425f8e7f03d200ac00486a5127a198c73586e309023b4a0f4c0050956431c234859f08de07a2240c51103ea274210ec51308d2431c237859f043908fe11f801b04710bfe0108dc084ab0bfc7ce421da1322c620f3c71f0fca000c1a282a7054a0c0416281f103ce0954118821c883b168c765423d8006230206ccbed12950216042848101b21074004802b21ae08f24bac2cb0d3d1076002841c81b30364004802b0902435c04285db13de12ac4c448eb9f4e20446da44818056002433186e900560024331829d12e9036601580090cc61ba4240800501b204bc4758587047926b64d68fab0d423e9a4d6c6a90d4a412a475c02b0902002433186e911d61a9c82449a58caa2692222c4451f321a9c7d5497585aa168c4b744458d521aac81640d9800a036421786a10d4e11142268974934b193c29f8a0e885f10bc60d498d804236ca318c71f096d12fe01584be890312040028009005604bc318858713de26324d1c6a90d4a0b1a4c6c02b0012198c37480851313008430a49838d521a9482b49779f461a847cf4971804215fa318c02b0012198c374896f0c620b563fc82d51f6925be4b786a70d46415a4b7d0390d4240ca3fcc6a90d5640e23abc0211ba118c601587f8896f0a9c08a813e890318c4060802b0012198c37086e9010a001424089ef0b0e00846ab86a11aa5120625b8511166a00844b78757097212043538d5692df1a8c3508f068eaf1d5c3538f028ecb083c3a281ee896f1d9435384b6874b000c1d24631810a25bc35486a10d4e18c44f78e3d12a700144a9496f8056002433186e90e05254e226877b80422e1a318c63113190e4628883908e073c540608e4287833c3c0608e3c810b3b04381802b0012198c37086e9010a0f04766846d8a2211b21e0c0051db61444166869f112621cc1ed84f107fa0f0475f47038056002433186e10dd202144a9877b019e03040ee87031cbd1dee4a9896f04220774381c511059a272434f884d1186224c15287030ef613c24a9c977019e03044a981dd12e2397a4bbc96f0422254c0ee89718b5a1444166884b09e125be1088dea8d2716c434949638a2229d41ed449987a2193c1ec83710931223e4478ec49297000c73e83331cc1) (ReplayFast.packedGroup 6 0xac00491070226052c06b800509d607dc28890212036157418286a30042400c395826b033e08ac19d82311146153c423884d108a167c4648c3f20f611ac39a81cb08de0d3a0a5c0df0056002486b81cf029607de06b813d0249073e004802b220e037a0a5c51101ae13ac8088021107e1caa09ec0d703d20b340a588930df20f6c8024125a04218f4010833b033e368a089c87f01bf044c09e802b1122161c089813d0ac219e416580d71d62144c10e854d0836037c1fd865310e607dc38288310e3e036c06e81cf054a0a8c09283830736086c40590c10699037e165841b07f6037c32988730e0a20c438f814b01b603740e782a505460c641c1827f0736086c62c83f4843b161c089813d0cf2158428984ef1112200483d83a2827b044c10e813d01ae00947e3421d804a044c06b821d097e3d2a10ec0d70226161c77e80c11c52144c2ef82b7139223ea089c13d02263a44354821d02261a9c75b421d8bae19041b08113000a11d410e86a11d0212cc214436188ea044c3508005043a04f401580091d9609b41b081f103da2364331888f150e1d0c3398a050d8e178c5f4464188ea144c16586f90e0a20c438f82a50f062c6444483a3a0e60fec21383a28baf044c06b8eac8b4b0c5413981f08227009408985d68747000c165864101b607cc4654113804a1aa423a80cf09d604f4066851301ae00ac00181130b4a1d6c37a82eb07460c142ae877f09dd0e8e0028f9519320d0c4be8a8f040625ac1d1814303d51bd6004802b027a13ac37a86628eb73c741b086a11e89169606b82cb0b4a1c7c0a582a3060a3e522d2c51301ae224c37c8b1909de16b42ae9004822711d42c381130056000c2f880d7000a3c7461886a1102a3d121d0c5f11e8d044e28980d705961d6c34f88fb112621cc37c86dd163213bc1fd80dd01b616b42d28551099a044c1d0473986fe08e223ac5870e7222e21b0c00508ea25fc136822f03da0d843fd47b583ea224a3bfc88b1126232438f87370efe228a39cc0250e711de628882cd02961be239cc0d70b0e1c6e77c80c11c411c1e23d8d6a8bb714440fa86f88b0f176c2c38ed08e0737343518db08bb700942ed46f990e6224c00289c48c0f052c44945e5825e008423d8da68bbf04f406b8fc70596052c449887302a205ac80345db8b0e035c80c45878d52177c2c3813d000a1a9c35085db0bca177c2c3812f027a001423a802308f636222f2c7df1ee63de410e84b3004635b22efc6a90d42176c2ef812f027a00ac00188d108ea3b2a2efc587025e04f4015800908da1aa435085db0bbe10342f28e851d02156426a83010046299469a45e5801200ac09e812f08da1aa435085db0bbe10342c385b1000a11d476a855909e61354444830120f6008c6a1826b03d6251411545df9d0611d476945db804a161a2ebc13d01ae3f022c3c5870d52168e06b8f8e8b3b1b843af871a8b0f04bc09e858708eb001423a458781ae225a23ac97f0e0e09b423a822e88f709ac525847a8aab16143f78a870ff51346268854f860a2bd2268c0211b4911ee0cf858508eb0eb41b8445b9aba0084732418f911a205c3dc413d88b600940c7813d01860a746eb86a90b39116e0c7813d0186035c71486a91c15063e09e818f08b6009418d88b31cf1116e0c7813d08b6009449e8e870d423a0222dc005043a12cc01284290d52008c6a34429804634d20c7c13d01ae063c15bc2b7200e1aac7cb42b78d521a9c7c5418f81ae04f40c7822d845a407c3528f96845b1aa43508f90831f001410e84b3027a035c0c780211ae21aa46d3418f9cee1aa4758413d801200ac859813d00560adc0c7802501ae08b20c7c13d00560adc76e86a11da904f609e802b056e063c012893a856f00244bf82b70cc5063e06b818f00420dec64e8da7200e0b64351901e86f71a9c3508c851b320b64800418f81ae0c8209ec13d10c2009406b80c31c4104f606380d7000a144c10e849306f604f40fc855909de222c43b806b0856008c72a820f0fde34c209ec005043a124c289845709d6035c2bb80c7027a15643d984ef08de222c09388770c3a01ac2eb84290bbe17cc2fc85fb031d04f61bd8005043a144c22b84eb01ae15dc0638eb117ee2fd4563888920e60ff41fd846f099a049c30e85d70bbe17cc2fc85fb031e04f42aa854f133104f6563888d102e16c423a8167027a1de44f3418f967e063c4f1437b800a087428984eb01ae15dc063855d0f6613bc237888b024e232430e80250bae177c2f985f90bf62cfc4f1837b1dfa1a843b88efb10b61cda1bdc51309d6035c2bb87b309de222483983fb099a11bc0938457031f059c23a888711da0dec3b887791682063c57b43219d621a9c75442b98bae049a116d01d0d42409206bc4eb01ad065679886a11e6505a67ac86a11ea50546289889310e62c6422d83fc81af035c0158009000a065406390cb064205a40a886570b0e1b9c15c822d0462028441889d508f6445c26480211ba21a846e444c99db61a84769447b93aa11ec01089170d4235aa23dce710d4239aa0b4c0090056035c0ca90cb018e054423d84a902d1054606b81950992002401590cb02a200842bd415182a225ba264c0090056432c25cceb7074b1a9c768432181ae065404280c3048e0084694815113aa38f43518e2c832b021406b81951d21))) (q (q (ReplayFast.packedGroup 6 0x3572049c09303c240f480f802106fa37320f0c0930b620d240f0900107da08fc563888d1126205c318423f8a22103481d41e187de078411f8511048a10343548fb6848b078411f85110cae275437089d2847f0fbc1a48ac701b2224c38f82a7060207bc102823f0d523c9c206846d1f6d08fe32b89d5122e1b842368dc883c308f428881e0847b0d2456380d91126368438f82a70602161411641e1a0361b8432b40d9869216c44f4409381b2144435084eb203241643708447012507761288447041e003c12c415187de2c5206cc1510d4203642a5823d0ce60784070c12f053a091c02a8113004220c438f8b211ad62ee414485c301c1054606c854b03ba054411ec547200d0776339815103ba07820fcc1fd1e9507862a581e1221e274425680210b0635fa0f0c5570aa2327c64d8f970b06224c43984f107fa0fec2d084cd0d6a250c21941dd8cae1b84095c29d025e044c02a83ef003600846d38d2f21522744095870682a30d245638565112504ae31b8021059a374206cc12f053a1a9435080d912ee00843818113809a11ea06cc3ef081a07f406c822d01be00846bf40e183c22a3a049c75f01261c2c34d829b0842160432186510ae6182206fc04f08290366277812f053a015423d80d900420154449871f111a205c097829d0e0e16c406b40d989de224c38f888d102e1e8431b802108de0b340938dd10b3e035e1a484b680d71b8438e401b80d6006c120823f0036035c06c851306c20e0a06cc01b00d608fc08980d701be00ac49b86d505d614442b881dc81af03842898673022608fc06b801b01be00ac0048003000a0fcc095817903f2054438f8975048a39b43fb830112fe1aac06c41f98006001475e855909de224c4ba82451ccd04ae0708513022608fc14e80d7003600ac095815112ea08f400d86a31cd504ae14e80051d723af42ac84ef0d4a22244498e7920f61c7c590823d1ccd0386035801b1171035e06b801b00d604ac0fc80e10a26037c0158009000a21fc36d85590f4211bc28690cb1c9909fe74780c71ca907e60fc8e88825704ac06f802b003608fc00280cf053a13ac1a785590f6611bc28680cc825701ac00d802b0256037c035801b005600242ed86630dc60772035c06b019e037c097802b001213ac86580cc848f224c439816a80d701ac00d824684930b3c20e423b859616bc10ec84b1631079e36886dd105a2134590406b847e0e0c035824903ce008c00d80df00120ad43558d350f9a1e4c102821c83cf09241c1872703ce08ec11f4249847e0e0c2ac82490ed6224c035801b01be00ac3558e610ae207d47414249847e0e0c2ac81e7069901ae11f838303ce01ac12480230d461c9c06f802b00120c64883801b04fe14441b0c2eb1d890c6614e802b04790926393823b853a006c06f802b001208f475a82eb0a220c62035c23f070615640f3800506c216bc3b5888b111221dc839823b00d609b411781f106762c1a035c6a300363b1c215824908b201aa13fc01b04fe35141d0c2b105b108ee11f838303ce0d8401186a30036037c0158571074208ec73443a19da626446a243618ab20d3600d8e670036037c3b7802b0012198c3ba851103ea271a18cd1071d75079e06f800903ce1e4c1d042eb88561564557427f8036156476383a31da5087600d85591d060e8c73e41e7847e079c175834d0036037c01580091cc20d1410e91071cd908762ac801b0a2213bc35288931cd61c7c153830114ca008c69941e781be00ac004910705d60d3411f801b01be00ac00480050756087418c827f0a22435c76481e70856224c439836109e10876015800921ae08721d5c02b0012435c73743a38a2213bc4c2888885d7006c1a68e690056000c1d082eb039d0e8600d823f07060d3473485591d9a1444277888903fa41cc4348ec48737142c55743618b3e0eac1fb434d8036037c015800907820d8400d834d068a39fa1c1c01b01be00ac1a7c009069d0d8606f802b0012441c11f87790036037c00280231a8a0ac4135819f0fde08ac1b1820b13ed0836158826b033e1fbc1158363041a27da1a7d0d71d9d0d3628890790e3e1be218cc00921ae3a1213fc00921ae3b6211fc0d700363ab211dc2cd0c0e0f6a10ec009219608f20e7ca6713be080c4b5823b0e71006e01280d7003607dc06f80d70056002408981cf202e157418287bd220e405210dcf490ffe3d1a0fbcfc1018e3be20e7c01b01ae1c6a00dc0250035052e1628b108037002401580df0036035c8658fc08037037c06b802b0006052c00d85110ae20e8200dc14b01ae006c089802b0006073c2f88f48839f18f41a285f11e39052e00280d70036044c06f802b09d6052c2b881cf0a223e4c81083450a9e00842cf85af0e5602cc80141cf8056037c06b801b022615c40e781e90c7a0d147c941cf81ae3e5481082cd0bb61a04802414b8036035c50485a2827b237c39a41259f261a9480d401b89d604bc14e80cd024a044c06f80d700560024001801b0a2200848838f47192a1cac1a1813d033d006e275812f053a03340018005003618f4010833b045e067c12e8269173608fc6ae401b99323d2400d8343151e04f61b1823e824b037c0158009038a052c092910709d604bc14e80cd01ae0fcc4d282d900421caa092c02b0012037c86b80d7027a441c092414b81be) (ReplayFast.packedGroup 6 0x13ac06f81251b8a060c0c984ab0bd210842c685750c8609820c1c55d060a13546bf83450a9e228c352859f109a373461f84ab0842099c232412587de006c02a89d50016049412386f70306063c0d49106831f0c142ae84d507de006c02a800b002235aa0c1c0111ad104964ea80550902060c092818f03c2144c11e8d2883c30c142ae89d10c7a13bc55788310676222c13e88c9046219ec39a418f860a157426a89d507de00dc6df88a9220d049624083ef0036015400589d5024a079c11f418393aa3712035c02107de063c035820d0052063c03581e10436006c0fc81510306369a106c7931e8507e61a2802903f208344498513158e18f4812421b87de3e5478e855d060a13543c98f9683c30fbc14e8555030635743c98da680d7063c014803700360784035815083c336946ce868d1b45063e0f08d9f009e0fbc00d800b045a063a106c6a9001e38a20fcc3450e3e160c45181f9204907867c78029053a155410640298436008400d812f005208d40f083ef04b10786148823509d6006c0978029048a00046bb81e10a22185c0d48bb3051507861a289d103c21c6438f846f096e0a9c2cf830108ca07bc35284ab04063592122c3ef003613ac005823d07862744382871f048a063c14f8d7a85230fbc00d8235025e00a412382598dee06a4206424787de006c02a800b09d608f41e189d10e0a1c7c122829f0022359a122c0111a3d08f600d806e846b008411a801b025e00dc0148d770d4a370425585e90a9607e46e387c115fa1f9c14886de846b006c097802900aa006c010823d048e08d211fc06f1a5908f602a801b10621c7c590823580de34a2014c151095a21c42d28421035a00a4186418f868a0784237846b0b3e13c44f2818f0d29086e2df85a5025e086c056c04f04ee12cc4d480ac8437086c442422d8a26003c710421b8436008402a81af07de006c0a48d5c843701540d7820d80aa0fbc00d8021001600340078ceb03ce348a0d7c26b056223640d7420595fa1b2c2718a7883cf144c16581e7210507e61a084d483d3111c34d41838b620d2426841378562060a01bc025006d04ae288812a81e703cc089c6650af9038e3348332806f038c01b84eb022615f40714125853a13ac6778017002a359c1e186bf0c6e2742089c66501e709442a38447041e188c34d858f0ae9038e01b80e301e600840928113056e1b8c332855d053a083c0f6840b076a0c5c19787630d36109c1cd8720824b03cc2ae830509aa00840718137024905e61f78178826f0fbc10781791b4e1f34116412581e60084071811383fa083c089851103d218f41a28f1c8227368c3e6812481e7038c01b8f9501e61aac80240f381c600dc7ca801b07de00846d2815103fa083c835800f1e9207bc6898e27060208cc3df40e381c60084089829d025e157418284d501e6199409b9107000e08346cc86a3041e0f240f64137907e369a079c3ef02f203ca089c021022614440f4863d0676067c0fe8d5c822720fc6d140f38226369a071c037004220fc6d240d9808e25f206bcf550d563ca2037c3ed18d501ae008800f043637f201bc0d901ae00dc2d7806b07da05e2035c75f0cca13ac10781ed03de01bc34d85c306020c54273829111ca01ac14287ad01c503662be80d903fa3d0a06cc037041e03643f785be81b3083c0f783010d563e4c4a783da80d719942ce806b0a160b1435940d7806e035c07983ed0d4e036411a905881b31a9c4b180d9084e108c3b2878c81e70fb411a86a70902416206cc6691ecd035e01b82050b5e19cc06b813701b21b84079850b0a2616243538f4b05e638a2079c0f303f1035e2d783db111a224c40b871f01ae07e2102c03708ae0adc01b85af040a03643708665025e0a742068007022608f428585890b3a0e540108b9b0486291a11ec665053a03cc2f2420588da406206cd0230692083c0f78301067e135201bc3f3006e03641f086690cca1a720eec69f13a1060e026818281b300dc06c8ffe835f1fbc13585a51409036606c80930cca19a444a40d98ce6024c33480d9110606bc0ee8f4283c30ff43d0858310e507762df804f03ba0d147c741dd859a424429b9078835f01540958c3105ad04ae02a82cd0c6e038644988731389024e1f790d6806f024c01b80e120724064255910f08421a2c34181ef0e8e1b12070c03701261ab4070900700421f92070d019095608f201bc09307e600dc334866501c21a7411f40e18cca19a40f080e081b314444414037812604ac01b86e10f1a0362079c75f0dc20d242d88ac708c6223444982c511c21c7c03582a70f360c0436c878481b31b8409784eb024616c464282b70cc60b640d7837b0322240a01bc01b006e0fb406c85130a2238c40ee80f30d523e8206cc349158e0364449871f054e0c04532897f0fa100de801823f0a22118c16282cf1c3a081401b412b87de10340f0812a847b1e34210910f0e8a1d040f786910d8907862558250825707f4070c1e101c214443548f9281c30d2456380d911261c7c153830114ca35742368da2812704bc275823d012640f480f8245058d024e11e80932072199409784eb2032091407c80e10a221d5a070c0e10255091602784ad0fb61ec211ec0930d421994334867307e61a7411e8511101108fe79f846d20050786097829d022624e4288846d01b2)) (q (ReplayFast.packedGroup 6 0xbdc17c8549012a0d8420a80d518ae302c5e38c530692106a06ac1bf0382134422a8c2717be059c4e6895901aa26d222ac4d108aa14345df4455837e1aa45f2841b82ce146c4e64415837e31f46228c13179a0b3c268816713690d861b08c450d52320a1b0c09506e6109432a864f05ee15241ec83df05f210bc1e8836f082a0d84027807d096e2dfa20acbe50d522f121b0c3730a6e153204ac4250caa193c17b854907b20f7c17c842f082a11541e8836f00da191c0de81bf02b2106c23a8361012a2dac5bf8b75096f2e0c2b08b7085ef105421283df07b2277c00782f6885f31b43548c40882b10941ec83d106de01b41ef8415085e031406484ff09f20be425b84c518d231b46208b73181e2f2428d834b099a2baa262c4c50aca1aa45f244c5898a2dc22b2cbfb037a0704268872f059e1aa467044b787b20f7c21780c505f20f441b7806d09fe03245fd81bd0382317463e8c45179a1344167872e885f0f641e8836f0caa0f7c32784510a7e0f6c09780c105f210bc63e8c45190631cc5e683470a2a12da217c01b197a3304625842f0ac30d1c286c51b096f0b3c55b4425896e1154212800303860704286821307ee00ea2abc02518e114365fd850d0a2f00845cb450d97f6006c1d944b787b20f441b7806d17f6191c0de81bf0c9e143428b8159083611d41b0854d096e02561258bfb012a15560108b92812b2fec04a855180422ee204ac1c3037e0d1c2a78b97173a11c453b8095128d153e0108bfa8a9b2fec2a1c02116cd14de024807c8a430094623451786e62fec0108ba90426143e0128c8c8a1b14340158c788a1b1b941f8866289c700945cd44d3804a2dda268c345068e30b2266c1c3037e252402e89cc898b2fec1ef81bd037e0f641f183d10382315c5e38c0b0692059c4ac898f021e273a25fc0c9097d01f6006807d0105106e0de81bf00a6106c0ad44bf837a06fc25f407d80fa1eea25fc5cd00a6056a0ecc3ed219642fc1b386f107b2193c13684bf03b20c4c2af81d083b30b0c15e81ef03b20aba25fc3ed219603ec15883d907c619b42638253010601f41fd44b780422e521edc3db18b912b6166871089331bc41b382c2890f0d9c0b9447b8a262aba22cc26d0985020e0e181bf001a020a20dc5cd0ba211521b6c3d907a2172c036836d08b2106a23ac04b083511b6112826d03a1117e125808685ef0bdc38643f78caa070c32c81c107ed11661ec83d100a601541b6409d85960272204c4090a0d115622881bd037e0f641e8842506de014c0ac44518c8e1262219c021173910a61f690ca86e7191c1ec864f07a20dca212c64707b2193c1e8836f0ba601b220dc1bd037e0f641e880c90a2e26ca1b9c3730bb201b220ac1c3037e001458443fb972e00845f843f78072083c22a43c98c8e06f40df864f02b605641b585d280fb11bc32c864f07e6092c269807d0462000c0e181bd07922fa41438021172101f612583f30cb2193c26983d907c6094c1fb824b00aa0fbc03e43f787e60fd632c864f090d0f76374873a87b7006c65b424b93be0f641f1824a8793070c0e087ea878b14d429c825687870cd40164201840207ba1e0c6230ae90eee14681f1077608e21bec37d02590eae18e830d0b16188c2bc43a3884a157c2dc85ff06190e7e262887b0b2a1412146c1ef051a07c21cdc20704c607b21cbc26503da0a6c36443838d8e12d4233433186620b1a1bec5910b2e14121bdc58b0bfe095a1b0c045009217621aec541109e150a1a7c355052906861f781a0869b0ed4450422b851e08aa1a0c5290521063628a89ed2105041619380fb08a242fa07fc0ff020a18040c6433f867e0d042d785b11fd50d067f785b31fc10cfe7798ef10b5a3bba19eca490d8d0cce59c84c2863301541ae8269045d0c3637980cb0a0d0bce26e86c111c90bae2fb845f0bb10b66028839702b10b5e44f857681d7029407580a8858f1bcc307418b8c02062a14fc35d06ce119a148c6e50a0d0a2e2cc849c84cf12d43f842618dca14b428242598bea162c30d825684ab43d420b819d0a0d093e0f98710848f43d4209858b14c509160ac862102c108fe23f841281ef2c94302849080f701ec07b8170847b014c02a8ede846b1b3c52640658b160192116c67504a9086e1f78520841b0fbc86541d387ba0e7a0d7c04d035d060e1f8852082f71bac3194073802601ca09fc6e506790496029850c81d3014c074407182f60562035c3ef0bd500de02680368053009401440378b0a1fbc0cf81af075a1fea014c02900d604943558037076200dc0e98124806f060c0928037053a01c409b813f03f31a8c17f4071830604943538037053a006c03886a3058e0786136897f03da0ca418b83b90fcd060e09286ab030607841d841e78a1e1e420f0c1250306074e3558037078a06a612787cd031f0a6c36f4183824a00dc097801b0306063c351896d05fd063e00d812f024a060c35380211b8d060e1f68871009a1fbc2d2800b035a009c143412583aa04941118254827f09b44bf81ed0f8e1f9a038c3ed009a09ac2c287ef00160ca418b83cb0eba0edc113828703a601c2092c021026e36a208dc83d0fcd01ae092806b06760d147c78021023504960148ffe8237067c6cf406b8b5e01ac09f881710922234153811b0ed501ae08b8694805300a40358021006e) (q (ReplayFast.packedGroup 6 0x29632e80a50a11101e2e5850687f7197415489f2877f0efc40343f785360ca405943f58f821b1a1f4c35f0f320ee416143e3887a10821efc28f017d0f6e30e84c087b319ac372885487a30ef423343c98a4e0f141d986490c7e107c1e488550dd615e21e4c52707660f1420f864b0c9218fc32e86670a0e00142358579119e12f453282770e8e1f9a1e2c411081e000c1ddc65d0a0d0ece28085030cba20ea1d5c4ab1042149c29180d10ad617a219bc66721162c2c19b881910350e762c680d086f71b94298863486f317f427080d086ef3d0c7c782331a1d0dd61da828686e70144115436f8a460342069c0e9125e17441b580d286db15bc88743619c32387c6ed8e15005237ba1abc0251d090d3625280d086672ccc79b8f5d0a363802195cf77059a3ec2090c32b05960482195ce17059a38fa192c33b0f2d019e03380388647001c33142d986ae0b6217dd035059a3d42105c207041602ca17cc4030496108a17bc6e90b690ac626c84490825029e311841309b2091a02dc6e50a5a016a01ac1d7033a00d4053405b80b61412144c4db09ce2bf212ac2c3057e1d741c480b280b7016c12a428780b60c9212cc05b0699091e02d824684af016c1e2424b80b60dea082c05b0209090e02d82588473016c199423580b60eea071c05b01c508ae02d86bc81b3016c06c421380b610d20ecc05b0485075e02d84a68387016c38741c180b608d20dfc05b0b5506f602d85dc8377016c22641b780b614ca0cec05b09d1056602d819c803f016c00f415780b62812093c05b0739045602d8a6a8223016c1bc410f80b60a22086c05b07d1042e02d83768203016c1ba407580b601d207fc05b2229035602d82fa81a3016c12b40b380b608e2052c05b221e187459585050c1a16a204ac8cd115e1d5404a86af0cfe19f40f9842703de108c180854b0a3102563aa88cd115e1cc4399854b0602108c0f78427080d021e205862f06560c8a041c04f016501f605f81d7045501b61f5866b08190186009815080bf1bbc280405b8382016c0e180730a1e2fea02ec0030811016e02f805b00ba196432785370921017e1fa805a80bb016c1b083f480b701b45fd81c3037e07042a78b970562092c043807d16ea042c02d805f00ba0184491405f838606fc0e0805b12ae017c490407d80da070c0df8087012a2dd2036cbfb004201b403e812517f6020c5c6821301a1020e052808300b201b403e812517f603540008005009e04445d08029172a0454080865507b2193c0e085410a7e0b9c07f410197f6195432381bd037e07040808b8702ce25744cb810d021e270c4f183130ae904560df81c10a1623540808b868223191c0e1865903820db42e58a4d08ca0444261841f007504462e584ab036e0eaa06ac07d08d2029406a821309562e4c3528bae81ab01f45fd80a5004a311c5cd82f70d4a3242052c06d00fa04945fd86470cb2049c02a8a5f0562172c2a78ba1171a00a45ca81d908b242fa041c07d01062fec2a78b670426134a041c07d0092020a04ac0950229016e0df81c112b6070c0e0896900b6249204ac1c3037a06fc04a899300b624d204ac1c3037a06fc030805f124d01f606a82b100fa070c0df824b010e2fec0e08c4916f2277c6198233022a042c088407d8386035415881bd00fa029413b86ab0d46314203ec00101aa0ac40e181c1007200ec10783f7035219d2036c09502ae01b40ac83d1008e01f20acc1c3037e117c5b8406d82b201b41b98157038606f41438bfb037611c421941bb97f610cc323864f0bb22fec0de81c10376153c5c685b31466042c4bc41bb8aa22fea036c159012a01b40dd8c5703761a9c6244159812a05641098bfb038606f4143852085ef013c5564159812a2fec2aa8bfb14be00842718bfb00422ee425586a1175d055e04a8c45038606f414383fa822304444914115838606f40df8a03130e01744984095812a1aac3548cb0822306fc0e0895700ba25a204ac09501ab153c5d44095809e1a94354846909663372036c647037a06fc32c809501aa014417c81110676056403680c907b5044604a80d506de044425f8bfb038606f414384328223055c04a80d505f20dbc1ef859f17f6070c0de83b305ee01441e48111001e0682088cbfb0caa070c0de864f0a820444143877a82232fec0de81c11632144c449871f054e044408a8964876702545fd81c3037a0a1c1d94157812a035417c836f07be191c32c864f0192055c2e983db87b6021448e8a5f056211621efc051037a06fc093815b0192006c65143d197f6070c0de82870a850dbe04a8bfb0042070c0de82870d4e2ee2036c647037a06fc327806d0862056217ccbfb038602540de82f886c32fec28b8bfb0426155a06ac09517f6070c0de80d505f300841438b9681ab02545fd81c3037a035417bc021050e2e5206ac3d107b20dc404a86470c9e01b42ec827d00aa114406a86e505ee016432b83d907c6122206ac3d107b20dc404a86470c9e01b42ec80d500aa0bde158807d0a9903565fd81c3037a03540108287176503565fd83d107b20dc4323864f00da176422880d5056200845c640d597f60fc401080d505ee031402a8c6a85ef070c0de8287170d035632a83df037e0f6432780cf02ce0b3c28d82f90a9226ea04ac65507be06fc1ec864f07c60f441b78425085e) (ReplayFast.packedGroup 6 0x13dc1ae85f3156115ce4a68aa7084115a66b88565804239da2b0c2cb03e207b4127c301049d154623e80d08a7f14fc056855113de1a942abcdc10aab0084765455180c628222a7c623021213022a4c6ab1c5914fe10a822d015b001428d80ad044606ec2a4853e8a9b008476645498d56150e2f6854180423ada29fc005015a06ec111851b1cfe00842f6451d9af6008474140ad8a361474056853d80c63e3a056c0ad0d52018c80c40ad8056199c03180ad202e1f0475687e704ee16fa056c2cb005619ac03190150d3e2314333900d1006145480480c91d5a1aac7ff80ad0b7d14760318e210a3a146c866451d800a06ec716430f8e920c3c28e453980423a8a234c0211cc500ae2348539005612560108ea088d300ac031849508d214f224ac6ab092911a62348495892a27bc0158fe48a7b04dc7bd446988d219cc01586a303523fca29cc02b1b2914de18289508a6b1a947f641e78cba079a234c4690226125601580631fb5079e07387c103ce0bda234c02b092a3fc423486a31fc511a601580631fb227bc2348d92892b00ac0318fd91d3e06a40108d9288d3008474f4237951212520ffc0c1024a17441b581990f3208dc0ff41598842001488790c702b211a222cc5b701a10bb622c82c2835b0edc0d640878026217421e8109010e10820e3c2ed038d11263798448875300441d44163887a058a1f4c6f107d1019600280648577031c15d442580a610921ecc52d07b1047e009811e880f1bbc20341718cce05c219ec25d067908fe00c823e85d718741754533802217c2244c0c309110e4e1c7839281c717dc07143798b260de2181c62d060514961f590948a431bc41f4886a809305441f7800b00760124479451b800a08aa28cc0211d2102fe05f803a8a1f0b3c28745178b2200ea0cec56901a102fe0688591017e0a640ce450d8a1a383a018c11d1f8a00c4797450f85963da2286ce03046633d208ec11d05960b34712411d823a37f2080c101106d0ebe1de83af0f210b2631282c88a1317dc30d80d089ff17dc30e90e689f718742de84a101a1128e23385c501a105ee0bd8313094513e624381050bc10c5618a830f01650b6e16d82e1016513a62e5846489c7000c043842289b71a8472144d3809e06ea1c8cc3f211a0e42257c643095d03ae02180b701d513461f68085001513363788367217e001416044c5824e105a02dc66b00b501e61f8805100f2002a261cddb1bd215646ef42458012001c12244af895e29f225fc8ad1f850e4e3c48a9480f70e4c03d447988f2034223dc42b08f512de2968290896b128441044a7857e128e0b9845987121d74146845889130b7c1a74475809e06fa056c0ad09661d62233c5090a0e118e2b5852701a1117e23e84790952049c4d580d088b30cbc0594455800a1974282856b0a0e18340fa85b7086e0342228c4a308d10f0621183c10841028e31580a30e590176335852d0dca103c02e90f4869b12d41a6416390ba058c210444f85ce2b721bac65d03de07940f6837503c5113630d85d8882709d43f383b903e10efe6b780211ce90ac674d82a38042363a100c30b040101b60368813036509e6378841283eb000420884610841075e2b6813b8a1214148878b2b0c3a17d456280d081c7187426c80d0810f188c123403d8cce004c2a385ef02ee09442c585fd0c460ac40684035887604ea00fc0351c1e021c7d8850b1cfe075c7d2800901c63ddc01e8fb50de2198c01a8e0f03ae3e9400d8f8100c6100c00f8f8e807b142c73f80871f62075c7d280351c1e038c7bb80c71dd200f47d68ac703ea222c4448fb311921adc3aa855d0e621dc437f40e380363e0400182cf023e3c9434f889309de260407141f5806a383c0eb8fa5010e3ec4285812f158e033441a888903de41ec0f989610c8a3c9201ac0870a1639fc0eb8fa500363e0400180cf0186030429c80e50a6a26547bb80351e4a047e33785f0806b3ec47d2803d00363e040018005059a118c7da8fa5006a13bc55580e38a9621747c740359f5a3e947d887a31f661ba444488930d6e1c7c38082a30ea60c0408f874b03e20a3431283bf0f861f0413c80350ae500f600d8f810006038c792844d09de2224449907b007a383c06181f51eed00f64b081f3007911362a5855b10363e3a0ebc95f1f1e031470780871f62032c7bb84fb09ee39fc21184270b26075c08f87f7109a30fc21e89f51f01075e21184271c1e0b3c001843b01c63e0479286d713e9047e1808305116e3ecc30f874c810f021c7d285250a5213dc73f895f1f1e443c0eb83b0810f39fc08f8086836f0b2c33b411f80363e0429e8e0f087a007a084c0b11041007e2858003019e1084211854b09ee188c7d280b1036e007c7d88f2501b70b4c2778889100241ec06d8961023e07cc3b44087804a3e3a01ec1ed07d6113c00985ef0212021c01e84e50016026403483de88930df42cb82e50661104e1b3810d8582043416141719036207c21d81638c46104a0adc16302b60e340b84435859a08cc3d4427d89560452086c327123a09f4543810c855b0aa415681d0840b1f041024413803a104c87a84d904ad10ce371878c886301540df442f82b627ec0b04425809601442f6441b8d4e3eea03cc05111a6173c0cc836b00f2058220ac0530ba229b2204c52f11a5046e136811b12fd))))) (q (q (q (ReplayFast.packedGroup 6 0xd7e21083ff084213842fe8490866b00040dd42538956207a113c3b5075a0f3c1e58253044d0b8e065847482e71bc41af817302de0ee41fd889c85bb1eac33842db803e197452c427f8be6164c0684259803e19741a8827e828709741a880b2823308fc185801f0cba0524452820300220b6c0a182e305ba096408c4143900a050c160432d803e02920cbc5c10b6e0dbc0cb42fd801e0cd20a4c01f0cbe052216dc8a5040600e2161c01f06590a3e4c58d0f19f6008417e8ced04461a9468d4175803e1974283866505820e4c161409985b607e201cc001007e00e404c828f02e90da606583a3072a0d3a03dc00300020da43d281250ba201ec0b04353907a0d4a1c1c0b3072e09940f683f707050d76189897e86a729fc88742df85be0d4a19ac65f15c50cb62b680a485fb33b409b8d0685db0bf417688a885fb04dc41382fd0d561dda17fc00d029d0bf617688a901be220c01287e285db00843f142c7831217ec1a042c381961bcc28282c70e4a0cb439f839e857f00642418410857b157432642af85da0afa14fc399166d02060408d9a851b082c0f64071808a01c20a7c3ef029d0a0e00f865d06260a7c13fc22901aa0b0212ac65d10e90906189823f851a007c32e8255065e0afa043c163010d07e61a788e703ef0c2c05941c38de20b0c3cb82c1072a0c9c0594129803e11fc0bb4063803e0014850823f134e17cc2c984b101a100ae21c860a803f00ac337801f00c63d0c0948d6313de3d4433782230d463d82094c02b003e19bc036c0211cd1007e031806d03fe007a040c0211d55007e036801f00c63f04031806d01964024031806d0186007c094808103ed04a603680631c410206031806d025200ac33780810cd6405416985151622343a094c12900da13fa094c63900db04a4061806d0386383c2a489ef03aa34a20e1c02b0cd6070c0fc80db1d9907e6015866b038609044f781f8848300ac21e802b00da19ac0e181f9046f1f2c11641f981b60f4a0e1c129019600ac760843d03861f2c4c641c380da04a406581ab9f4a0566352904281b7036c42e402d80fa00b206dc54b01b504a60ac8129003e361c4f786ab1f910566036801f1eed04a600f851882070084749406d8a3601b206dc51501b5033e4a081ab0c56443a036c137019e01b407dcdb3015b0084760406d80560014335865d0cde0abc087825d04d201b405680cf0006030c08481370cce15cc07d81590952070c11b81290aaa00ac33581d5020615320eac0211bc504a601586670ae619ac6e08dc31a52040e169851515821abc56140fb8aae1a8c26d40eb8fb23a4a03ec335116101b609b806d00f903960108e8a80fb033c4aa807c819f04dc01580c5019e12d40ac84a9087a21741ae85670aa1033e015813707c60314015857908462cac200840307b60eca056c0fb06ce0af4185831303a202cc3d787c880fb01f409b801f04be090203ec0c7018637cc056813700fa007c06780c70056032c78480c3087a2174210835d0a9615e422f88251e26423404a40cf818e04dc4ee8128815b007c015866704fe04dc4ed802b0cce09fc09b80c7050501f600f802b0cd63c440638fd2803f007c015866b00c6405400f807d015903363138eba815b00ac33580051f621aac35290350376414a00fc02b0cce018c00f900d015a03ac072807d019e007c0158667000a06ec1c6904f101e2134846902f0aba1daa056c0eb00fa007c06680c10056199c03180ad1ded03ae03e801f0056199c7d686a52099039600f8853005501f606681370a3612ec036c07d0056000c21e885d0842188c03640cf803e0334067802b0cce23a2036c48f0982104426f80e500e5007e1d882ff01d6033400f8ecb1cfe1a8c03e8eb6803f0bfc06680c5003e3e9409b898c803f0ec417f80eb0a2e07e406680eb0762132c015866f0cd60bfc28b801f055e0754015865d0006001425a81590952117c0e1846b082210e420f84fb05fa1c8c0368102803f00ac001801f1f5e1a8c7ce815908be1f3a28bc9ef026e3ebc3518f9c899704f417f8fb3026e132c09ec7550aba0c1409e880e87630bfc075851b04460ec473f42ff81d60b3406680c5000a085417f81bb071a02b41a282a5108e23244cf86ab1d6e1aac29b903685ff03ac3528ecb0d5640cc4f782fe81d7145c29e80cd018200ac33380630d4a404c13b841314ca03ac18084351a1d14f625d853c89ff018c7564381890a104203ec02b096a056425481c313de000c002843d082211fc23e807d07020342056c005037602b406084ff019e265227fc6ab1e010c3e1878750871b00140dd829d019a0b54015887901ce095c00281bb018a0304333865d0006079c431876707120e341c7810307ba01b427f8285083e104228bc06307bd0336031853f019a3e3c25dc063026e0f7e6cf81ff80423ab2066c0ad019a27bc09b822c819b0334015829d000a07fc2c084b509520f7c2118401087211ac06885b709750f7e0158561096a12a40568003083e0d7423f847d07be145c0684581815a16040ff4579883e15e22c0c02b087a21742bcc35d0c46123a26dc5411b5107fe1f1802a819b00ac70783e3026e00ac0568e3d0cba000c06680c90212217431184c103fe136a066c29d026e033469484eb004223da27bc59100e50d760158003000a10442108423158a) (ReplayFast.packedGroup 6 0x8261948208879f0fb411f41c387d2070a169c2d30d1d09060dd8240828709a40a143378a46118a0fcd0db03f109660658448839f05240e74247803e1832061c0c3089d0196064806481ff063c1b980fe830325fc1a9828082e3008473f412184b2198a03acdbd00423b12032c4a30b76119a01ac443042a0534032803500ea206c21d8171103e10fc1a6814508c6204c12384fd0c0a048407e40759036207c2b58ab1091e130426e8075066d011602280c90c7e06042dd842e8793007c0534079819201e21e2c01f0ae10f0e05c80d0877b144c3c088a6877719ac7d0430386061e42164c78f05921e5a1dcc6a320250ede28a87dc864715642ad8ea480e30dac497877d00e2172439642f78dd21f044f882f6814b1bbc191860d0dde0c8c05283b38ad6094a175c6ef05d50ec626e84bc85ef1f0437482f70f2217e42af43a38c920f02123c667081d058e0b18246853f00a4765418d85a6063210dc01f043501fe092841500fe066203dc053018e01ea069c5d106d624bc0cc829f01a60ef43ca439d803e138a1b7c0c100dd01ee1f7807b00150476263811c86d335740dd8d6485cb3c740dd8f2683bf030c635406388fe077c031414f802a053a168c20d003e09e2137c53109ca0502102c407149a1bbc2e580b50ad60812120c21b003e29342b585cb016a101c1f7852103b60da2102c26f0bfe1e5c102878e844f0e8c0e5411b8236217207fc6eb026e019401581d70ada2c5c28d8b2b061e2ac407f417b8fde1614135804d06520c5c1db82d1044d051e21e885d08420f04311848f05ad02ee00f8476813705ec120403f887a217401f83c080cb017409f403f8c92194416b8065091900ee065836f066a00ac1f5801301e210f40a382e5084200ec01f8299013602ec098439790f2118c085426384c620a21afc39b01310bce1ac828c84a3083c523857d088e094433282f30d310d2e34283f4831f046c048897f04da108c0c783530d8d0966188830b04da024412c838285d716e442c429185d604dc14842eb873a3c0215fc34d072d05d6173853102e90a461488e56849f0244127897e81ab035411442a1905e213415081cc85670acc07941e9841e07a2159c57d0dca0d7a13ec183003e1bbc1b484f9090e436c159827d08da0a0c04842b386d21784156848684fb0da424b4105820a1262078c34b0a5e0314053885d051203c4306856b0a120afc068405d8876199c296805d103e0bac20742618a5a098425b82b30899029e009885d087a029c210413f84fa04fa1d5c0250d710e8e1188228820b041400490ca820b1bc40828007219504161b3810505810e763558ee8873312641c9c01f219508fe11f90ca848309040434099a1b602621c6c24121650e0618a80b30c5207c2189c6ed06260aba123c013087a108c084856f048d090e18881f6827f090c09f802b01c6443a13ec56d0ad6159c335852d056609f406843798ffa02ca1b7c6f3094d075e37581d686bf19943c643418b720d02129c0d1069a18620a0c1410075082610480b282ef186c1ce4049802605dc1f1843d10ba094c00f84a101da012203ac66b0a5a04fc03a840e84a70f8c42e84a904a50d2e00e852f0f9d094e00e84a1083e095c20841bd84a606f219ac6f3019604ea16bc439158a2c8a129c5230872094c306840e837b12d416b8393095206f2198c6f301960432121c52d0dca1402094c1290ad6159c12184a1083e118c1c983c4825320842b58567048604a216bc4b502530e4c2324019825200640a74017802e053a05cc013089602e401d42b38cd61b9415986030bf20f62078c013087a0a244118253082203c432e865a857f149c1dd82d68177159c2b5843d0662034415f80bb0a5e0f0c03943318032149c1c042d78a4e1fa2167d0fd14f228fa13ec43704fa103a144c437164609f626c882084df21d41648850833b15bc0ce42538006007c87a405d88760172102c26f0409090e23e8478825b0b94198812c840b15b416441df809e11420dec3c901a106ee102833500d606ec12182cf04de06f425584d307de17a42a58421084e094c13e846508de00846bf8d4903be2b5a13ec421084e152c275859f0c360b5c01084ed1a9235ec014840d048235b2129c2cf1cfd090e13784eb037a12ac0dd827d096a094c2f487db048610f40fa427d859e09f473a84d30511094e25585e90842094c232430d86de3a820ddc05303750b3e0de84d30d5208541e380211da1063e348818e84df06f41a5826f0376015482486a91f4909be13784ab221e10842b3839907250a460108d5084df134c0de84ab04de101401083c684df0d7c255826f037a081419a81bb00aa443c210856b0ace109c1cc839301a2119418682910c0a11bc72b83f910e61c7c7488ed106920a9416281070d523a0c1678dd686970d2c1bc838d1d410e6632181bd0956139c36486c5221e15b41e843938b8211621bcc34b1d810d7e25584210bd215ac27a837908c90d2e1af834b071b0eac19a84ab084206ec2f4845504a6105a1a5c4d306dd0d1e47f838d06960d1c775438d9ede3b921b7c0211b29094e12981270c4a12ba1afc4d3131906f610281bc851300846b74205800a06ea0dec4ab037a108423285bd0b8e17a42c680d109d20a242ba41bd895609440de84210bd21634270843d06be101c3c582050ae9)) (q (ReplayFast.packedGroup 6 0x46635581e11cfd03ae35180ea81ff3fdc7518ff9027a3fc2068c6a301a23f4407dc02b053e410a078c02b01f503463518ff2818b0c5410581ee814b1aac7f2409f8ff2023e0dd8982806b01d40b4402b805604dc01a4067818a1b94298839f0e49019620d8fa080bb044c0f4403584a200ac06f8034808b080c0088067114a07bc1c38273062d00d601581a9045900ae1708035019600ac00b8118806b00ac01a83e300550106100817480770b0c4bb86a5207900d6008807c8057011401a80411b520114015803b096a04a40cb831c807700ac01d80448057011401a82e7008a00d40158041051a023a015c045005600d609481bd0846443c25481268057011401e802b008a017407f803480bb011404f802b006b03c4022402b80560f24022402b806a0174022802b00ca1974053405d814a00d4020805d058640f2052c0350082017435086a51f45017602288ab0ace1bbc2e78467086e1024210802d09be01ca01ac045052200d401e876f0e4e0984354876f029a1c9c0208f731f363e8473c83490eaa064401580cf093a28a201ac2910e4e011402080a501a23f3481e814d1f460d1402e80cf1d7e40fc015803503221274818875514510346022809f04590296356822c808b01141708139014a03940d281bb0d4203420d2c1bb1b9a039435281bb038235fa09dc05500dd04e605282e10376008449f40e58de6032c157830b0662050c08840a585c20904022408f80423af2022c041011e06ec0228d8303760392022c08f008a01040dd8da8808b023c0dd80410042399c02280a5011e0dcc02080b5804206ec3548e78808b023c01080a500820dcc05a81bb07da3afc37781831156173c46982470ad604e475d804519f209f4119873d20fe092c1924139915615ac064834104a5029604781bb052202941a4802102761aa409c413b8a3625fc136809103ae0c0419481f3054e211483d81cb046208a43ae8316827306ec0208e78814b008404781bb0522010409c81bf014a02d475f8345000606ec37781830276091c2b5800d04a633e41a0823320fe3aea052c041037e02d40dd8291068a010411c81a503760fb40c1801f1bba002c16580a504a20a941a08eb5108a0b4c75d42398376010413e8ebe837f25fc048830103e606ec04e81a504fa37720d2c1bb1d7d04e60dd8e9c816b06ec73c408f816a0004001808f027236240208d83037e1a846c64139811e008474981390042023c05a86a1000600040df8e988273008404780411d15023e05a8239011e000c00080411b5606fc30a40d18d5235e2047c2390d9a02d411c80210002000c1968335011e17340d28213164a12a4068408f8006000472c8349001e0bfc6f28cfd0596059c35482a11d021bf408881150f3a061c09c8a8b011e24a219ac003000206fc76b432d80823ae211cc32d047202d40018001037e1842196c239008236a2173c0210082399a11cc6a1016a0b9c0108003000206fc76840d1885e181411c80d10ace140a176c5191b0d0bae3508d46816b0bac76582eb016a10b2175c0211b8202d4010861085931a843528d7e85871aa44bb426f80423642102cdb10d4236aa0edc8991ccd02d6170821b05c21bbc2e584eb080e293405a85670ad60b2412584a108ca0814270826e8383172c37784eb07da1e34161801f0382101c16481db04090b9e020854085c3010426d4119823214ca11ac1b114020f2c11a42bf803e002a156c6ab1f010a3637583ed07ed01f614680678a66080c45280bb03de0ed418b8a9100fa019a146c20303a6229445d81ee84fb060c00f82ea827f1a9c7fa405d8dca017409f416f8d561a9c7c4412d8d561a8c3538fb882431aac3538f2c80bf115c02f405d80ba00ac03240bd85da198a03ac6a30d4e3db202fc6a70e05010602f83350ace094406581d702de01d40968121008209f449f4041866a15ac2b380cb01320d0410380d1088202f4020427d82422622132c30b062207e40598395055905be0b7805f08ae048406583350ad6075c13e822c82df115c4b7812180be0cd42b380cb04a204840b7809906820afa0b7c0cb03ae1bcc15783350ace2444185831106a609941eb82e10dbe05bc1c787250a520f42132c1d70705048602f86f301960abc185831104a20fb409090cb013e19c40bac7ed06f104c635586a70afe0084743412187da017c37980cb055e075c090810b88ae0b52061c0b304ca0a32032c87900c901d6298837b0ace1bcc0ba80c305ce21f202fc3ed02621bbc1fb825100be042c22b85a7082601d42f6410b8216104c03a8021133501d64bf87f30121017e098825100ea0cb402f85a6865b017c085c6a30aa9017e02f8183078a0cb412383410765017e02f8d870a32017e1cb805f0b4e027e0c18879003e0cb419b810a80bf115c04f805f0a960f6c1fcc6a31a850f6e3518dc91aca14ac6e54397872e027c01082b4872f115c0c1809f01e219c204fc183048e0cb400f83970ce101d61288074808b234c04f80450f4d017e377910f165604ec26083db018a1d3c02f43f78586198a1f4c0211d310f8e161853282630f8c3538dc681e30fb4015885d014e004c21e80f10ad6007c210814107ce130405e813087c700841d243d98d563a1a1e9c66f014d0bae17580a500dd0f461a686c4840b06ec1024071818201c2052c0050149) (q (ReplayFast.packedGroup 6 0x38b481b8045042a08b2022c6d302260112050c00100ae01d408980a11e6a3d3c05f8dff0a261e0440e88c3049102fe78082fd03b5028600080751fca0844716800100ae3c041b7807d8a82109201ac07500ae0004780807d014203141f68373017e3d5c86b8034817f01441b780bf06e60fb47f490d712dd0316780872700a20dbc1f683730566031409c8dff1e9e3d4c2898781012a00d48838f54818b01441b78fe5017f084471640a180ea015c0008f0107da3df478f82111c1a003c571876c80fb01d402b80011e02007c03e8f9d00a20dbc05f8fe91eae0844719407d80ea015c0008f0100fa0284028836f06e63f9c7a982111c5d028603e80011f3e088c3b6407d8e4e015c0008f010d5a3e741f6801f07ca197434e806512dd01d60008118807f014415f40018d56015c1488001014100f6009843d0056217403a8420800301640008013087a00ac1f680870846108400f862300160144025803f0da600b401e80e3164608b443c8256805b0fb4009802b010e007c005843d084604240a0802d11e500f61f680130056021c00f800b009610f421184210c4600f4062819d04ae13040bf807d08260cbc0d880c307120572062c6d307da004c0158087003e002c0258051087a108c21086a70c4619ac32e803d0512137c183807315b2081c30f80ef046a0e040ae835b1f6900fe1f68001002600ac043801f0016012c1f680130056021c00f800b087a108c01f802d021223cc03940a1800200ac05080b1803e021a050c05705220fb41f2828e80eb188c1e08651015d01961b5892f03322cdc16c87ad0605000600080570162028403a86ab052200ac04280650a660f8409080bf826e02fa032c29104221204015808507da0f8403286a7081a3922032c3ed00de0144206806480eb1aac15980570a660a4406280751e460dcc3518f5e80eb031402b85330522033c090837300e9033e06280570a660a440158085019e1a8c3c686e306661e0446180d106e63dac7028f690a1e1072068cf2b1bf2092406b40cf80ae0a4403780511e49031610880570522031435386a30f1a033c3718e1306e6391a067c481019e01441b983bd1c89033e40680f2818b0fb402b829100560214007806f15c60144098802b010a01bc02883ed001e2b8c240878d0dc61472050c05700020a4405086ab07da1a9c35190d71f120dcc7fd40a18162000435582b300ae14cc14880a11e360dcc3518f3881431a8c3c680c51f0e05bc7bf86e31f0a04f473a40018162000405081370e11028600f81130da6197402b83ed0d560a441f280bf051e0efc23880a1116a1bdc326854b0d76443c18788a50d8619d2050c6a30d56044c36981c501423ebc022c0e704a6011434e407d801e05fc0834045801e05fc09440018162000402b81370446011414882fd0d561a8c79380a11f05011609b8044800302c435186ab003e015c1f6829107ca0a3c0678471000201f4028837302923d8203ec2b3005622d437b864d0a96108c14580d1001e01f2068c8b50a221bdc2a28fb31f5a122c3aa8b1e80fb22d437b807d0d39000602b8291019e1a8c00f800100a20dcc03783bd1c79000600f80570522033c050800100dd028606880a121990346418871f036e4332000c0010566015c14880cf09021aac068850b0a3a007c0e3822d0826030c178817d020d03461f6801f07ca0a3c23886ab0f42266c2ae8772819f1a8c15680c586e63fca05fc051021e076416c872d01460db2058c02b01f6015c14880f106e61aac01581fa815f164432480be80af034402b8fc8807f0fb4009802b010e007c01f800a80af05d400983ed00ae049c02b80af02ea21742b7812f087a033c01581630cd619bc210801301a2046c558896f091e13042ea8b230162137c12a830700e61f0c10380f501de03141ac82fb01f902be02b81750056046c0a3405782ea10f411b8175002610f4097802b07da02bc0b1885d0842007c2b7800b00ae0644267822d05aa21e417c83dc815f05d4097811f002610f401583ed010e108c210865d003e152c311800b045a0b5402b887903220be428584cf0f2e1e3c277833b150a224c0f8871f015d06463118013087a0a2420884c1090a01a427b834c82eb03447e4811f02ea00a40688eb682eb03447f2413f87da04fc33186a90a663d6437180d682d314cc733413f8a663c7a09cc5331e6904a600f853b0826041c0e382f10185047e06881198056409a068c0d10232047c355811b1eed047e239811982320344094811b0b5e10f4015811f010e108c335854b0d4613cc7b087b520a504a62d78013087a00ac08f86ab010e108c210866b0a96124c311822d09e63c947d88879111a036c44090cd08ba095c42f411981a203c408c811b807a046c4bf8091082625b43fd411980560462093c3c90fc103c601580f081a3034411180d1026e19d208cc6ab1f4903ee11180f18d46410a068c0d101e21a9c1f48d8c81e3034407880fb00520e9207dc02b01f61a9c6dd40fb8d4e00ac0108ec281e3034409f40eb86c60462068c0f101a204bc01583ed024e03ac86b81e70eba04641768029133503ae07586a301f5049e068812f00560fb409390d703ce1d7408c86ab077d049e09386a31b2d049e3518538823309b417940f392ce0772068c02b01e60344186812704be0462093c0f10052) (ReplayFast.packedGroup 6 0x98c4098209013207e41aa8489058a070c0e6859f105e423406384f0807700547c78a09002b009c0058015001300241c9401580760054013879f0016010c13b87e706260d5c3db87cd03e6299418085590e6e231c83d88d704ee166c86d834f0185010e00580270f3e012c00a403b8016009c3cf801500760c4c06b804300c1018e484806305260a6414d890511f2246411980aa80c707e43ea82a9120a085c48940618d5640da025c6f10f9a07cc532831321b6098c409820903f20d5424482c50386167c0e6882f211a13cc2ad83231632130a021c7cd03e6299418080d704ee156402187e70f6e1cdc46688c7211a41ec0dc86ab1a2a40d475b81b508323f92021c7cd03e6299418090db0de2098c10481f906aa0b1444e81cd0f6e2b24415403b8f9a081c04c4015845a009c189801500160d5c01d8559009e0fbc0308c6b11fa012c23d8fac802b1a9400a403b86261bc41318265055d009e01d80db0076009c021801d00c63e343558ffc80c7009c0058043078a1f340f98a65060200ec03180a9004e00ec0218063003e002c00490d7078a1f340f98a650602007413b807f068a02743558301054e211483d902b205225ec0e48563043215dc2f383ad153901fe03187cd03e62994180809d0755018e00e8f210d563d32021c1ab0077009c005803b0012007c86b807e8077061401d8f8f12be00ee11680271412002c3cf803b003e002486b8063098e1a9402190531a3610d41828eca815312b47d440a582ca3ffa041c0250569009e005802704ee01fc3e08a470fcd01fe13b8a4700fd009e013822c80ff104c2f340578696435a013c05702a2009c0d54077806220e403f405780ae0544013818480af1e7c0308151004e013c47e80a5001e012e70786a51c79010e82a86a51f65002e09b800b0446034406f800b8016010c1d0896e80870b54005c137001500ee00d8840802b0094765400b801600ec00e80150d4202a201dc6a9125a406200ec27714ca020c259807702a627e40d640019eea00047cc400b826e038c00582230086015c00580430069002e02180c5008600741d082b7008600741d080cd0016010c025801d05220e8401d8fcd00523afa01dc02507b1007601b801c8017002c070803b0016010c062c0e1018a0adc066c6a90d4e0ce2062c2b7019e009418d405781c20342021c0c500ad002e02b800b018a00d2005c0370016012c02b80c5024602340a6801d0d5a09dc532829106021aa402189331ee1010e2d8834909aa0ba454f8613074e096c4218729022e069a00ec057018a0342005c037001600564958f968017015c025801d018a002c0688a650f9a0a4418081f3019a0d14153884520f61aac0dc8d16801705340918043036a00540058347067e2452062c00f02a1007602b879f006a05444ea801d1e361aa479e404b80ae012c06240e3935a111406bc02702a1012e0258c6b0cc20e6c15782df0485031601b804b00ae31ac1f782d480af0314070805701ad0386026826b0b0a1fbc477831102ad036e4198fbe81af03141d080d701b60c2471140db818a0e8406b879f102212fa06bc0d70d4238a40128dea81af01d406288111d2200947e040cd819a3f1a01dc223025a037c01d40d385960872062c0c505a90346096803a816f02dc00688bc819f009475f40cd804a3a62063c8391fb503160a88027018303e4054c9831f5d0296165851300ff1a7c0704027809e12cc13b80a9004e07b203ac0a50d5a01fc06080750f3e031405fc6f106ce0fb43c6823f017e094400f81d105ba0b0438a8866818b0334356879f018e0312066c07f018201d41b3819e818f01fc06082d100e9030606086a30d4a3c7a062c43d002621742a7842081831e7c06f8e6900421a946ac40bf87da0e32058c09b007902be02a8115096a01f2051c0c702220c6418f811504ba0a1c05182bb05b207da052c71700563d0a050c21b08e901fe3cf803501be01b46b1405d80ba151c0bc819b0815012625a807f087a021c21184210cba188c03e846103ea012417c81f1075e237202dc01300b501fe053801f00c101f61f6843d073a42aa03ac6a11ecd015e4ea8034808b01fc069403f8a460402000c457053a000201ac0351f921aac01a803f026e088c1c2403f807e015c1488373006a01143518d88808b00d43518102807f00d46b68857006b00b41e9800100ae3c0401683ed038a00d4008807d001500d6015801f010a04e2016c03507e60004015802d1342021a016c03500ae0004780802b007e02c400983ed07ca002c025885d087a00ac00981090842188c057802c807f000402b8f01006a00fc10a801307da2b8c2a1403f806a004c02b80011e0200ac1f6804500ea00fc0158e0d010e036c1dd40758002015c780803500260fb4060852515c601443b64045802600ac1f68f99007f00fc0434035800201d401a8045014202fc0528168817f02fc2409037206a0fb420640bf9d3a1a947f3822304dd02863938045006a085403a805700023c0415980a102723d3c05f8dff0a261e044618249027d02fe1f6800f15c6357c0108168814301d400080a1042238b402b80011e020fb40078ae3014201d42408045006a08543548663019a1b8c432857e814300047f24045806a01d402b80011e0202840228e67014b00843528d5f04463d4a022c0a50422)))) (q (q (ReplayFast.packedGroup 6 0x282402488fc806300c447e80491f1d00c61688000805b017c1024029859235e43548dcc802b1a846bf4013855a3f92007c0550455003606481a0800700946a1400180061a24000400380460006001845b006a0004001800d03760652006c003001a00d4009800f03761b3435286b0802700ac04e801f010a021c045400f9ab21a941b4400d800600d403a81bb1ec1000e0018d9f03fe000e00680031b0d0036001800d006a06ec3508102801b00041f48003805a000c000808e80070004001802d005606ec0068085001e35e46da8211013a34aa007c00d1aee00ac6d986a1042200ac042809d1a5d00366ca80af1aed000e01681710376000c0158001001a410c350802b2091003600081bb0056003c0068211010a027471e400f8056003c042809d0d420844721400f80421a84753400d837614e2001c02d000206ec00980a7003e01ac06040018002361c28c80018002367c0ff800180020034016802b010a06ec001800f0d4a365a007c02b000606ec04284690a6a00ac00f84330126000c0dd808500ba1a9407f400d80020034016800f037600ac0ac400f8376003c3528f0f0376085414f88fc801f0bfc0d085d101d204940298015001e12a44fd815a802b1744092805301ee0582006c02b00020854032400180020bb2001c01f0006001425a821309520e7413f84c4800300041ef8005079200ac00184d106190006000800d1e3a00540168f1b1e3a00ac79082e500ea01bc11e80291cc10056000800d1e3a00ac032400d88b6358c016813b00ea06ec3664001801a00040168568800300340008f8f0056005470781711aea08446b7401580560122006c00d002a045402a84a100fa003400080311a5200ac6d982111b2900c6006800103aa00c401082111d4100c601580ac802b00b4006c00d002a0fac02a90aa802b000400683eb21560f9c028803100760b2c00a8fff00760b2c02184c70d46093c80d404385220b2c12780430b5e0632021c6a3201500ee70e86a31c460474127403180b600c404140159a16093c3518d10801b000400a800d08620bfc6868cf3008a3422006c015001a38646c78fd51a120b2c023871307ce0bd402b81551fba126c486400d802a00ec710800d052224bc0cc82690462343c389820b0d0e07ba006c2cb025e343c00680470e260f9c17a805702aa24340218ffd1b32144c31d88a701a6243c43986dd03160ff406e809708de04d44838089043e242a021c2cb0476010a02bc26d01d608ba021c155121a1d846cd403b87e20f9c6874015807600547ed80432012011602a851e808701141b0401580763f6c0218291125e09b400a40439ffe388416585530a26402201dc03b1fb6010c16284310105010e21880611ffe010c1658e20808711c403c8059058e10c402c8e210916114a01dc061086201e43778059007600c40a28e251fbe400c6d1855302ce11c428585070b7206244db81a31372093c24d901a807700ec0468055008a0bfc0c380431a1a04ac684404380aa0b3434f889310e6010c6f78eed02d63bd2021c6f70a8a051416680431c320edc7eb40438dee0514166807709ae387a01dc3f107ce0a3c0308057059a093c033815f0d46388a000c001008600ec0318065806a01260dd804880c715a401dc09d07bd0006021806300760194000803500de0bfc0298d0319fe00a467b40018002053c68240658086018c2b4803b813a0ac4007806b01023ab4014829100e200ea031c063077e019401a804300de014c03181fb1cfe00a477440658ad2018e0318065013b04ec01a406580ca003c03589c0811b0b34041c24f00290196007806b1d51018e22b802d0086018c75682a308ae016423880211b36369401482bd0522368c49786e304da0192031cead0546115c0318291125e0dac134805103b231ac16c817d048a06c2031c0290265018603c84310521010e021802b0ad2015e01584311b320084754404380ae00ac0318457030601fc021826d0056179c44d80610eb101fe0158eac80cf1a8c7ee40578056015c031cd710056159202bc4570056060c02b87c104da0a041fa806185b60ec202bc02b0086012e3518eae808700ac01086a31b4100ee0108cea804f009c01281371cfd00de1388e78804f00940178027001600dc050891a806f0fc413b87cd0f82015c3f3402f809600ec09b800b005600bc7e0802f008624ca017c061009600dc005802b00ce09dc53287cd11de0c040f98a4700c602743558e0b0e220b141668f93005e1f9a033c061001600dc01586ab0d463e42031c6ab1e390186005804b0dde00dc1f8806104ee29943e6830103e641ac5238063013a1aac1478711058a0b3405e807f1f0210ac2388025149e019c741407f898e0caa033c8ef0fce00bc28640638d563c92030c083006d012e0bd810b006d010e35580368077002c00f8182806f002c0158027006e3ffc013803707a900be017878700cd00de050800a804f009c00e83a105a9007600e80d6804f00dc060400b801604dc11180df0459002e09b800a802b0ee47ff400b801640240128ec10017009c0058009002a3e3c0058015004e0c4c01d85770f3e010c80b82770626035c7568a650b361f34356808d0aba018c865835f093e19c40da824d06ee2a3480687550d56400a021c03b0f9a07cc013800b14ca436c00a879f0de2) (ReplayFast.packedGroup 5 0x3c001857b001e004c00d8001003200540258d76802b35e400a8da080331a8c00780130036000c0008d731b320c4c6d7855d002a36c4016826d007a02444bf88ef052207cc188835315ae0cf444480b320f60d44113401586261bc424c83670096041414a81d10e2a010a007c01300360004189800f00423b3a007c021001e000c4ce400f804608540018001001e012c0108321009609b4393818103e20d4c47784a506220cf436380b306a208a41288296801f003c0108003006d003e0108ead001e004c1f98001017e0e92007ceb70007000c6d980211d82000e0018015003200a400780250d52351a007c025001e34d2014c0230033000c00c81bb1b3d006601d8002802b000c009801b07de000403d804b21b600a401187d3004a34c411f830b003200c406180151a3900a600d90db009601ec0dd83ef0052352c6b8823f003200c41858d23002a030a014c01b21b6012c03d81bb07de15940108e4f047e0c2c00c80310186376c00ac34f0a26052a001c029002a00cc001802505d500ce01180148053000400a8013004600a401286a51a8500a600d82790fa50056009801b00020c4c0098001008a00546d080290d42369a014c01b04f21a946b840159b8a004c0198015042a00a200ac0130066000400a82eb1a85005600d855d002a37346bc80a3009204546a986e7095216c46e4909d00a613b200ac01b00ae1b9c024801480af00a42ae81150d4212a46e88511057a014c5574033800200cc00d82791aed01160ff80211d9e0114010893d0002004c010801b00ae1b9c0248e7e80af0004022802100ae01640008e5901463a0202cc6a11cbe028c7434057802613241c880571d02000408a84a91dae16c4349909d00a7109c23783a300a5015e350809504a24142029c0a305710126157830b0222050c0864045804205b401080130002006c13c8e7e807b09b413d40139202004a018c6f121b61224157830b01850066106801f05fe0a3a009c0131b3e004c6ca8001013600f421e808710ba02ec1e082d70b2201a4039401383fe004c3538013006202d400c401380620064009804500420c6a022c1bb10c900c600c801300020d74128818e803307fc00c801312dd006624a801901620002009c031008a07fc00086f10096012440980128093012424a404b8012436c1368367012203542664049800201240108972809321e416782670012436c21483cf02e209b404882830fcd011601880450929010e1f68042808b0114010804b1d510116022866b010d011600083eb013608b4021c6f106ce432c1cc81d1003e0c4454c8395052900c6018803b837607fa018c031042a)) (q (ReplayFast.packedGroup 4 0x14003804700a2005400c88a504d2088411280b3100a0e5417786fb0f2d006e0a481cf01b2005200bc1370011004e004800b8002013400181af09f2003a004c0090016030400e81bb078e006c0118024801700241f780130002009c3c9820303fa14cc45281ef0826007c0a480170082005401c800b036603b41428316804f004c0c980210799004e00483ef009e004c17181df0006004410181490402054453081e303ca0aac05b910503d5004e004801d01be22140278013029214ca004c22d05aa0024052802b0006000400983f101961bcc0c18a650f9a09dc835839b006205cc0fc830b041e082c3f3809906fa0e2433887c5038602e401385b906ca00a40bb8b22805708b416a8009014a23c401185ec801714cc00f88a504ea0104336820303de030c177880507160bdc18b400984a200d4005841300120102014c6ef007e1412013c2590a4e148c1e14025813e1aa480c401b80463e3a00cc3a9000100560e980008027009c000400f805e0002005c2230001000e0058001800600046b1400380da000600080031a8100060128001000600ac6cf400380460004010807e800300046d980ad000300040078013002a1a9c6a3400180260054007800300020fe4025869680270094009800f1a81004e00986ab002b003c0018da88027) (q (ReplayFast.packedGroup 2 0x2402a80030002052406c4003800e002402a8003040605240e7801103ca0054193826b03d5001e005800900aa001400382030292299c00881cf001a00540cf837f06e1002e0728008800f0024000c001035e038400740058012002c00481370012001402a801a800b002400980170686004410183750036) (ReplayFast.packedGroup 0 0x120004002896f074215ec01084b88003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34228 : (runProg 6 (evenMask 217) (s34228,get4 s34228 0) p34228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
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
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h54 h57 h68 h75 h83 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u53 Z2681 53)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s34228 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z7772,(R u65 Z20 65)⟩,⟨(R u83 Z1017 83),Z5211,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1750,(R Z6284 u75 75),Z1750,Z1750⟩,⟨(R u112 Z2387 112),Z7208,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z294,Z3665,Z294,Z294⟩,⟨(R u32 Z1215 32),Z5463,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1959,Z6564,Z1959,Z1959⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7339 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z507,Z4212,Z507,Z507⟩,⟨Z1360,Z5744,Z1360,Z1360⟩,⟨Z2130,Z6971,Z2130,Z2130⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7463 u54 54) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z706,Z5055,Z706,Z706⟩,⟨(R u32 Z1532 32),Z6092,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z7119,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,(R (R Z7647 u54 54) u118 118),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3454,Z7794,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1071,Z5261,Z1071,Z1071⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6330 u54 54) u118 118),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2431 112),(R (R Z7260 u54 54) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z336,Z3758,Z336,Z336⟩,⟨(R (R Z1275 u9 9) u17 17),Z5538,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2004,Z6600,Z2004,Z2004⟩,⟨(R u53 (R u49 Z2692 49) 53),(R (R (R Z7357 u54 54) u75 75) u118 118),(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩⟩,⟨⟨Z569,Z4733,Z569,Z569⟩,⟨(R u32 Z1430 32),Z5801,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2162,Z7042,Z2162,Z2162⟩,⟨Z2996,Z7505,Z2996,Z2996⟩⟩,⟨⟨Z743,Z5071,Z743,Z743⟩,⟨(R u32 Z1576 32),Z6142,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2302,Z7141,Z2302,Z2302⟩,⟨(R Z3179 u54 54),Z7664,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3536,(R (R Z7818 u54 54) u118 118),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1127,Z5303,Z1127,Z1127⟩,⟨(R u68 Z1851 68),Z6450,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2473 112),(R (R Z7285 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u65 Z437 65),Z3842,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1305 u81 81),Z5634,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2027,Z6650,Z2027,Z2027⟩,⟨Z2823,(R (R (R Z7378 u54 54) u75 75) u118 118),Z2823,Z2823⟩⟩,⟨⟨Z645,Z4825,Z645,Z645⟩,⟨Z1479,Z5842,Z1479,Z1479⟩,⟨Z2184,(R (R (R Z7063 u54 54) u75 75) u118 118),Z2184,Z2184⟩,⟨Z3037,Z7533,Z3037,Z3037⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5127,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),Z6176,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2332,(R (R Z7163 u54 54) u118 118),Z2332,Z2332⟩,⟨Z3248,(R (R Z7700 u54 54) u118 118),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z267,Z3617,Z267,Z267⟩,⟨Z1178,Z5407,Z1178,Z1178⟩,⟨Z1901,Z6512,Z1901,Z1901⟩,⟨(R u113 Z2518 113),(R Z7308 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z486,Z3869,Z486,Z486⟩,⟨Z1340,Z5704,Z1340,Z1340⟩,⟨(R u112 Z2067 112),Z6706,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2921 113),(R (R Z7406 u54 54) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z669,Z4920,Z669,Z669⟩,⟨Z1506,(R (R Z5934 u54 54) u118 118),Z1506,Z1506⟩,⟨Z2208,Z7088,Z2208,Z2208⟩,⟨Z3081,(R (R Z7557 u54 54) u118 118),Z3081,Z3081⟩⟩,⟨⟨(R Z931 u81 81),Z5167,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1654 96),Z6224,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),(R Z7182 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3318,Z7741,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3430,(R (R Z7777 u54 54) u118 118),(R u65 Z32 65)⟩,⟨(R u83 Z1022 83),Z5224,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1756,Z6296,Z1756,Z1756⟩,⟨(R u48 Z2402 48),Z7227,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z298,Z3697,Z298,Z298⟩,⟨(R u32 Z1221 32),Z5487,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1972,Z6572,Z1972,Z1972⟩,⟨Z2669,(R Z7344 u75 75),Z2669,Z2669⟩⟩,⟨⟨Z511,Z4400,Z511,Z511⟩,⟨Z1383,Z5752,Z1383,Z1383⟩,⟨Z2135,Z6992,Z2135,Z2135⟩,⟨Z2982,(R (R Z7469 u54 54) u118 118),Z2982,Z2982⟩⟩,⟨⟨Z719,Z5059,Z719,Z719⟩,⟨(R u96 Z1546 96),Z6104,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z7124,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,Z7651,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3488,Z7800,(R u68 Z180 68)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5265,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1819,Z6340,Z1819,Z1819⟩,⟨(R u112 Z2435 112),Z7264,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3762,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1281,Z5562,Z1281,Z1281⟩,⟨Z2014,(R (R Z6612 u54 54) u118 118),Z2014,Z2014⟩,⟨(R u53 (R u49 Z2699 49) 53),(R Z7362 u75 75),(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩⟩,⟨⟨(R u68 Z605 68),Z4755,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1444 96),Z5816,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2168,(R (R Z7048 u54 54) u118 118),Z2168,Z2168⟩,⟨Z3005,Z7509,Z3005,Z3005⟩⟩,⟨⟨(R Z771 u75 75),Z5097,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1581 32),(R (R Z6150 u54 54) u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,(R (R Z7147 u54 54) u118 118),Z2310,Z2310⟩,⟨(R Z3184 u54 54),Z7670,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3557,(R (R Z7826 u54 54) u118 118),(R u65 Z227 65)⟩,⟨Z1142,Z5309,Z1142,Z1142⟩,⟨Z1856,Z6462,Z1856,Z1856⟩,⟨(R u112 Z2477 112),Z7291,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u65 Z450 65),Z3852,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1312,Z5652,Z1312,Z1312⟩,⟨(R u48 Z2038 48),Z6668,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7386 u75 75),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z650,Z4852,Z650,Z650⟩,⟨Z1485,Z5857,Z1485,Z1485⟩,⟨Z2188,Z7070,Z2188,Z2188⟩,⟨(R Z3046 u115 115),Z7537,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5139,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z6190,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2337,Z7167,Z2337,Z2337⟩,⟨Z3260,(R (R Z7707 u54 54) u118 118),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z277,Z3632,Z277,Z277⟩,⟨(R u83 Z1185 83),Z5423,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨(R Z1920 u117 117),Z6522,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u113 Z2552 113),(R (R (R Z7315 u54 54) u75 75) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z492,Z3876,Z492,Z492⟩,⟨Z1347,Z5712,Z1347,Z1347⟩,⟨(R u112 Z2074 112),Z6890,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2930 113),(R (R Z7429 u54 54) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z677,Z4957,Z677,Z677⟩,⟨Z1511,Z6032,Z1511,Z1511⟩,⟨Z2223,Z7093,Z2223,Z2223⟩,⟨Z3101,Z7561,Z3101,Z3101⟩⟩,⟨⟨(R u83 Z967 83),Z5177,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u96 Z1658 96),(R Z6238 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2359 48),(R Z7186 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,Z7746,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3436,Z7784,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1029 68),Z5240,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1760,Z6308,Z1760,Z1760⟩,⟨(R u48 Z2407 48),Z7235,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z308,Z3704,Z308,Z308⟩,⟨(R u96 Z1236 96),Z5502,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1976 u118 118),Z6586,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2673,(R (R (R Z7348 u54 54) u75 75) u118 118),Z2673,Z2673⟩⟩,⟨⟨(R u3 Z520 3),Z4512,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u83 Z1397 83),Z5767,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2144,Z7005,Z2144,Z2144⟩,⟨Z2988,(R (R Z7480 u54 54) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z735,Z5063,Z735,Z735⟩,⟨(R u96 Z1556 96),Z6114,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),Z7129,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3153 u117 117),Z7656,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3496,Z7807,(R u68 Z184 68)⟩,⟨Z1095,Z5272,Z1095,Z1095⟩,⟨Z1839,Z6366,Z1839,Z1839⟩,⟨(R u48 Z2458 48),Z7269,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z377,Z3823,Z377,Z377⟩,⟨Z1287,Z5586,Z1287,Z1287⟩,⟨Z2018,Z6626,Z2018,Z2018⟩,⟨Z2795,(R Z7369 u75 75),Z2795,Z2795⟩⟩,⟨⟨Z621,Z4769,Z621,Z621⟩,⟨(R u96 Z1451 96),Z5826,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2172,(R Z7053 u75 75),Z2172,Z2172⟩,⟨(R (R Z3020 u51 51) u57 57),Z7518,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z775 u75 75),Z5110,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1601 96),Z6156,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,Z7151,Z2314,Z2314⟩,⟨(R Z3206 u118 118),(R (R Z7679 u54 54) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3564,(R (R Z7836 u54 54) u118 118),(R u65 Z237 65)⟩,⟨(R Z1146 u118 118),Z5362,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u68 Z1863 68),Z6478,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2481 112),(R Z7299 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z471,Z3859,Z471,Z471⟩,⟨Z1325,Z5679,Z1325,Z1325⟩,⟨(R u48 Z2045 48),(R (R Z6680 u54 54) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2862 u54 54),(R (R (R Z7391 u54 54) u75 75) u118 118),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨Z656,Z4900,Z656,Z656⟩,⟨Z1497,Z5865,Z1497,Z1497⟩,⟨Z2193,(R (R Z7077 u54 54) u118 118),Z2193,Z2193⟩,⟨(R Z3051 u115 115),(R (R Z7541 u54 54) u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z920,Z5143,Z920,Z920⟩,⟨(R u96 Z1646 96),Z6200,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2341,Z7171,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7723 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z285,Z3639,Z285,Z285⟩,⟨Z1190,Z5433,Z1190,Z1190⟩,⟨Z1931,Z6534,Z1931,Z1931⟩,⟨(R Z2574 u118 118),(R Z7319 u75 75),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z499,Z3880,Z499,Z499⟩,⟨Z1352,Z5727,Z1352,Z1352⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6901 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2937 113),Z7446,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z689,Z5001,Z689,Z689⟩,⟨Z1515,Z6054,Z1515,Z1515⟩,⟨Z2236,Z7109,Z2236,Z2236⟩,⟨(R u53 Z3107 53),Z7634,(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5184,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6254 u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2363 48),Z7194,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3341,Z7755,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3447,(R (R Z7790 u54 54) u118 118),(R u65 Z68 65)⟩,⟨(R u53 Z1046 53),Z5257,(R u53 Z1046 53),(R u53 Z1046 53)⟩,⟨Z1765,Z6320,Z1765,Z1765⟩,⟨(R u48 Z2411 48),Z7248,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z329,Z3712,Z329,Z329⟩,⟨(R u96 Z1244 96),Z5531,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1991,Z6594,Z1991,Z1991⟩,⟨(R Z2677 u115 115),(R Z7352 u75 75),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z531,Z4680,Z531,Z531⟩,⟨(R u32 Z1419 32),Z5785,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2155,(R (R Z7017 u54 54) u118 118),Z2155,Z2155⟩,⟨Z2992,Z7487,Z2992,Z2992⟩⟩,⟨⟨Z739,Z5067,Z739,Z739⟩,⟨(R u96 Z1560 96),Z6132,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),Z7137,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3157 u117 117),Z7660,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3514,(R (R Z7811 u54 54) u118 118),(R u68 (R Z188 u67 67) 68)⟩,⟨(R Z1121 u54 54),Z5293,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1846,Z6386,Z1846,Z1846⟩,⟨(R u48 Z2466 48),Z7277,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u68 Z386 68),Z3829,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1299,Z5602,Z1299,Z1299⟩,⟨Z2022,(R (R Z6636 u54 54) u118 118),Z2022,Z2022⟩,⟨Z2807,(R Z7373 u75 75),Z2807,Z2807⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4783,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5834,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2180,(R Z7058 u75 75),Z2180,Z2180⟩,⟨Z3026,Z7527,Z3026,Z3026⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5119,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z6166,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2327,Z7156,Z2327,Z2327⟩,⟨Z3222,Z7684,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z247,Z3613,(R (R Z7847 u54 54) u118 118),Z247⟩,⟨(R Z1173 u19 19),Z5389,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u53 Z1874 53),Z6491,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u112 Z2485 112),(R Z7303 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3863,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1333,Z5692,Z1333,Z1333⟩,⟨(R u112 Z2058 112),(R (R Z6688 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2887 u118 118),(R Z7395 u75 75),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z665,Z4910,Z665,Z665⟩,⟨Z1501,Z5872,Z1501,Z1501⟩,⟨Z2203,Z7083,Z2203,Z2203⟩,⟨Z3075,Z7545,Z3075,Z3075⟩⟩,⟨⟨Z924,Z5147,Z924,Z924⟩,⟨(R u96 Z1650 96),Z6212,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2345,(R Z7177 u75 75),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7735,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z290,Z3654,Z290,Z290⟩,⟨Z1198,Z5456,Z1198,Z1198⟩,⟨Z1951,(R (R Z6550 u54 54) u118 118),Z1951,Z1951⟩,⟨Z2647,(R Z7335 u75 75),Z2647,Z2647⟩⟩,⟨⟨Z503,Z4028,Z503,Z503⟩,⟨Z1356,Z5733,Z1356,Z1356⟩,⟨Z2116,(R Z6924 u75 75),Z2116,Z2116⟩,⟨Z2958,(R (R Z7456 u54 54) u118 118),Z2958,Z2958⟩⟩,⟨⟨Z697,Z5024,Z697,Z697⟩,⟨(R u32 Z1520 32),Z6070,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2240 u75 75),Z7114,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u53 Z3114 53),Z7639,(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z5191,(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6272 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z7203,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7764,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7773,(R u65 Z21 65)⟩,⟨(R u83 (R u68 Z1018 68) 83),Z5213,(R u83 (R u68 Z1018 68) 83),(R u83 (R u68 Z1018 68) 83)⟩,⟨Z1752,(R Z6288 u75 75),Z1752,Z1752⟩,⟨(R u112 Z2388 112),(R (R Z7210 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z295,Z3672,Z295,Z295⟩,⟨(R u32 Z1216 32),Z5472,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1963,Z6566,Z1963,Z1963⟩,⟨Z2666,(R Z7340 u75 75),Z2666,Z2666⟩⟩,⟨⟨Z508,Z4236,Z508,Z508⟩,⟨Z1372,Z5745,Z1372,Z1372⟩,⟨Z2131,Z6972,Z2131,Z2131⟩,⟨(R (R Z2971 u50 50) u57 57),Z7464,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z714,Z5056,Z714,Z714⟩,⟨(R u32 Z1533 32),Z6098,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z7120,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u53 Z3125 53),Z7648,(R u53 Z3125 53),(R u53 Z3125 53)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3456,Z7795,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1076,Z5262,Z1076,Z1076⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6332 u54 54) u118 118),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2432 112),Z7261,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z346,Z3759,Z346,Z346⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5541,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2007,Z6602,Z2007,Z2007⟩,⟨(R u53 (R u49 Z2693 49) 53),(R Z7358 u75 75),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩⟩,⟨⟨Z588,Z4736,Z588,Z588⟩,⟨(R u32 Z1431 32),Z5810,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,Z7044,Z2164,Z2164⟩,⟨Z2997,Z7506,Z2997,Z2997⟩⟩,⟨⟨Z747,Z5072,Z747,Z747⟩,⟨(R u32 Z1578 32),Z6144,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2305,Z7142,Z2305,Z2305⟩,⟨(R Z3180 u54 54),Z7666,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3542,(R (R Z7823 u54 54) u118 118),(R u65 Z221 65)⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨Z1852,Z6452,Z1852,Z1852⟩,⟨(R u112 Z2474 112),(R (R Z7286 u54 54) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1306 u81 81),Z5637,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2028,Z6652,Z2028,Z2028⟩,⟨Z2833,(R Z7382 u75 75),Z2833,Z2833⟩⟩,⟨⟨Z646,Z4837,Z646,Z646⟩,⟨Z1482,Z5849,Z1482,Z1482⟩,⟨Z2185,(R Z7064 u75 75),Z2185,Z2185⟩,⟨Z3038,(R (R Z7534 u54 54) u118 118),Z3038,Z3038⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5131,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),Z6180,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2333,(R (R Z7164 u54 54) u118 118),Z2333,Z2333⟩,⟨Z3250,Z7701,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3618,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u83 Z1180 83),Z5414,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1906,(R (R Z6514 u54 54) u118 118),Z1906,Z1906⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R Z7310 u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨Z488,Z3873,Z488,Z488⟩,⟨Z1341,Z5706,Z1341,Z1341⟩,⟨(R u112 Z2070 112),Z6708,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),Z7423,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z670,Z4926,Z670,Z670⟩,⟨Z1507,Z5942,Z1507,Z1507⟩,⟨Z2209,(R (R Z7090 u54 54) u118 118),Z2209,Z2209⟩,⟨Z3093,(R (R Z7558 u54 54) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z932 u81 81),Z5172,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1655 96),Z6228,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z7183 u54 54) u75 75) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,Z7742,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3432,Z7778,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u83 (R u68 Z1023 68) 83),Z5230,(R u83 (R u68 Z1023 68) 83),(R u83 (R u68 Z1023 68) 83)⟩,⟨Z1757,Z6302,Z1757,Z1757⟩,⟨(R u48 Z2403 48),Z7229,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z299,Z3699,Z299,Z299⟩,⟨(R u96 Z1229 96),Z5493,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1973 u118 118),Z6580,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2670,(R Z7345 u75 75),Z2670,Z2670⟩⟩,⟨⟨(R u3 Z517 3),Z4428,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u83 Z1388 83),Z5760,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2136,Z7001,Z2136,Z2136⟩,⟨Z2984,Z7470,Z2984,Z2984⟩⟩,⟨⟨Z720,Z5060,Z720,Z720⟩,⟨(R u96 Z1547 96),(R Z6108 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z7125,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3147,Z7652,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3489,Z7801,(R u68 Z181 68)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5266,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1821,Z6344,Z1821,Z1821⟩,⟨(R u112 Z2436 112),Z7265,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3763,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1283,Z5563,Z1283,Z1283⟩,⟨Z2015,Z6616,Z2015,Z2015⟩,⟨(R u53 (R u49 Z2700 49) 53),(R Z7363 u75 75),(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩⟩,⟨⟨(R u68 Z606 68),Z4757,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1445 96),Z5823,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2169,Z7049,Z2169,Z2169⟩,⟨Z3006,Z7510,Z3006,Z3006⟩⟩,⟨⟨(R Z772 u75 75),Z5101,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1582 32),(R (R Z6151 u54 54) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2311,Z7148,Z2311,Z2311⟩,⟨Z3190,Z7672,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3559,Z7829,(R u65 Z231 65)⟩,⟨(R Z1143 u118 118),Z5311,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u68 Z1857 68),Z6466,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2478 112),(R Z7293 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u65 Z452 65),Z3854,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1315,Z5658,Z1315,Z1315⟩,⟨(R u48 Z2039 48),Z6672,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z7388 u54 54) u75 75) u118 118),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z651,Z4854,Z651,Z651⟩,⟨Z1486,Z5859,Z1486,Z1486⟩,⟨Z2189,Z7073,Z2189,Z2189⟩,⟨(R Z3047 u115 115),Z7538,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5140,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z6192,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2338,Z7168,Z2338,Z2338⟩,⟨Z3261,Z7708,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z281,Z3633,Z281,Z281⟩,⟨(R u83 Z1186 83),Z5427,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R Z1922 u117 117),Z6524,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u113 Z2556 113),(R Z7316 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z495,Z3877,Z495,Z495⟩,⟨Z1348,Z5718,Z1348,Z1348⟩,⟨Z2083,Z6892,Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z7434,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z678,Z4965,Z678,Z678⟩,⟨Z1512,Z6034,Z1512,Z1512⟩,⟨Z2226,Z7094,Z2226,Z2226⟩,⟨Z3103,Z7562,Z3103,Z3103⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5178,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6240 u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2360 48),(R Z7187 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,Z7747,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3437,(R (R Z7787 u54 54) u118 118),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1031 68),Z5242,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1761,Z6310,Z1761,Z1761⟩,⟨(R u48 Z2408 48),Z7237,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z309,Z3706,Z309,Z309⟩,⟨(R u96 Z1238 96),Z5505,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1977,Z6588,Z1977,Z1977⟩,⟨Z2674,(R Z7349 u75 75),Z2674,Z2674⟩⟩,⟨⟨Z522,Z4532,Z522,Z522⟩,⟨(R u83 Z1401 83),Z5772,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2145,Z7007,Z2145,Z2145⟩,⟨Z2989,(R (R Z7481 u54 54) u118 118),Z2989,Z2989⟩⟩,⟨⟨Z736,Z5064,Z736,Z736⟩,⟨(R u96 Z1557 96),Z6122,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z7131,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3154,Z7657,Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3509,(R (R Z7808 u54 54) u118 118),(R u68 Z185 68)⟩,⟨Z1101,Z5280,Z1101,Z1101⟩,⟨(R Z1843 u4 4),Z6370,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2461 48),Z7270,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z378 u4 4),Z3824,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1290,Z5591,Z1290,Z1290⟩,⟨Z2019,Z6628,Z2019,Z2019⟩,⟨Z2796,(R Z7370 u75 75),Z2796,Z2796⟩⟩,⟨⟨Z622,Z4773,Z622,Z622⟩,⟨(R u96 Z1452 96),Z5827,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2176,(R Z7054 u75 75),Z2176,Z2176⟩,⟨(R (R Z3021 u51 51) u57 57),Z7521,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z777,Z5114,Z777,Z777⟩,⟨(R u96 Z1602 96),Z6158,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2315,(R (R Z7153 u54 54) u118 118),Z2315,Z2315⟩,⟨(R Z3208 u118 118),(R (R Z7680 u54 54) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3572,(R (R Z7843 u54 54) u118 118),(R u65 Z238 65)⟩,⟨(R Z1147 u118 118),Z5368,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u68 Z1864 68),Z6482,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2482 112),(R Z7300 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z472,Z3860,Z472,Z472⟩,⟨Z1327,Z5681,Z1327,Z1327⟩,⟨(R u48 Z2047 48),(R (R Z6682 u54 54) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2864 u54 54),(R Z7392 u75 75),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z657,Z4903,Z657,Z657⟩,⟨Z1498,Z5868,Z1498,Z1498⟩,⟨Z2200,Z7078,Z2200,Z2200⟩,⟨Z3052,Z7542,Z3052,Z3052⟩⟩,⟨⟨Z921,Z5144,Z921,Z921⟩,⟨(R u96 Z1647 96),Z6202,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2342,(R Z7173 u75 75),Z2342,Z2342⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7724 u54 54) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z287,Z3641,Z287,Z287⟩,⟨(R u83 Z1191 83),Z5436,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1937,Z6542,Z1937,Z1937⟩,⟨Z2628,(R Z7332 u75 75),Z2628,Z2628⟩⟩,⟨⟨Z500,Z3881,Z500,Z500⟩,⟨Z1353,Z5728,Z1353,Z1353⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6908,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2939 113),Z7452,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z690,Z5007,Z690,Z690⟩,⟨Z1516,Z6058,Z1516,Z1516⟩,⟨(R Z2237 u75 75),Z7110,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3108,Z7635,Z3108,Z3108⟩⟩,⟨⟨Z989,Z5185,Z989,Z989⟩,⟨Z1712,(R Z6256 u75 75),Z1712,Z1712⟩,⟨(R u48 Z2364 48),(R (R Z7197 u54 54) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,(R (R Z7759 u54 54) u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3449,Z7791,(R u65 Z69 65)⟩,⟨(R u53 Z1051 53),Z5258,(R u53 Z1051 53),(R u53 Z1051 53)⟩,⟨(R u3 Z1774 3),Z6322,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2428 112),(R (R Z7252 u54 54) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z330,Z3719,Z330,Z330⟩,⟨(R u96 Z1245 96),Z5534,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1993,Z6597,Z1993,Z1993⟩,⟨(R Z2678 u115 115),(R Z7353 u75 75),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R u3 Z532 3),Z4692,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1420 32),Z5787,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2156,(R (R Z7027 u54 54) u118 118),Z2156,Z2156⟩,⟨Z2993,Z7502,Z2993,Z2993⟩⟩,⟨⟨Z740,Z5068,Z740,Z740⟩,⟨(R u32 Z1573 32),Z6134,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),Z7138,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3158,Z7661,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3515,Z7812,(R u68 (R Z189 u67 67) 68)⟩,⟨Z1122,Z5297,Z1122,Z1122⟩,⟨Z1847,Z6392,Z1847,Z1847⟩,⟨(R u48 Z2467 48),(R (R Z7278 u54 54) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u68 Z392 68),Z3830,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R Z1301 u81 81),Z5603,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2024,Z6640,Z2024,Z2024⟩,⟨(R Z2812 u51 51),(R Z7374 u75 75),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4798,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1466,Z5836,Z1466,Z1466⟩,⟨Z2181,(R Z7060 u75 75),Z2181,Z2181⟩,⟨Z3031,Z7528,Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5120,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z6168,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2328,Z7157,Z2328,Z2328⟩,⟨Z3228,Z7686,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z261,Z3614,Z7851,Z261⟩,⟨(R Z1174 u19 19),Z5391,(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨(R u53 Z1879 53),Z6492,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u112 Z2487 112),(R Z7304 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3864,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1337,Z5694,Z1337,Z1337⟩,⟨(R u112 Z2061 112),Z6692,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u118 118),(R Z7396 u75 75),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z666,Z4912,Z666,Z666⟩,⟨Z1502,Z5883,Z1502,Z1502⟩,⟨Z2204,Z7085,Z2204,Z2204⟩,⟨Z3077,(R (R Z7547 u54 54) u118 118),Z3077,Z3077⟩⟩,⟨⟨Z926,Z5150,Z926,Z926⟩,⟨(R u96 Z1651 96),(R (R Z6214 u54 54) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2346,(R Z7179 u75 75),Z2346,Z2346⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7736 u54 54) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z291,Z3656,Z291,Z291⟩,⟨(R u32 Z1209 32),Z5460,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1954,(R (R Z6552 u54 54) u118 118),Z1954,Z1954⟩,⟨Z2648,(R Z7336 u75 75),Z2648,Z2648⟩⟩,⟨⟨Z504,Z4124,Z504,Z504⟩,⟨Z1357,Z5738,Z1357,Z1357⟩,⟨Z2119,(R (R (R Z6927 u54 54) u75 75) u118 118),Z2119,Z2119⟩,⟨Z2959,Z7457,Z2959,Z2959⟩⟩,⟨⟨Z702,Z5028,Z702,Z702⟩,⟨(R u32 Z1522 32),Z6080,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2241 u75 75),Z7115,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3115,Z7643,Z3115,Z3115⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5192,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z6274 u54 54) u75 75) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z7205,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,Z7765,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3418,Z7774,(R u65 Z28 65)⟩,⟨(R u83 Z1019 83),Z5217,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1753,(R Z6290 u75 75),Z1753,Z1753⟩,⟨(R u112 Z2389 112),Z7211,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z296,Z3675,Z296,Z296⟩,⟨(R u32 Z1218 32),Z5480,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1968,Z6570,Z1968,Z1968⟩,⟨Z2667,(R Z7341 u75 75),Z2667,Z2667⟩⟩,⟨⟨Z509,Z4348,Z509,Z509⟩,⟨Z1376,Z5746,Z1376,Z1376⟩,⟨Z2133,Z6975,Z2133,Z2133⟩,⟨Z2978,Z7465,Z2978,Z2978⟩⟩,⟨⟨Z715,Z5057,Z715,Z715⟩,⟨(R u32 Z1534 32),Z6100,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z7122,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3128 u57 57),Z7649,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3460,Z7796,(R u3 (R u1 Z103 1) 3)⟩,⟨Z1082,Z5263,Z1082,Z1082⟩,⟨(R (R Z1817 u67 67) u115 115),Z6336,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2433 112),Z7262,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3760,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5543,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2009,Z6606,Z2009,Z2009⟩,⟨(R u53 (R u49 Z2694 49) 53),(R Z7360 u75 75),(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩⟩,⟨⟨(R Z590 u4 4),Z4742,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1432 32),Z5813,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2165,Z7045,Z2165,Z2165⟩,⟨Z2998,(R (R Z7507 u54 54) u118 118),Z2998,Z2998⟩⟩,⟨⟨Z748,Z5083,Z748,Z748⟩,⟨(R u32 Z1579 32),Z6148,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2307,Z7143,Z2307,Z2307⟩,⟨Z3181,(R (R Z7668 u54 54) u118 118),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3553,(R (R Z7824 u54 54) u118 118),(R u65 Z225 65)⟩,⟨Z1133,Z5305,Z1133,Z1133⟩,⟨(R u68 Z1853 68),Z6454,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2475 112),Z7287,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u65 Z441 65),Z3849,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z5649,Z1307,Z1307⟩,⟨Z2029,(R (R Z6656 u54 54) u118 118),Z2029,Z2029⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (R Z7383 u54 54) u75 75) u118 118),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z647,Z4848,Z647,Z647⟩,⟨Z1483,Z5851,Z1483,Z1483⟩,⟨Z2186,(R Z7065 u75 75),Z2186,Z2186⟩,⟨Z3041,Z7535,Z3041,Z3041⟩⟩,⟨⟨Z883,Z5133,Z883,Z883⟩,⟨(R u32 Z1631 32),Z6186,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2334,(R (R Z7165 u54 54) u118 118),Z2334,Z2334⟩,⟨Z3251,Z7702,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z275,Z3619,Z275,Z275⟩,⟨(R u83 Z1181 83),Z5417,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R Z1918 u117 117),(R (R Z6516 u54 54) u118 118),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u113 Z2550 113),(R Z7311 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z489,Z3874,Z489,Z489⟩,⟨Z1342,Z5707,Z1342,Z1342⟩,⟨(R u112 Z2071 112),Z6710,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),Z7424,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4930,Z671,Z671⟩,⟨Z1509,Z5951,Z1509,Z1509⟩,⟨Z2212,Z7091,Z2212,Z2212⟩,⟨Z3099,(R (R Z7559 u54 54) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R Z933 u81 81),Z5173,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1656 96),Z6230,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),(R Z7184 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,(R (R Z7743 u54 54) u118 118),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3433,(R (R Z7782 u54 54) u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u83 Z1024 83),Z5234,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1758,Z6304,Z1758,Z1758⟩,⟨(R u48 Z2404 48),Z7230,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z300,Z3701,Z300,Z300⟩,⟨(R u96 Z1232 96),Z5496,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1974 u118 118),(R (R Z6582 u54 54) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2671,(R Z7346 u75 75),Z2671,Z2671⟩⟩,⟨⟨Z518,Z4440,Z518,Z518⟩,⟨Z1390,Z5764,Z1390,Z1390⟩,⟨Z2138,Z7002,Z2138,Z2138⟩,⟨Z2985,Z7473,Z2985,Z2985⟩⟩,⟨⟨Z721,Z5061,Z721,Z721⟩,⟨(R u96 Z1548 96),Z6110,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z7127,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3150,Z7653,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3493,Z7802,(R u68 Z182 68)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5267,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1830,Z6346,Z1830,Z1830⟩,⟨(R u112 Z2437 112),(R (R Z7267 u54 54) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3764,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1284,Z5580,Z1284,Z1284⟩,⟨Z2016,Z6620,Z2016,Z2016⟩,⟨Z2787,(R (R (R Z7365 u54 54) u75 75) u118 118),Z2787,Z2787⟩⟩,⟨⟨(R Z614 u75 75),Z4763,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1446 96),Z5824,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2170,Z7050,Z2170,Z2170⟩,⟨Z3009,Z7511,Z3009,Z3009⟩⟩,⟨⟨(R Z773 u75 75),Z5103,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1599 96),(R (R Z6152 u54 54) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,Z7149,Z2312,Z2312⟩,⟨Z3191,(R (R Z7673 u54 54) u118 118),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3560,(R (R Z7833 u54 54) u118 118),(R u65 Z232 65)⟩,⟨(R Z1144 u118 118),Z5312,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u68 Z1859 68),Z6472,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2479 112),(R Z7296 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z455 u75 75),Z3856,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1316,Z5662,Z1316,Z1316⟩,⟨(R u48 Z2041 48),(R (R Z6676 u54 54) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2846,(R (R (R Z7389 u54 54) u75 75) u118 118),Z2846,Z2846⟩⟩,⟨⟨Z652,Z4858,Z652,Z652⟩,⟨Z1490,Z5861,Z1490,Z1490⟩,⟨Z2191,Z7074,Z2191,Z2191⟩,⟨(R Z3049 u115 115),Z7539,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5141,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z6194,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2339,Z7169,Z2339,Z2339⟩,⟨Z3262,Z7711,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z282,Z3635,Z282,Z282⟩,⟨(R u83 Z1187 83),Z5430,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R Z1923 u117 117),Z6530,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u113 Z2557 113),(R Z7317 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z497,Z3878,Z497,Z497⟩,⟨Z1349,Z5724,Z1349,Z1349⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6896 u54 54) u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2934 113),Z7444,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z679,Z4980,Z679,Z679⟩,⟨Z1513,(R Z6040 u75 75),Z1513,Z1513⟩,⟨Z2229,Z7107,Z2229,Z2229⟩,⟨Z3104,Z7563,Z3104,Z3104⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5182,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6246 u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2361 48),Z7190,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,Z7750,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3439,(R (R Z7788 u54 54) u118 118),(R u65 Z66 65)⟩,⟨Z1042,Z5247,Z1042,Z1042⟩,⟨Z1762,Z6314,Z1762,Z1762⟩,⟨(R u48 Z2409 48),Z7239,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z310,Z3708,Z310,Z310⟩,⟨(R u96 Z1241 96),Z5508,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1989,Z6590,Z1989,Z1989⟩,⟨(R Z2675 u115 115),(R Z7350 u75 75),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R u3 Z529 3),Z4536,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u83 Z1404 83),Z5773,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2146,(R (R Z7011 u54 54) u118 118),Z2146,Z2146⟩,⟨Z2990,(R (R Z7482 u54 54) u118 118),Z2990,Z2990⟩⟩,⟨⟨Z737,Z5065,Z737,Z737⟩,⟨(R u96 Z1558 96),Z6126,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),(R (R Z7132 u54 54) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3155 u117 117),Z7658,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3510,(R (R Z7809 u54 54) u118 118),(R u68 Z186 68)⟩,⟨Z1112,Z5284,Z1112,Z1112⟩,⟨(R Z1844 u4 4),Z6380,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2462 48),(R (R Z7273 u54 54) u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z379 u4 4),Z3827,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1292,Z5597,Z1292,Z1292⟩,⟨Z2020,Z6632,Z2020,Z2020⟩,⟨Z2797,(R Z7371 u75 75),Z2797,Z2797⟩⟩,⟨⟨Z628,Z4775,Z628,Z628⟩,⟨(R u96 Z1456 96),Z5831,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2177,(R Z7056 u75 75),Z2177,Z2177⟩,⟨(R (R Z3023 u51 51) u57 57),Z7523,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5116,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z6160,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2319,Z7154,Z2319,Z2319⟩,⟨(R Z3210 u118 118),(R (R Z7681 u54 54) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3589,(R (R Z7844 u54 54) u118 118),(R u65 Z239 65)⟩,⟨Z1148,Z5374,Z1148,Z1148⟩,⟨Z1865,Z6484,Z1865,Z1865⟩,⟨(R u112 Z2483 112),(R Z7301 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z475,Z3861,Z475,Z475⟩,⟨Z1329,Z5684,Z1329,Z1329⟩,⟨(R u48 Z2048 48),(R (R Z6684 u54 54) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2865,(R Z7393 u75 75),Z2865,Z2865⟩⟩,⟨⟨Z660,Z4904,Z660,Z660⟩,⟨Z1499,Z5870,Z1499,Z1499⟩,⟨Z2201,Z7079,Z2201,Z2201⟩,⟨Z3054,Z7543,Z3054,Z3054⟩⟩,⟨⟨Z922,Z5145,Z922,Z922⟩,⟨(R u96 Z1648 96),Z6206,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2343,(R Z7174 u75 75),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7733,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z288,Z3642,Z288,Z288⟩,⟨(R u83 Z1192 83),Z5453,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R Z1948 u54 54),Z6544,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2645,(R Z7333 u75 75),Z2645,Z2645⟩⟩,⟨⟨Z501,Z3885,Z501,Z501⟩,⟨Z1354,Z5731,Z1354,Z1354⟩,⟨Z2110,(R (R Z6912 u54 54) u118 118),Z2110,Z2110⟩,⟨Z2942,Z7454,Z2942,Z2942⟩⟩,⟨⟨Z694,Z5011,Z694,Z694⟩,⟨Z1517,Z6062,Z1517,Z1517⟩,⟨(R Z2238 u75 75),Z7111,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3109,Z7636,Z3109,Z3109⟩⟩,⟨⟨Z1002,Z5186,Z1002,Z1002⟩,⟨Z1723,(R Z6257 u75 75),Z1723,Z1723⟩,⟨(R u112 Z2375 112),Z7198,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3392,(R (R Z7762 u54 54) u118 118),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3451,Z7792,(R u65 Z70 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5259,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6324,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2429 112),Z7257,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z334,Z3733,Z334,Z334⟩,⟨Z1254,Z5536,Z1254,Z1254⟩,⟨Z1994,Z6598,Z1994,Z1994⟩,⟨(R Z2679 u115 115),(R Z7354 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z535 u9 9),Z4720,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1425 32),Z5788,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2158,(R Z7037 u75 75),Z2158,Z2158⟩,⟨Z2994,Z7503,Z2994,Z2994⟩⟩,⟨⟨Z741,Z5069,Z741,Z741⟩,⟨(R u32 Z1574 32),Z6138,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),Z7139,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3164,(R (R Z7662 u54 54) u118 118),Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3525,Z7814,(R u68 (R Z190 u67 67) 68)⟩,⟨Z1124,Z5298,Z1124,Z1124⟩,⟨(R u68 Z1848 68),Z6398,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2471 48),(R (R Z7283 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u68 Z398 68),Z3831,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R Z1302 u81 81),Z5624,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2025,Z6642,Z2025,Z2025⟩,⟨Z2821,(R Z7375 u75 75),Z2821,Z2821⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4802,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1476,Z5837,Z1476,Z1476⟩,⟨Z2182,(R Z7061 u75 75),Z2182,Z2182⟩,⟨Z3032,Z7530,Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5122,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),(R Z6172 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2329,(R (R Z7158 u54 54) u118 118),Z2329,Z2329⟩,⟨Z3234,Z7696,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z262,Z3615,Z262,Z262⟩,⟨(R u83 Z1175 83),Z5393,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6494,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2508 113),(R Z7305 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3866,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1338,Z5697,Z1338,Z1338⟩,⟨(R u112 Z2064 112),Z6698,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2891,(R Z7397 u75 75),Z2891,Z2891⟩⟩,⟨⟨Z667,Z4914,Z667,Z667⟩,⟨Z1503,Z5887,Z1503,Z1503⟩,⟨Z2205,Z7086,Z2205,Z2205⟩,⟨Z3078,Z7549,Z3078,Z3078⟩⟩,⟨⟨Z927,Z5156,Z927,Z927⟩,⟨(R u96 Z1652 96),(R (R Z6216 u54 54) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2347,(R Z7180 u75 75),Z2347,Z2347⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7737,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z292,Z3658,Z292,Z292⟩,⟨(R u32 Z1210 32),Z5461,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1955,Z6558,Z1955,Z1955⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7337 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z505,Z4148,Z505,Z505⟩,⟨Z1358,Z5742,Z1358,Z1358⟩,⟨Z2121,(R Z6928 u75 75),Z2121,Z2121⟩,⟨Z2962,Z7460,Z2962,Z2962⟩⟩,⟨⟨Z703,Z5046,Z703,Z703⟩,⟨(R u32 Z1523 32),(R (R Z6084 u54 54) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z7116,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u53 Z3119 53),Z7644,(R u53 Z3119 53),(R u53 Z3119 53)⟩⟩,⟨⟨(R Z1015 u4 4),Z5197,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z6276 u54 54) u75 75) u118 118),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z7206,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,Z7769,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3420,Z7775,(R u65 Z30 65)⟩,⟨(R u83 (R u68 Z1021 68) 83),Z5221,(R u83 (R u68 Z1021 68) 83),(R u83 (R u68 Z1021 68) 83)⟩,⟨Z1755,(R Z6292 u75 75),Z1755,Z1755⟩,⟨(R u112 Z2390 112),Z7212,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z297,Z3677,Z297,Z297⟩,⟨(R u32 Z1219 32),Z5484,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1971 u118 118),Z6571,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2668,(R Z7342 u75 75),Z2668,Z2668⟩⟩,⟨⟨Z510,Z4372,Z510,Z510⟩,⟨(R Z1381 u19 19),Z5749,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2134,(R (R Z6977 u54 54) u118 118),Z2134,Z2134⟩,⟨Z2979,Z7467,Z2979,Z2979⟩⟩,⟨⟨Z718,Z5058,Z718,Z718⟩,⟨(R u32 Z1535 32),Z6102,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),(R (R Z7123 u54 54) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3134,Z7650,Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3465,(R (R Z7798 u54 54) u118 118),(R u68 Z179 68)⟩,⟨(R Z1089 u81 81),Z5264,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1818,Z6338,Z1818,Z1818⟩,⟨(R u112 Z2434 112),Z7263,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3761,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5560,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2010,Z6608,Z2010,Z2010⟩,⟨(R u53 (R u49 Z2698 49) 53),(R Z7361 u75 75),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩⟩,⟨⟨(R Z591 u4 4),Z4751,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1440 96),Z5815,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2167,Z7046,Z2167,Z2167⟩,⟨Z2999,Z7508,Z2999,Z2999⟩⟩,⟨⟨Z749,Z5087,Z749,Z749⟩,⟨(R u32 Z1580 32),(R (R Z6149 u54 54) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2308,Z7144,Z2308,Z2308⟩,⟨(R Z3182 u54 54),Z7669,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3555,(R (R Z7825 u54 54) u118 118),(R u65 Z226 65)⟩,⟨Z1138,Z5306,Z1138,Z1138⟩,⟨(R u68 Z1854 68),Z6458,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2476 112),Z7289,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u65 Z449 65),Z3850,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1309,Z5651,Z1309,Z1309⟩,⟨(R u48 Z2035 48),Z6664,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7384 u75 75),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z648,Z4850,Z648,Z648⟩,⟨Z1484,Z5852,Z1484,Z1484⟩,⟨Z2187,(R Z7067 u75 75),Z2187,Z2187⟩,⟨Z3044,Z7536,Z3044,Z3044⟩⟩,⟨⟨Z894,Z5137,Z894,Z894⟩,⟨(R u32 Z1636 32),Z6188,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2335,(R (R Z7166 u54 54) u118 118),Z2335,Z2335⟩,⟨Z3252,Z7704,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z276,Z3620,Z276,Z276⟩,⟨Z1184,Z5420,Z1184,Z1184⟩,⟨Z1919,Z6520,Z1919,Z1919⟩,⟨(R u113 Z2551 113),(R Z7312 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,⟨Z1343,Z5710,Z1343,Z1343⟩,⟨(R u112 Z2073 112),Z6712,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2928 113),Z7426,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z676,Z4932,Z676,Z676⟩,⟨Z1510,Z6030,Z1510,Z1510⟩,⟨Z2217,Z7092,Z2217,Z2217⟩,⟨Z3100,(R (R Z7560 u54 54) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R Z934 u81 81),Z5176,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1657 96),(R Z6236 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),(R Z7185 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,Z7744,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3434,Z7783,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u83 (R u68 Z1025 68) 83),Z5236,(R u83 (R u68 Z1025 68) 83),(R u83 (R u68 Z1025 68) 83)⟩,⟨Z1759,Z6306,Z1759,Z1759⟩,⟨(R u48 Z2405 48),(R (R Z7233 u54 54) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u3 Z305 3),Z3703,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1235 96),Z5498,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1975 u118 118),(R (R Z6584 u54 54) u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2672,(R Z7347 u75 75),Z2672,Z2672⟩⟩,⟨⟨Z519,Z4444,Z519,Z519⟩,⟨(R u83 Z1395 83),Z5765,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2141,(R (R Z7004 u54 54) u118 118),Z2141,Z2141⟩,⟨Z2987,(R (R Z7479 u54 54) u118 118),Z2987,Z2987⟩⟩,⟨⟨Z723,Z5062,Z723,Z723⟩,⟨(R u96 Z1549 96),Z6112,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z7128,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3152 u117 117),(R (R Z7655 u54 54) u118 118),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3495,(R (R Z7803 u54 54) u118 118),(R u68 Z183 68)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5270,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1832,Z6348,Z1832,Z1832⟩,⟨(R u48 Z2457 48),Z7268,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z353,Z3799,Z353,Z353⟩,⟨Z1286,Z5583,Z1286,Z1286⟩,⟨Z2017,Z6624,Z2017,Z2017⟩,⟨(R u53 Z2789 53),(R Z7366 u75 75),(R u53 Z2789 53),(R u53 Z2789 53)⟩⟩,⟨⟨Z618,Z4767,Z618,Z618⟩,⟨(R u96 Z1450 96),Z5825,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2171,Z7052,Z2171,Z2171⟩,⟨Z3018,Z7513,Z3018,Z3018⟩⟩,⟨⟨Z774,Z5104,Z774,Z774⟩,⟨(R u96 Z1600 96),Z6154,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2313,Z7150,Z2313,Z2313⟩,⟨Z3194,(R (R Z7678 u54 54) u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3561,(R (R Z7835 u54 54) u118 118),(R u65 Z233 65)⟩,⟨(R Z1145 u118 118),Z5339,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u68 Z1860 68),(R (R Z6476 u54 54) u118 118),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2480 112),(R Z7298 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z459,Z3858,Z459,Z459⟩,⟨Z1317,Z5671,Z1317,Z1317⟩,⟨(R u48 Z2044 48),(R (R Z6678 u54 54) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2847,(R (R (R Z7390 u54 54) u75 75) u118 118),Z2847,Z2847⟩⟩,⟨⟨Z653,Z4875,Z653,Z653⟩,⟨Z1491,Z5862,Z1491,Z1491⟩,⟨Z2192,Z7076,Z2192,Z2192⟩,⟨(R Z3050 u115 115),Z7540,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5142,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z6196,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2340,Z7170,Z2340,Z2340⟩,⟨Z3264,(R (R Z7713 u54 54) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z283,Z3637,Z283,Z283⟩,⟨Z1188,Z5432,Z1188,Z1188⟩,⟨Z1924,Z6532,Z1924,Z1924⟩,⟨(R u113 Z2558 113),(R Z7318 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z498,Z3879,Z498,Z498⟩,⟨Z1350,Z5726,Z1350,Z1350⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6898,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),Z7445,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z680,Z4984,Z680,Z680⟩,⟨Z1514,Z6044,Z1514,Z1514⟩,⟨Z2232,Z7108,Z2232,Z2232⟩,⟨Z3105,Z7633,Z3105,Z3105⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5183,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6252 u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2362 48),Z7193,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,Z7753,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3445,(R (R Z7789 u54 54) u118 118),(R u65 Z67 65)⟩,⟨Z1044,Z5253,Z1044,Z1044⟩,⟨Z1763,Z6318,Z1763,Z1763⟩,⟨(R u48 Z2410 48),(R (R Z7243 u54 54) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u3 Z319 3),Z3710,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1242 96),Z5520,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1990,Z6592,Z1990,Z1990⟩,⟨(R Z2676 u115 115),(R Z7351 u75 75),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R u3 Z530 3),Z4620,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R Z1409 u75 75),Z5778,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2154,Z7015,Z2154,Z2154⟩,⟨Z2991,Z7485,Z2991,Z2991⟩⟩,⟨⟨Z738,Z5066,Z738,Z738⟩,⟨(R u96 Z1559 96),Z6130,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),Z7133,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3156 u117 117),Z7659,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3512,(R (R Z7810 u54 54) u118 118),(R u68 Z187 68)⟩,⟨(R Z1119 u54 54),Z5287,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1845,(R (R Z6384 u54 54) u118 118),Z1845,Z1845⟩,⟨(R u48 Z2465 48),Z7274,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u68 Z380 68),Z3828,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1296,Z5601,Z1296,Z1296⟩,⟨Z2021,(R (R Z6634 u54 54) u118 118),Z2021,Z2021⟩,⟨(R u53 Z2801 53),(R (R (R Z7372 u54 54) u75 75) u118 118),(R u53 Z2801 53),(R u53 Z2801 53)⟩⟩,⟨⟨Z634,Z4779,Z634,Z634⟩,⟨(R u96 Z1457 96),Z5832,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2179,(R Z7057 u75 75),Z2179,Z2179⟩,⟨(R (R Z3025 u51 51) u57 57),Z7524,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5118,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z6164,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2326,Z7155,Z2326,Z2326⟩,⟨Z3211,Z7682,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z244,Z3595,(R (R Z7845 u54 54) u118 118),Z244⟩,⟨Z1164,Z5381,Z1164,Z1164⟩,⟨Z1871,Z6490,Z1871,Z1871⟩,⟨(R u112 Z2484 112),(R (R (R Z7302 u54 54) u75 75) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z478,Z3862,Z478,Z478⟩,⟨Z1330,Z5686,Z1330,Z1330⟩,⟨(R u48 Z2050 48),(R (R Z6686 u54 54) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2866 u54 54),(R Z7394 u75 75),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z663,Z4906,Z663,Z663⟩,⟨Z1500,Z5871,Z1500,Z1500⟩,⟨Z2202,Z7081,Z2202,Z2202⟩,⟨Z3074,Z7544,Z3074,Z3074⟩⟩,⟨⟨Z923,Z5146,Z923,Z923⟩,⟨(R u96 Z1649 96),Z6208,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2344,(R Z7176 u75 75),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7734,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z289,Z3644,Z289,Z289⟩,⟨(R u83 Z1193 83),Z5455,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R Z1950 u54 54),Z6548,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2646,(R Z7334 u75 75),Z2646,Z2646⟩⟩,⟨⟨Z502,Z3886,Z502,Z502⟩,⟨Z1355,Z5732,Z1355,Z1355⟩,⟨Z2113,(R Z6920 u75 75),Z2113,Z2113⟩,⟨Z2946,Z7455,Z2946,Z2946⟩⟩,⟨⟨Z695,Z5017,Z695,Z695⟩,⟨Z1518,Z6066,Z1518,Z1518⟩,⟨(R Z2239 u75 75),(R (R Z7113 u54 54) u118 118),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u53 Z3113 53),(R (R Z7638 u54 54) u118 118),(R u53 Z3113 53),(R u53 Z3113 53)⟩⟩,⟨⟨Z1004,Z5189,Z1004,Z1004⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6259 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z7201,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,Z7763,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3452,Z7793,(R u65 Z71 65)⟩,⟨Z1070,Z5260,Z1070,Z1070⟩,⟨Z1796,Z6328,Z1796,Z1796⟩,⟨(R u112 Z2430 112),Z7258,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z335,Z3756,Z335,Z335⟩,⟨Z1255,Z5537,Z1255,Z1255⟩,⟨Z1996,Z6599,Z1996,Z1996⟩,⟨Z2680,(R Z7356 u75 75),Z2680,Z2680⟩⟩,⟨⟨Z565,Z4732,Z565,Z565⟩,⟨(R u32 Z1426 32),Z5799,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2159,Z7039,Z2159,Z2159⟩,⟨Z2995,Z7504,Z2995,Z2995⟩⟩,⟨⟨Z742,Z5070,Z742,Z742⟩,⟨(R u32 Z1575 32),Z6140,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,(R (R Z7140 u54 54) u118 118),Z2295,Z2295⟩,⟨Z3165,Z7663,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3528,Z7816,(R u68 (R Z191 u67 67) 68)⟩,⟨Z1126,Z5302,Z1126,Z1126⟩,⟨Z1850,Z6400,Z1850,Z1850⟩,⟨(R u112 Z2472 112),(R (R Z7284 u54 54) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z403,Z3832,Z403,Z403⟩,⟨(R Z1304 u81 81),Z5632,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2026,Z6644,Z2026,Z2026⟩,⟨Z2822,(R Z7376 u75 75),Z2822,Z2822⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4812,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1478,Z5841,Z1478,Z1478⟩,⟨Z2183,(R Z7062 u75 75),Z2183,Z2183⟩,⟨Z3035,Z7531,Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5126,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z6174,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2330,Z7162,Z2330,Z2330⟩,⟨Z3235,Z7698,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z263,Z3616,Z263,Z263⟩,⟨Z1177,Z5394,Z1177,Z1177⟩,⟨Z1899,Z6502,Z1899,Z1899⟩,⟨(R u113 Z2509 113),(R Z7306 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z485 u2 2),Z3868,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1339,Z5701,Z1339,Z1339⟩,⟨(R u112 Z2065 112),Z6700,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2892 u118 118),Z7399,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z668,Z4916,Z668,Z668⟩,⟨Z1505,Z5930,Z1505,Z1505⟩,⟨Z2207,Z7087,Z2207,Z2207⟩,⟨Z3080,Z7553,Z3080,Z3080⟩⟩,⟨⟨(R Z930 u81 81),Z5164,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1653 96),Z6222,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2348,(R Z7181 u75 75),Z2348,Z2348⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7738,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z293,Z3660,Z293,Z293⟩,⟨(R u32 Z1212 32),Z5462,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1957,Z6560,Z1957,Z1957⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7338 u54 54) u75 75) u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z506,Z4172,Z506,Z506⟩,⟨Z1359,Z5743,Z1359,Z1359⟩,⟨Z2122,Z6934,Z2122,Z2122⟩,⟨(R (R Z2967 u50 50) u57 57),Z7461,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z704,Z5053,Z704,Z704⟩,⟨(R u32 Z1531 32),Z6090,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2249 48),Z7117,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u53 Z3120 53),Z7646,(R u53 Z3120 53),(R u53 Z3120 53)⟩⟩,⟨⟨(R u83 Z1016 83),Z5203,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1749,(R Z6280 u75 75),Z1749,Z1749⟩,⟨(R u112 Z2386 112),Z7207,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,(R (R Z7771 u54 54) u118 118),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34228 ok34228)
