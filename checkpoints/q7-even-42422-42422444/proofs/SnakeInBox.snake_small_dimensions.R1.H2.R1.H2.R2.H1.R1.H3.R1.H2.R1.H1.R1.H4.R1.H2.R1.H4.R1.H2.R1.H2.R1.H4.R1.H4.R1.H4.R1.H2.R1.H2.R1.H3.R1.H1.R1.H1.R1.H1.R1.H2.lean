import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s19561 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 9076870019049658892302) (lf 1155209) (lf 1155209)) (node (lf 8523341879) (lf 1107993268392067122) (lf 8523341879) (lf 8523341879)) (lf 15705358564) (lf 6862999537914772619308)) (node (node (lf 14429905055) (lf 909835981346619412) (lf 14429905055) (lf 14429905055)) (node (lf 8560262142083443769480) (lf 130855440597066) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7852679219) (lf 747672308289945608)) (node (node (lf 31338833174565) (lf 134150754304026) (lf 31338833174565) (lf 31338833174565)) (lf 16174948497) (lf 9445881518900173848766) (lf 1044912086343385100)) (node (node (lf 7717969971) (lf 8781532975879558823974) (lf 7717969971) (lf 7717969971)) (lf 67626072694859) (lf 3342661) (lf 1107963581577723918))) (node (node (node (lf 92919001391241) (lf 90162772344852) (lf 92919001391241) (lf 92919001391241)) (node (lf 1548465) (lf 1126010965704917042) (lf 1548465) (lf 1548465)) (lf 15503777959) (lf 1056788)) (node (node (lf 6107389979) (lf 1098993765584617492) (lf 6107389979) (lf 6107389979)) (node (lf 51132458688581) (lf 9224444021117626990696) (lf 51132458688581) (lf 51132458688581)) (lf 1135043461982748884) (lf 891787497708077064)) (node (node (lf 8560081976655523119240) (lf 11006197796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 64327135158293) (lf 3293449) (lf 9076545758776975998988)) (node (node (lf 1499191) (lf 9224480013630762303526) (lf 1499191) (lf 1499191)) (lf 138003407790235) (lf 3359063) (lf 9224110705267177717774))) (node (node (node (lf 1216014783430656015) (lf 1098969576328445972) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1630279) (lf 1108016358136594482) (lf 1630279) (lf 1630279)) (lf 7449960523) (lf 639585916695986184)) (node (node (lf 14966579343) (lf 9076536759274302636058) (lf 14966579343) (lf 14966579343)) (lf 61028197556239) (lf 136905775554793) (lf 9076689871766028861448)) (node (node (lf 1433647) (lf 8781559996377811468324) (lf 1433647) (lf 1433647)) (lf 119311441748167) (lf 3490079) (lf 8560181039900245147660)) (node (node (lf 12416622745) (lf 1098986069003108394) (lf 12416622745) (lf 12416622745)) (lf 14832803997) (lf 3211625) (lf 882783596854001678))) (node (node (node (lf 114908697059465) (lf 111055640870932) (lf 114908697059465) (lf 114908697059465)) (node (lf 57729796874311) (lf 9224480030123436720196) (lf 57729796874311) (lf 57729796874311)) (lf 131407411798191) (lf 1044909887320129544)) (node (node (lf 15369314469) (lf 891797393312727066) (lf 15369314469) (lf 15369314469)) (lf 131406606491791) (lf 139105067032763) (lf 7453124193896525578252)) (node (node (lf 1071961176664227982) (lf 891803990382428198) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8120901719) (lf 3244331) (lf 9003083041655174840332)) (node (node (lf 4094124085) (lf 1071972167417741354) (lf 4094124085) (lf 4094124085)) (lf 14966972575) (lf 3219847) (lf 8560181040999756775438)))) (node (node (node (node (lf 1613965) (lf 9224480000436622770190) (lf 1613965) (lf 1613965)) (node (lf 12819292335) (lf 1044943972181000242) (lf 12819292335) (lf 12819292335)) (lf 16443547845) (lf 9150539918246993887276)) (node (node (lf 14362787998) (lf 1071965570347876372) (lf 14362787998) (lf 14362787998)) (node (lf 1486246157188956235) (lf 9076870052035007725642) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 8255332435) (lf 9076545756577952743432)) (node (node (lf 57727112241161) (lf 9224443978236673507354) (lf 57727112241161) (lf 57727112241161)) (lf 6107603027) (lf 2105597) (lf 1107962482066096140)) (node (node (lf 33538661834789) (lf 8560199068592405823526) (lf 33538661834789) (lf 33538661834789)) (lf 138003542139091) (lf 3260743) (lf 693632410759413774))) (node (node (node (lf 1155085) (lf 1044925280483049492) (lf 1155085) (lf 1155085)) (node (lf 1613893) (lf 1098993765584617522) (lf 1613893) (lf 1613893)) (lf 1621361844068098088) (lf 1318962)) (node (node (lf 119859250970779) (lf 1071984262045827092) (lf 119859250970779) (lf 119859250970779)) (node (lf 121509793849541) (lf 137455463252086) (lf 121509793849541) (lf 121509793849541)) (lf 69826975031351) (lf 9127215112)) (node (node (lf 1342130966160048171) (lf 882795691481907236) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 102762974726248130400632852) (lf 3326221) (lf 1107962482066276364)) (node (node (lf 12819292327) (lf 115454224252970) (lf 12819292327) (lf 12819292327)) (lf 9224371956933029609626) (lf 3408225) (lf 9076545759876487626766))) (node (node (node (lf 95668115996815) (lf 107756703268884) (lf 95668115996815) (lf 95668115996815)) (node (lf 179226167328839) (lf 1126035154961088562) (lf 179226167328839) (lf 179226167328839)) (lf 7181262891) (lf 78074452492296)) (node (node (lf 270361) (lf 7305658335394219212826) (lf 270361) (lf 270361)) (lf 114912858300559) (lf 136905641107641) (lf 111059801817096)) (node (node (lf 34637770743823) (lf 115459727441956) (lf 34637770743823) (lf 34637770743823)) (lf 14564384967) (lf 3227941) (lf 111060070252556)) (node (node (lf 16711622809) (lf 1044943972181000234) (lf 16711622809) (lf 16711622809)) (lf 6376087639) (lf 3285391) (lf 1044913185855258638))) (node (node (node (lf 221205) (lf 130849266090004) (lf 221205) (lf 221205)) (node (lf 119310502125765) (lf 115462009143366) (lf 119310502125765) (lf 119310502125765)) (lf 9372026984762365821102) (lf 1107960283042840584)) (node (node (lf 30239724216359) (lf 1071941381091901466) (lf 30239724216359) (lf 30239724216359)) (lf 8781650092566125265038) (lf 1144052309766652090) (lf 8781289767206029213708)) (node (node (lf 11879702697) (lf 1098969576328478758) (lf 11879702697) (lf 11879702697)) (lf 14564384981) (lf 3326259) (lf 738668406630416398)) (node (node (lf 12685107373) (lf 16778215466) (lf 12685107373) (lf 12685107373)) (lf 1827033) (lf 3416479) (lf 8781559984283183562766)))) (node (node (node (node (lf 1188989886728896521) (lf 891797393312530452) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 17114325167) (lf 1107994367903711282) (lf 17114325167) (lf 17114325167)) (lf 16577798375) (lf 76974471397388)) (node (node (lf 14563877001) (lf 1044946171204288532) (lf 14563877001) (lf 14563877001)) (node (lf 129207314800843) (lf 9224416987425234813010) (lf 129207314800843) (lf 129207314800843)) (lf 68727597867093) (lf 909801896485928968)) (node (node (lf 101716168335525) (lf 7231871364596804927524) (lf 101716168335525) (lf 101716168335525)) (lf 120410953392339) (lf 3252619) (lf 738667308058443788)) (node (node (lf 64324987297813) (lf 9076707902657212792870) (lf 64324987297813) (lf 64324987297813)) (lf 122610245066955) (lf 3195211) (lf 9224065669270903930894))) (node (node (node (lf 13758505101) (lf 91262820859924) (lf 13758505101) (lf 13758505101)) (node (lf 178126521466949) (lf 1071984262045827122) (lf 178126521466949) (lf 178126521466949)) (lf 136904835899561) (lf 5239505895649074839560)) (node (node (lf 990879889489084556) (lf 16509747220) (lf 990879889489084556) (lf 990879889489084556)) (lf 936861435992506508) (lf 13798732086116386258998) (lf 1125974681821003784)) (node (node (lf 26941055131685) (lf 1071946878650040356) (lf 26941055131685) (lf 26941055131685)) (lf 134705007206611) (lf 3326223) (lf 945832893065084940)) (node (node (lf 3825639465) (lf 134148203626538) (lf 3825639465) (lf 3825639465)) (lf 6241820749) (lf 3539297) (lf 891790796242894862))) (node (node (node (lf 113261375897743) (lf 127550328487956) (lf 113261375897743) (lf 113261375897743)) (node (lf 126457663258823) (lf 115461874925636) (lf 126457663258823) (lf 126457663258823)) (lf 137454927306954) (lf 738665108095533064)) (node (node (lf 1319065) (lf 9224119719063502241818) (lf 1319065) (lf 1319065)) (lf 131405532717255) (lf 2056315) (lf 9076743914961557405704)) (node (node (lf 131403519221927) (lf 9003056033251550101540) (lf 131403519221927) (lf 131403519221927)) (lf 14967038163) (lf 3162407) (lf 8781596011980690964492)) (node (node (lf 67623924949019) (lf 1044946171204288554) (lf 67623924949019) (lf 67623924949019)) (lf 6375989279) (lf 3506545) (lf 1107963581577969678))) (node (node (node (lf 679963) (lf 891820483057057812) (lf 679963) (lf 679963)) (node (lf 128107668906183) (lf 137452242026566) (lf 128107668906183) (lf 128107668906183)) (lf 13577380161132323012656) (lf 8559982879317617229832)) (node (node (lf 100617059377319) (lf 107762474844186) (lf 100617059377319) (lf 100617059377319)) (lf 14027448521) (lf 1153060609204125884) (lf 738667307118788620)) (node (node (lf 16174686381) (lf 909818389160411174) (lf 16174686381) (lf 16174686381)) (lf 14564368585) (lf 3408193) (lf 882783596853755918)) (node (node (lf 16980091061) (lf 1126035154961088554) (lf 16980091061) (lf 16980091061)) (lf 1777873) (lf 6346382606463792283672) (lf 115458251046926)))) (node (node (node (node (lf 13490069641) (lf 10334978068) (lf 13490069641) (lf 13490069641)) (node (lf 1564857) (lf 13556596786) (lf 1564857) (lf 1564857)) (lf 16040911047) (lf 3355713556)) (node (node (lf 3959660571) (lf 1126010965704917012) (lf 3959660571) (lf 3959660571)) (node (lf 128657491853515) (lf 9224444009022999085138) (lf 128657491853515) (lf 128657491853515)) (lf 13724936103172250681396) (lf 1071931485487185928)) (node (node (lf 101716168335497) (lf 9224119724561060380708) (lf 101716168335497) (lf 101716168335497)) (lf 14631485651) (lf 3514795) (lf 747674506776330252)) (node (node (lf 103366442524836) (lf 9076843010646034153510) (lf 103366442524836) (lf 103366442524836)) (lf 122610245001371) (lf 3277139) (lf 90169483231246))) (node (node (node (lf 1171471) (lf 945847186716147732) (lf 1171471) (lf 1171471)) (node (lf 14295867589) (lf 16375513138) (lf 14295867589) (lf 14295867589)) (lf 8855486620552901755048) (lf 7748263089678137262088)) (node (node (lf 10551960982613844549658) (lf 1126034055449444372) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 1695823) (lf 1117028512710705334) (lf 9002893888271801679880)) (node (node (lf 103365905588388) (lf 107763145932836) (lf 103365905588388) (lf 103365905588388)) (lf 1098999269854716100) (lf 3522841) (lf 1098955282677383180)) (node (node (lf 12416639145) (lf 909834881834975274) (lf 12416639145) (lf 12416639145)) (lf 16980353243) (lf 3260771) (lf 9529802766))) (node (node (node (lf 82209907429036952849072136) (lf 135247849406484) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 44535120453701) (lf 130855037943876) (lf 44535120453701) (lf 44535120453701)) (lf 13503584176538449985582) (lf 882780298318872584)) (node (node (lf 160531650773029) (lf 1071941381091835930) (lf 160531650773029) (lf 160531650773029)) (lf 131405532717199) (lf 69827243499579) (lf 9224479997138087886856)) (node (node (lf 131403384938639) (lf 9224443983734231646244) (lf 131403384938639) (lf 131403384938639)) (lf 14967038151) (lf 3326247) (lf 9003056020057410568204)) (node (node (lf 138001528610971) (lf 1107996566926999594) (lf 138001528610971) (lf 138001528610971)) (lf 14967070879) (lf 3211639) (lf 107761669537806))) (node (node (node (lf 29139004497941) (lf 13153894420) (lf 29139004497941) (lf 29139004497941)) (node (lf 128107668906181) (lf 127556905664586) (lf 128107668906181) (lf 128107668906181)) (lf 1153054011328954544) (lf 7231862342004387381256)) (node (node (lf 126456052383911) (lf 115459056353306) (lf 126456052383911) (lf 126456052383911)) (lf 16174948557) (lf 140204578889967) (lf 882782497342128140)) (node (node (lf 8855234388183685070992) (lf 1107976775717503014) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14564270233) (lf 3178821) (lf 1044913185855012878)) (node (node (lf 9298010295745849426076) (lf 1044942872669356082) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 23757471850) (lf 7822194192156302082076) (lf 9076842997451894620174))))) (node (node (node (node (node (lf 1351817) (lf 9224443971639603740686) (lf 1351817) (lf 1351817)) (node (lf 12819325111) (lf 1126007667169984562) (lf 12819325111) (lf 12819325111)) (lf 16443580645) (lf 7822230229749414133804)) (node (node (lf 12215107736) (lf 945864778902454292) (lf 12215107736) (lf 12215107736)) (node (lf 8560262142083443753096) (lf 134153975529546) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8255365235) (lf 7231871349203642138632)) (node (node (lf 22542605918217) (lf 135250265948186) (lf 22542605918217) (lf 22542605918217)) (lf 1728595) (lf 1056895) (lf 9395404812)) (node (node (lf 7718002739) (lf 9002893904764476096550) (lf 7718002739) (lf 7718002739)) (lf 67626072629275) (lf 3162439) (lf 1125977980355641358))) (node (node (node (lf 110511187435657) (lf 90163309215764) (lf 110511187435657) (lf 110511187435657)) (node (lf 1548449) (lf 1044950569250865202) (lf 1548449) (lf 1548449)) (lf 9076870068535266164902) (lf 2105364)) (node (node (lf 102265185861787) (lf 1108000964973576212) (lf 102265185861787) (lf 102265185861787)) (node (lf 42336231399437) (lf 9224480049914646020200) (lf 42336231399437) (lf 42336231399437)) (lf 1135043461982748852) (lf 909801896485994504)) (node (node (lf 8560118005452542083208) (lf 1071946878649974820) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 64327403610181) (lf 3326217) (lf 9224119711366920847372)) (node (node (lf 65424633258023) (lf 107756703334442) (lf 65424633258023) (lf 65424633258023)) (lf 9224371956933029675210) (lf 3539291) (lf 747675606824828942))) (node (node (node (lf 1216014783430770703) (lf 1107976775717404692) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1468220762757857351) (lf 1126030756914511922) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 7449960491) (lf 639585917232857096)) (node (node (lf 8191210140627843104910) (lf 9224110711864247484442) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 61028197523471) (lf 136905775554777) (lf 9224263824355973709832)) (node (node (lf 34637770743847) (lf 9076707901557701165092) (lf 34637770743847) (lf 34637770743847)) (lf 135804250415315) (lf 3522847) (lf 108861046964236)) (node (node (lf 16711622837) (lf 1107993268392067114) (lf 16711622837) (lf 16711622837)) (lf 16980353229) (lf 3309929) (lf 891790796242960398))) (node (node (node (lf 6493974569610265067656) (lf 115454224252948) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 57729259986953) (lf 8560199086184591867974) (lf 57729259986953) (lf 57729259986953)) (lf 9372026984762366017742) (lf 9126969352)) (node (node (lf 15369412773) (lf 909811792090644506) (lf 15369412773) (lf 15369412773)) (lf 8781650092566125297862) (lf 140204578791643) (lf 7748272099076415275020)) (node (node (lf 3288703017) (lf 909818389160345638) (lf 3288703017) (lf 3288703017)) (lf 5973385289) (lf 3309867) (lf 9076870017950147264524)) (node (node (lf 4094124077) (lf 1126015363751493674) (lf 4094124077) (lf 4094124077)) (lf 17114587295) (lf 3244411) (lf 7748542316153569624078)))) (node (node (node (node (lf 1613989) (lf 84665214124052) (lf 1613989) (lf 1613989)) (node (lf 12819292319) (lf 13288128562) (lf 12819292319) (lf 12819292319)) (lf 16443547813) (lf 9298113870836938735660)) (node (node (lf 1253401) (lf 1107994367903711252) (lf 1253401) (lf 1253401)) (node (lf 1486246157188972619) (lf 9224444004624952574026) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 8255332403) (lf 74770146476040)) (node (node (lf 57727112224777) (lf 9224470999834437779482) (lf 57727112224777) (lf 57727112224777)) (lf 7718215763) (lf 2105593) (lf 1125976880844013580)) (node (node (lf 29140480991253) (lf 111061815083046) (lf 29140480991253) (lf 29140480991253)) (lf 121510733439131) (lf 3293511) (lf 693632411296284686))) (node (node (node (lf 1207006484530069517) (lf 11006148628) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1459212463857270853) (lf 1108000964973576242) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1621357445551554600) (lf 2105394)) (node (node (lf 85837127663781805736280084) (lf 1108013059601661972) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112713566560397) (lf 9224471046013926146158) (lf 112713566560397) (lf 112713566560397)) (lf 13798732086666477846614) (lf 1071931485487251464)) (node (node (lf 1342130966965354539) (lf 909817289648783396) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 119311307530437) (lf 3211535) (lf 882782497342373900)) (node (node (lf 16577388711) (lf 127550328553514) (lf 16577388711) (lf 16577388711)) (lf 6241869909) (lf 3473761) (lf 9224119712466432475150))) (node (node (node (lf 113260302041231) (lf 108856349114388) (lf 113260302041231) (lf 113260302041231)) (node (lf 118211393167559) (lf 108864805060676) (lf 118211393167559) (lf 118211393167559)) (lf 16846282987) (lf 8781289765007005958152)) (node (node (lf 270353) (lf 91269800181786) (lf 270353) (lf 270353)) (lf 114912858267791) (lf 9445854497302812229816) (lf 9002920909869565952008)) (node (node (lf 61026049810447) (lf 8781596025174830497828) (lf 61026049810447) (lf 61026049810447)) (lf 16577667287) (lf 3260709) (lf 9224281840953506480140)) (node (node (lf 1531963) (lf 13288128554) (lf 1531963) (lf 1531963)) (lf 6376087583) (lf 3309935) (lf 9529868302))) (node (node (node (lf 417813) (lf 134148203626516) (lf 417813) (lf 417813)) (node (lf 128106595147973) (lf 9224317901636362715206) (lf 128106595147973) (lf 128106595147973)) (lf 9372026984762097385646) (lf 1125974681820758024)) (node (node (lf 161631296618535) (lf 1098962979258777626) (lf 161631296618535) (lf 161631296618535)) (lf 7583965257) (lf 1153060609606975708) (lf 9076437672385918910476)) (node (node (lf 11879702673) (lf 1107976775717437478) (lf 11879702673) (lf 11879702673)) (lf 14564384969) (lf 3391797) (lf 747675606019375118)) (node (node (lf 12685107357) (lf 1099009158747635754) (lf 12685107357) (lf 12685107357)) (lf 1827025) (lf 3383707) (lf 9002920913168100835342)))) (node (node (node (node (lf 1188989886728962057) (lf 909811792090447892) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 17114325151) (lf 1126008766681628722) (lf 17114325151) (lf 17114325151)) (lf 15638257863) (lf 909805195020738574)) (node (node (lf 14564139161) (lf 13556596756) (lf 14564139161) (lf 14564139161)) (node (lf 1053962173398221003) (lf 130855977467986) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 68727597867061) (lf 945830694041763848)) (node (node (lf 128104447402149) (lf 7453232293481722200100) (lf 128104447402149) (lf 128104447402149)) (lf 119861130461395) (lf 3318163) (lf 7748371178268217606156)) (node (node (lf 93091568025198314593337364) (lf 9224281855247157641254) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 138003676356819) (lf 3244363) (lf 738668407570071566))) (node (node (node (lf 13758603405) (lf 882796790993436692) (lf 13758603405) (lf 13758603405)) (node (lf 117111747322053) (lf 1108013059601662002) (lf 117111747322053) (lf 117111747322053)) (lf 132506789159081) (lf 630578715964833800)) (node (node (lf 990895282853224602) (lf 16778215444) (lf 990895282853224602) (lf 990895282853224602)) (lf 990906280989769868) (lf 136905775308983) (lf 7453367386077380771848)) (node (node (lf 33538124898341) (lf 1107975676205875236) (lf 33538124898341) (lf 33538124898341)) (lf 134704470319301) (lf 3457297) (lf 1044912086343630860)) (node (node (lf 3825639449) (lf 135247849472042) (lf 3825639449) (lf 3825639449)) (lf 8389369941) (lf 3162467) (lf 909805195020812302))) (node (node (node (lf 1187857) (lf 344084) (lf 1187857) (lf 1187857)) (node (lf 126458200129735) (lf 8781695121958818873412) (lf 126458200129735) (lf 126458200129735)) (lf 1957999) (lf 747672307484491784)) (node (node (lf 1319057) (lf 84665751126042) (lf 1319057) (lf 1319057)) (lf 113813078204559) (lf 69827377979499) (lf 9224317867551502254088)) (node (node (lf 131403519221903) (lf 9076843009546522525732) (lf 131403519221903) (lf 131403519221903)) (lf 135804116164807) (lf 3211559) (lf 9002956940865608237068)) (node (node (lf 67623924883483) (lf 13556596778) (lf 67623924883483) (lf 67623924883483)) (lf 14967070935) (lf 3539313) (lf 1125977980355887118))) (node (node (node (lf 679987) (lf 909834881834975252) (lf 679987) (lf 679987)) (node (lf 119310502125705) (lf 9224480031222948347974) (lf 119310502125705) (lf 119310502125705)) (lf 13577380161131920359472) (lf 84671522357256)) (node (node (lf 100067236446375) (lf 9224254827052323602458) (lf 100067236446375) (lf 100067236446375)) (lf 16174948559) (lf 2089087) (lf 747674506507747340)) (node (node (lf 11879653521) (lf 11140481062) (lf 11879653521) (lf 11879653521)) (lf 16711885013) (lf 3506497) (lf 891790796242714638)) (node (node (lf 12684992669) (lf 891820483057057842) (lf 12684992669) (lf 12684992669)) (lf 1777825) (lf 6641602569237720039448) (lf 9224317870850037137422)))) (node (node (node (node (lf 11342651529) (lf 1107970178647539732) (lf 11342651529) (lf 11342651529)) (node (lf 1564849) (lf 1071967769371164722) (lf 1564849) (lf 1564849)) (lf 16040911015) (lf 8657453076)) (node (node (lf 50031738724379) (lf 1044950569250865172) (lf 50031738724379) (lf 50031738724379)) (node (lf 128657491869899) (lf 9076897078030818508882) (lf 128657491869899) (lf 128657491869899)) (lf 13724918087124272185396) (lf 1098953083654062088)) (node (node (lf 128105521160359) (lf 90163309264932) (lf 128105521160359) (lf 128105521160359)) (lf 1744981) (lf 3547567) (lf 747674507313201164)) (node (node (lf 134153036562613) (lf 135251071254566) (lf 134153036562613) (lf 134153036562613)) (lf 138003407855819) (lf 3293523) (lf 8781388847497343172622))) (node (node (node (lf 43433863553039) (lf 1044926379994693652) (lf 43433863553039) (lf 43433863553039)) (node (lf 15369609413) (lf 16509747250) (lf 15369609413) (lf 15369609413)) (lf 9150634525732254580904) (lf 9002641686692668473352)) (node (node (lf 10671579279) (lf 1126035154961088532) (lf 10671579279) (lf 10671579279)) (lf 44535523139655) (lf 1144050110474928310) (lf 9076680864566774104072)) (node (node (lf 96768634421388) (lf 8560181053094384680996) (lf 96768634421388) (lf 96768634421388)) (lf 1761367) (lf 3473693) (lf 1107962482066341900)) (node (node (lf 12416639129) (lf 945863679390810154) (lf 12416639129) (lf 12416639129)) (lf 14832853149) (lf 3309923) (lf 1071934784022069262))) (node (node (node (lf 97316511015053) (lf 137447141097492) (lf 97316511015053) (lf 97316511015053)) (node (lf 48933166964805) (lf 135253084520516) (lf 48933166964805) (lf 48933166964805)) (lf 140203907735787) (lf 891787497707831304)) (node (node (lf 160532187643941) (lf 1107970178647670810) (lf 160532187643941) (lf 160532187643941)) (lf 131406606491847) (lf 67627683373115) (lf 639588114242846732)) (node (node (lf 1071961176731410598) (lf 9224480012531250675748) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 16577650887) (lf 3522857) (lf 9076842996352382992396)) (node (node (lf 137451705696443) (lf 1126010965704917034) (lf 137451705696443) (lf 137451705696443)) (lf 14967038159) (lf 3252619) (lf 8781532962685419290638))) (node (node (node (lf 46731190542357) (lf 1071964470836232212) (lf 46731190542357) (lf 46731190542357)) (node (lf 128107132035209) (lf 8781695125257353756746) (lf 128107132035209) (lf 128107132035209)) (lf 7986913395) (lf 7453223270889304653832)) (node (node (lf 126456052433063) (lf 127553684439066) (lf 126456052433063) (lf 126456052433063)) (lf 14027432081) (lf 140204578824415) (lf 891789696731086860)) (node (node (lf 3691421747) (lf 1125991174495420454) (lf 3691421747) (lf 3691421747)) (lf 16711884953) (lf 3195205) (lf 9529622542)) (node (node (lf 4228341815) (lf 13153894450) (lf 4228341815) (lf 4228341815)) (lf 1892581) (lf 7895990182247599030312) (lf 9224416950041839468558))))) (node (node (node (node (node (lf 1613961) (lf 9076897040647423164430) (lf 1613961) (lf 1613961)) (node (lf 12819325103) (lf 909835981346619442) (lf 12819325103) (lf 12819325103)) (lf 15638241477) (lf 9150395803058917769260)) (node (node (lf 14362591384) (lf 1044943972181000212) (lf 14362591384) (lf 14362591384)) (node (lf 1663051) (lf 137452510462026) (lf 1663051) (lf 1663051)) (lf 7986896979) (lf 7453232278088559411208)) (node (node (lf 57727112241189) (lf 137449289236506) (lf 57727112241189) (lf 57727112241189)) (lf 50033618231379) (lf 1056881) (lf 1071933684510261260)) (node (node (lf 11289920815357227335731) (lf 9076680881059448520742) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 104576584825608357357961242) (lf 3211591) (lf 6051225688587089690638))) (node (node (node (lf 110512261243017) (lf 891802890870751252) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515697) (lf 14093533234) (lf 1515697) (lf 1515697)) (lf 1908841) (lf 111055640870945)) (node (node (lf 119857371906203) (lf 1126015363751493652) (lf 119857371906203) (lf 119857371906203)) (node (lf 114912724082885) (lf 137454926381166) (lf 114912724082885) (lf 114912724082885)) (lf 1117027413064843444) (lf 945830694041829384)) (node (node (lf 8560118009301034107016) (lf 1098968476816850980) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 64327135043605) (lf 3178765) (lf 945832893065019404)) (node (node (lf 12416639143) (lf 108856349179946) (lf 12416639143) (lf 12416639143)) (lf 8191345281055680184474) (lf 3318163) (lf 7231871352502177021966))) (node (node (node (lf 113810124972175) (lf 1125991174495322132) (lf 113810124972175) (lf 113810124972175)) (node (lf 179225630408775) (lf 1108019656671526962) (lf 179225630408775) (lf 179225630408775)) (lf 8255266891) (lf 7231763262812585050120)) (node (node (lf 270367) (lf 747682203357724698) (lf 270367) (lf 270367)) (lf 114912858300615) (lf 136905775456473) (lf 7748542312855034740744)) (node (node (lf 25841409253391) (lf 9224281854147646013476) (lf 25841409253391) (lf 25841409253391)) (lf 14564384979) (lf 3178789) (lf 9002902897670079692812)) (node (node (lf 12416524441) (lf 1126007667169984554) (lf 12416524441) (lf 12416524441)) (lf 14832738461) (lf 3211631) (lf 909805195020877838))) (node (node (node (lf 7674566190327676371080) (lf 127550328553492) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 57729259970569) (lf 111063962566726) (lf 57729259970569) (lf 57729259970569)) (lf 9372026984762366017710) (lf 1071931485487005704)) (node (node (lf 1026919682631073957) (lf 1044919782925025306) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8191291231262545068174) (lf 1144052860663447770) (lf 8559928838321111941132)) (node (node (lf 7583703057) (lf 11140415526) (lf 7583703057) (lf 7583703057)) (lf 5973385241) (lf 3326251) (lf 9224479999337111142412)) (node (node (lf 4094074909) (lf 1071984262045827114) (lf 4094074909) (lf 4094074909)) (lf 106390194915959185433296928) (lf 3309947) (lf 8560199055398266290190)))) (node (node (node (node (lf 107763146522760) (lf 84665750994964) (lf 107763146522760) (lf 107763146522760)) (node (lf 17114325175) (lf 1071965570347876402) (lf 17114325175) (lf 17114325175)) (lf 15369543845) (lf 9298276000423524368428)) (node (node (lf 10330573028833030774804) (lf 1126008766681628692) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 120410416455883) (lf 9224471026222716846154) (lf 120410416455883) (lf 120410416455883)) (lf 7718199347) (lf 882780298319052808)) (node (node (lf 89464347826477860678582280) (lf 9224480007033692536858) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 6107619411) (lf 2105585) (lf 693631311784656908)) (node (node (lf 64324987412517) (lf 8781559997477323096102) (lf 64324987412517) (lf 64324987412517)) (lf 138003542139083) (lf 3342663) (lf 8781343811501069385742))) (node (node (node (lf 1207006484530167821) (lf 1071946878649925652) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 178125984563269) (lf 1126015363751493682) (lf 178125984563269) (lf 178125984563269)) (lf 1621361843598065704) (lf 1108000964973576225)) (node (node (lf 103914386186381) (lf 15972810772) (lf 103914386186381) (lf 103914386186381)) (node (lf 121509793849485) (lf 9224480053213180903534) (lf 121509793849485) (lf 121509793849485)) (lf 13798732086666477846582) (lf 1098953083654127624)) (node (node (lf 1342130966965370923) (lf 945846087204618276) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 134704738771155) (lf 3244303) (lf 891789696731332620)) (node (node (lf 1107989974287311014) (lf 409642) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6241869901) (lf 3490145) (lf 78068681359374))) (node (node (node (lf 113261375783055) (lf 111055640805396) (lf 113261375783055) (lf 113261375783055)) (node (lf 127008023109831) (lf 8781541999571487998020) (lf 127008023109831) (lf 127008023109831)) (lf 16040943819) (lf 9224011622776840503304)) (node (node (lf 1319071) (lf 8781397861293667696666) (lf 1319071) (lf 1319071)) (lf 131405666967695) (lf 9445854497302006923448) (lf 9076707886164538376200)) (node (node (lf 61026049777679) (lf 9224317882944665042980) (lf 61026049777679) (lf 61026049777679)) (lf 122609976631495) (lf 3309861) (lf 8560235083095773691916)) (node (node (lf 32439015923739) (lf 1126008766681628714) (lf 32439015923739) (lf 32439015923739)) (lf 6376054863) (lf 3342703) (lf 1071934784022134798))) (node (node (node (lf 679957) (lf 135247849472020) (lf 679957) (lf 679957)) (node (lf 128107132035271) (lf 8781695123058330501190) (lf 128107132035271) (lf 128107132035271)) (lf 9372022478413690945710) (lf 693629112761401352)) (node (node (lf 161631833489447) (lf 1107970178647736346) (lf 161631833489447) (lf 161631833489447)) (lf 7583965201) (lf 1153060609606975676) (lf 9224011624975863758860)) (node (node (lf 16174686383) (lf 882796790993535014) (lf 16174686383) (lf 16174686383)) (lf 16711885015) (lf 3391803) (lf 78068144308238)) (node (node (lf 16980091067) (lf 1108016358136594474) (lf 16980091067) (lf 16980091067)) (lf 1810649) (lf 3506559) (lf 9076707889463073259534)))) (node (node (node (node (lf 10268844169) (lf 945840589646282772) (lf 10268844169) (lf 10268844169)) (node (lf 96718788214909369626001440) (lf 945866977925742642) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 15638257831) (lf 909805198712061966)) (node (node (lf 972878685320454280) (lf 1071967769371164692) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 119860593524939) (lf 135254024044626) (lf 119860593524939) (lf 119860593524939)) (lf 66528305913909) (lf 1044909887320309768)) (node (node (lf 97318121824393) (lf 8781397866791225835556) (lf 97318121824393) (lf 97318121824393)) (lf 14363033811) (lf 3350935) (lf 90169349013516)) (node (node (lf 134702591025317) (lf 115459861659686) (lf 134702591025317) (lf 134702591025317)) (lf 122610245066907) (lf 3293515) (lf 7453223274187839537166))) (node (node (node (lf 13758734477) (lf 891803990382395412) (lf 13758734477) (lf 13758734477)) (node (lf 13758963909) (lf 1126027458379579442) (lf 13758963909) (lf 13758963909)) (lf 9150666052579048063176) (lf 630578717978099720)) (node (node (lf 990895282853224588) (lf 1108016358136594452) (lf 990895282853224588) (lf 990895282853224588)) (lf 990904631520952460) (lf 140204310192311) (lf 8560172030501967134728)) (node (node (lf 24741897609229) (lf 1125990074983792676) (lf 24741897609229) (lf 24741897609229)) (lf 134704738771141) (lf 3490065) (lf 9395650572)) (node (node (lf 8120639513) (lf 137447141163050) (lf 8120639513) (lf 8120639513)) (lf 14832853205) (lf 3195235) (lf 945833992576647182))) (node (node (node (lf 9346855575561) (lf 130849266024468) (lf 9346855575561) (lf 9346855575561)) (node (lf 126458200178887) (lf 9003056050843736145988) (lf 126458200178887) (lf 126458200178887)) (lf 62129856929871) (lf 74769609424904)) (node (node (lf 1351717) (lf 882790193923702810) (lf 1351717) (lf 1351717)) (lf 131406606491851) (lf 69827243696219) (lf 8781695088973470040072)) (node (node (lf 105015105872015) (lf 9224416962136467374116) (lf 105015105872015) (lf 105015105872015)) (lf 14430134471) (lf 3227943) (lf 9076743917160580661260)) (node (node (lf 94905178124558541550665754) (lf 1071967769371164714) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14967070927) (lf 3178869) (lf 7748515294555805351950))) (node (node (node (lf 3557007381) (lf 945863679390810132) (lf 3557007381) (lf 3557007381)) (node (lf 128106595147913) (lf 115462277578826) (lf 128106595147913) (lf 128106595147913)) (lf 1153054011731804368) (lf 9224065665972369047560)) (node (node (lf 1035927981531660455) (lf 8560181047596826542106) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 14027448465) (lf 69827243729007) (lf 76968632680460)) (node (node (lf 16174686377) (lf 1071947978161668134) (lf 16174686377) (lf 16174686377)) (lf 14564368537) (lf 3522881) (lf 909805195020632078)) (node (node (lf 16980091053) (lf 909834881834975282) (lf 16980091053) (lf 16980091053)) (lf 9445732885817342951584) (lf 7822194189957278826520) (lf 127552879132686)))) (node (node (node (node (lf 13490135177) (lf 1125984577425457172) (lf 13490135177) (lf 13490135177)) (node (lf 1564833) (lf 1098989367538040882) (lf 1564833) (lf 1564833)) (lf 16577781959) (lf 115459526115348)) (node (node (lf 3959676955) (lf 14093533204) (lf 3959676955) (lf 3959676955)) (node (lf 1679437) (lf 9224471030620763357266) (lf 1679437) (lf 1679437)) (lf 136905641205973) (lf 1107960283043020808)) (node (node (lf 128104447402121) (lf 909817289648717860) (lf 128104447402121) (lf 128104447402121)) (lf 64327135158341) (lf 3178761) (lf 91268860657676)) (node (node (lf 134152768102564) (lf 137450094542886) (lf 134152768102564) (lf 134152768102564)) (lf 120410684874907) (lf 3391829) (lf 9002749776382260445198))) (node (node (node (lf 1215997190170869775) (lf 11140382740) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 15369674949) (lf 16778215474) (lf 15369674949) (lf 15369674949)) (lf 1925227) (lf 9076428662987640897544)) (node (node (lf 122606218076303) (lf 6125057707475405668378) (lf 122606218076303) (lf 122606218076303)) (lf 61028197556295) (lf 2039929) (lf 7453376393276635529224)) (node (node (lf 103365905588364) (lf 8560199067492894195748) (lf 103365905588364) (lf 103365905588364)) (lf 65426781003847) (lf 3522845) (lf 1125976880844259340)) (node (node (lf 16711622839) (lf 13153894442) (lf 16711622839) (lf 16711622839)) (lf 14832804045) (lf 3342691) (lf 1098956382188945422))) (node (node (node (lf 114908697059469) (lf 107756703334420) (lf 114908697059469) (lf 114908697059469)) (node (lf 57729259987013) (lf 137452107808836) (lf 57729259987013) (lf 57729259987013)) (lf 132507192090799) (lf 909801896485748744)) (node (node (lf 160532187676709) (lf 1125984577425588250) (lf 160532187676709) (lf 160532187676709)) (lf 122609439662223) (lf 114248139087094465260372026) (lf 639588116256112652)) (node (node (lf 1071953480082833550) (lf 91262820892710) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 9076798002144061571270) (lf 3162411) (lf 130851279847436)) (node (node (lf 137451571470490) (lf 1044950569250865194) (lf 137451571470490) (lf 137451571470490)) (lf 17114587351) (lf 3277175) (lf 9076680867865308987406))) (node (node (node (lf 46732801155093) (lf 1107993268392067092) (lf 46732801155093) (lf 46732801155093)) (node (lf 8560262142083443769540) (lf 9003056054142271029322) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8255348851) (lf 9002749773083725561864)) (node (node (lf 1384489) (lf 9076843004048964386842) (lf 1384489) (lf 1384489)) (lf 16174948553) (lf 9445881521099733975230) (lf 909804095509004300)) (node (node (lf 7717953587) (lf 8560172046994641551398) (lf 7717953587) (lf 7717953587)) (lf 9150562459341049888920) (lf 3227973) (lf 1071934784021889038)) (node (node (lf 4228341791) (lf 1071964470836232242) (lf 4228341791) (lf 4228341791)) (lf 1925349) (lf 8043564134837543878696) (lf 135249460641806))))) (node (node (node (node (node (lf 1351821) (lf 9224470993237368012814) (lf 1351821) (lf 1351821)) (node (lf 17114325179) (lf 945864778902454322) (lf 17114325179) (lf 17114325179)) (lf 15638241445) (lf 9297969755648862617644)) (node (node (lf 14362787992) (lf 13288128532) (lf 14362787992) (lf 14362787992)) (node (lf 1486246156383649867) (lf 9003083075740035301450) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 7986896947) (lf 8781397851398063046664)) (node (node (lf 31338833174537) (lf 9076870025646728658970) (lf 31338833174537) (lf 31338833174537)) (lf 5839167571) (lf 2105599) (lf 1098955282677137420)) (node (node (lf 1482805) (lf 108862791794726) (lf 1482805) (lf 1482805)) (lf 121510733439179) (lf 3227975) (lf 6125012664882062114830))) (node (node (node (lf 900812294652559497) (lf 945846087204503572) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 9445588753034933305504) (lf 1071972167417741362) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 66527500509225) (lf 111059332055090)) (node (node (lf 119859250954395) (lf 15570108436) (lf 119859250954395) (lf 119859250954395)) (node (lf 114912724082829) (lf 135256305746036) (lf 114912724082829) (lf 114912724082829)) (lf 1135041811574325428) (lf 1044909887320375304)) (node (node (lf 32438747504683) (lf 1107975676205809700) (lf 32438747504683) (lf 32438747504683)) (lf 102762089264516544363790356) (lf 3293453) (lf 1098955282677317644)) (node (node (lf 135802102669479) (lf 111055640870954) (lf 135802102669479) (lf 135802102669479)) (lf 9224371956933029675162) (lf 3375457) (lf 7453232281387094294542))) (node (node (node (lf 113811198828687) (lf 3355787284) (lf 113811198828687) (lf 113811198828687)) (node (lf 179226167279687) (lf 1126034055449444402) (lf 179226167279687) (lf 179226167279687)) (lf 8255266859) (lf 7453124191697502322696)) (node (node (lf 270365) (lf 747682203894595610) (lf 270365) (lf 270365)) (lf 131405666967755) (lf 136905641238745) (lf 8560199052099731406856)) (node (node (lf 61026049810471) (lf 8560235096289913225252) (lf 61026049810471) (lf 61026049810471)) (lf 135804250415303) (lf 3195173) (lf 9076689873965052117004)) (node (node (lf 16711622825) (lf 909835981346619434) (lf 16711622825) (lf 16711622825)) (lf 16980353181) (lf 3244399) (lf 945833992576712718))) (node (node (node (lf 7674638256168252833928) (lf 409620) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 114912455614661) (lf 9224281872839343685702) (lf 114912455614661) (lf 114912455614661)) (lf 8855513644349823500462) (lf 1098953083653881864)) (node (node (lf 1368103) (lf 10335174682) (lf 1368103) (lf 1368103)) (lf 8781650092566125297806) (lf 1135045110511911098) (lf 78074720927756)) (node (node (lf 11879702701) (lf 1071947978161602598) (lf 11879702701) (lf 11879702701)) (lf 8120901657) (lf 3277107) (lf 693632409685622798)) (node (node (lf 12685107381) (lf 15972810794) (lf 12685107381) (lf 12685107381)) (lf 1827037) (lf 3342715) (lf 111060204470286)))) (node (node (node (node (lf 1122313) (lf 882790193923571732) (lf 1122313) (lf 1122313)) (node (lf 12819226783) (lf 1098987168514752562) (lf 12819226783) (lf 12819226783)) (lf 16040927463) (lf 76969169657868)) (node (node (lf 12416393353) (lf 945866977925742612) (lf 12416393353) (lf 12416393353)) (node (lf 129207314784459) (lf 9224480033421971603530) (lf 129207314784459) (lf 129207314784459)) (lf 2007157) (lf 891787497708011528)) (node (node (lf 97318121824421) (lf 747687700915863588) (lf 97318121824421) (lf 97318121824421)) (lf 12470512453668972429395) (lf 3219847) (lf 9224065668171392303116)) (node (node (lf 64324987412501) (lf 9002920926362240368678) (lf 64324987412501) (lf 64324987412501)) (lf 121510733373595) (lf 3162443) (lf 9076491716680959082510))) (node (node (node (lf 10537279629) (lf 91262283989012) (lf 10537279629) (lf 10537279629)) (node (lf 178126521434181) (lf 15570108466) (lf 178126521434181) (lf 178126521434181)) (lf 136904835915977) (lf 1108000965712068690)) (node (node (lf 121506572230797) (lf 16375513108) (lf 121506572230797) (lf 121506572230797)) (node (lf 990906280989769924) (lf 9224480056511715786868) (lf 990906280989769924) (lf 990906280989769924)) (lf 13798705064518622036022) (lf 1107960283043086344)) (node (node (lf 1417261) (lf 11006263332) (lf 1417261) (lf 1417261)) (lf 121510330785989) (lf 3293455) (lf 909804095509250060)) (node (node (lf 3825655849) (lf 130849266090026) (lf 3825655849) (lf 3825655849)) (lf 6241869853) (lf 3514795) (lf 882783596853936142))) (node (node (node (lf 927837191354318991) (lf 115454224187412) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 117661570236615) (lf 111063828348996) (lf 117661570236615) (lf 117661570236615)) (lf 16846250187) (lf 693629111150739464)) (node (node (lf 1319069) (lf 9076545766473557393434) (lf 1319069) (lf 1319069)) (lf 122609439695047) (lf 9445854496202495295672) (lf 115457848393736)) (node (node (lf 97318524477583) (lf 8781695104366632828964) (lf 97318524477583) (lf 97318524477583)) (lf 135804653068499) (lf 3326245) (lf 115458116829196)) (node (node (lf 67623924949035) (lf 945866977925742634) (lf 67623924949035) (lf 67623924949035)) (lf 8523604047) (lf 3457393) (lf 1098956382189010958))) (node (node (node (lf 417819) (lf 137447141163028) (lf 417819) (lf 417819)) (node (lf 114912455614601) (lf 130855172161606) (lf 114912455614601) (lf 114912455614601)) (lf 1974385) (lf 7305604282303086018568)) (node (node (lf 161631833538599) (lf 1125984577425653786) (lf 161631833538599) (lf 161631833538599)) (lf 14027448525) (lf 1153060609606779068) (lf 693631310173995020)) (node (node (lf 11879686313) (lf 891803990382493734) (lf 11879686313) (lf 11879686313)) (lf 14564384921) (lf 3350935) (lf 78068681179150)) (node (node (lf 12685058205) (lf 1126034055449444394) (lf 12685058205) (lf 12685058205)) (lf 1810641) (lf 7600977371862391160848) (lf 9224281842053018107918)))) (node (node (node (node (lf 11342585993) (lf 1044919782924828692) (lf 11342585993) (lf 11342585993)) (node (lf 1564861) (lf 1044946171204288562) (lf 1564861) (lf 1564861)) (lf 16577847527) (lf 88521021014036)) (node (node (lf 1269787) (lf 1107996566926999572) (lf 1269787) (lf 1269787)) (node (lf 128656686547147) (lf 137453047332946) (lf 128656686547147) (lf 128656686547147)) (lf 68727329169461) (lf 9127149576)) (node (node (lf 128104984289447) (lf 9076545771971115532324) (lf 128104984289447) (lf 128104984289447)) (lf 14631469267) (lf 3482023) (lf 9002749775282748817420)) (node (node (lf 134702859460773) (lf 8781695105466144456742) (lf 134702859460773) (lf 134702859460773)) (lf 138003676356811) (lf 3342667) (lf 7748371179367729233934))) (node (node (node (lf 918828892453732493) (lf 909818389160312852) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 125908377247941) (lf 15972810802) (lf 125908377247941) (lf 125908377247941)) (lf 9150666052579048063144) (lf 7305541231908302716936)) (node (node (lf 1302559) (lf 1126030756914511892) (lf 1302559) (lf 1302559)) (lf 990906280989720716) (lf 1144050661371723990) (lf 107761266884616)) (node (node (lf 33538124898317) (lf 8560172045895129923620) (lf 33538124898317) (lf 33538124898317)) (lf 990910679573217476) (lf 3473689) (lf 1071933684510507020)) (node (node (lf 12416639157) (lf 891820483057057834) (lf 12416639157) (lf 12416639157)) (lf 14832853197) (lf 3228003) (lf 1044913185855193102))) (node (node (node (lf 82209907429036952849072140) (lf 134148203560980) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1646665) (lf 9076843027138708570180) (lf 1646665) (lf 1646665)) (lf 13503521126143666798638) (lf 74770146295816)) (node (node (lf 29140078370853) (lf 10335109146) (lf 29140078370853) (lf 29140078370853)) (lf 122609439694991) (lf 69827243696187) (lf 130851011411976)) (node (node (lf 131404458746023) (lf 9003083054849314373668) (lf 131404458746023) (lf 131404458746023)) (lf 16577650899) (lf 3309863) (lf 9224317869750525509644)) (node (node (lf 138001394393243) (lf 1098989367538040874) (lf 138001394393243) (lf 138001394393243)) (lf 17114587355) (lf 3277173) (lf 8560172033800502018062))) (node (node (node (lf 5704687637) (lf 1044942872669356052) (lf 5704687637) (lf 5704687637)) (node (lf 128107132035269) (lf 9224317903835385970762) (lf 128107132035269) (lf 128107132035269)) (lf 1153054011731607728) (lf 738665108498317320)) (node (node (lf 126455515512999) (lf 8781541976481743814682) (lf 126455515512999) (lf 126455515512999)) (lf 14027432137) (lf 115457138711704186097745982) (lf 76969169551372)) (node (node (lf 16174686353) (lf 1098969576328544294) (lf 16174686353) (lf 16174686353)) (lf 16711885001) (lf 3547567) (lf 945833992576466958)) (node (node (lf 16980091037) (lf 945863679390810162) (lf 16980091037) (lf 16980091037)) (lf 942187) (lf 6641602571436743295004) (lf 8781695092272004923406)))) (node (node (node (node (lf 13490266249) (lf 747687700647411732) (lf 13490266249) (lf 13490266249)) (node (lf 1548473) (lf 1107996566926999602) (lf 1548473) (lf 1548473)) (lf 16577781927) (lf 270356)) (node (node (lf 6107160603) (lf 1071972167417741332) (lf 6107160603) (lf 6107160603)) (node (lf 44535388921925) (lf 9224480037820018114642) (lf 44535388921925) (lf 44535388921925)) (lf 136905641074869) (lf 882780298319118344)) (node (node (lf 128105521160357) (lf 1044925280483098660) (lf 128105521160357) (lf 128105521160357)) (lf 46734814781461) (lf 3211529) (lf 9002758782482003574796)) (node (node (lf 134153036538020) (lf 9224443984833743274022) (lf 134153036538020) (lf 134153036538020)) (lf 138003407855771) (lf 3539285) (lf 9076536752677232869390))) (node (node (node (lf 1216014782356914191) (lf 1071947978161569812) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1026937276964864197) (lf 1099009158747635762) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 8255299691) (lf 639585915219591176)) (node (node (lf 12819095695) (lf 7305649328194964455450) (lf 12819095695) (lf 12819095695)) (lf 43435743043599) (lf 66528440393833) (lf 7748524298456525225992)) (node (node (lf 103365704188044) (lf 111061680865316) (lf 103365704188044) (lf 103365704188044)) (lf 12618104422856315822162) (lf 3408159) (lf 107761535320076)) (node (node (lf 12416622761) (lf 1071964470836232234) (lf 12416622761) (lf 12416622761)) (lf 16980353237) (lf 3178857) (lf 1125977980355821582))) (node (node (node (lf 97316511015049) (lf 108856349179924) (lf 97316511015049) (lf 97316511015049)) (node (lf 40136939708425) (lf 9003083072441500418116) (lf 40136939708425) (lf 40136939708425)) (lf 132507191861423) (lf 945830694041583624)) (node (node (lf 12148088997) (lf 882790193923768346) (lf 12148088997) (lf 12148088997)) (lf 131405532684431) (lf 139105067163867) (lf 7231763265011608305676)) (node (node (lf 1071961176731410574) (lf 882796790993469478) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 5973401685) (lf 3195179) (lf 137448349712396)) (node (node (lf 137451705688218) (lf 14093533226) (lf 137451705688218) (lf 137451705688218)) (lf 14967038111) (lf 3187075) (lf 9224254820455253835790))) (node (node (node (lf 46732801187861) (lf 1126007667169984532) (lf 46732801187861) (lf 46732801187861)) (node (lf 7969930299079227113608) (lf 9076843030437243453514) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7852679251) (lf 9076536749378697986056)) (node (node (lf 26940786663461) (lf 9224416956638909235226) (lf 26940786663461) (lf 26940786663461)) (lf 14027399313) (lf 9445881521099197104318) (lf 945832893064839180)) (node (node (lf 3959873587) (lf 107763280150566) (lf 3959873587) (lf 3959873587)) (lf 1794139) (lf 3293509) (lf 1098956382188765198)) (node (node (lf 4228309023) (lf 1098986069003108402) (lf 4228309023) (lf 4228309023)) (lf 1925351) (lf 7600842279266732589100) (lf 137448483930126))))))
set_option maxRecDepth 524288 in
private def p19561 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf457645a38896168a08bc11701ed2ebe05280cf015e0fd25d6c073175701b442e4ba9880610025d3c52f0ac52e962948580974714540944ba184ce09425cfc10301b12e7659e8b989737052c0944b8f88262e3a5ccc2bd04911506039806d106108562a08214972f0dfc1454b95828a03ba5c9c073172301b437b4b8f84d6094a5c6cb3d048d2e2e202840097132b5c1434b87958605145c2cac702512be612e8246861308c418482888a07051409440c98a06032256ec263048d28ae039866f80da21a22f6c2650cdd17a625f849a878f0afc56e828683b302ec02441d783ae076411341f7878e07dc28d41518836054408780f68bc3015401545df830e12922e4c2f30b9113de27b82508baf01cc2eac06d104517260ba85ac8b83042c06c45bf81fa03da2ddc15901ed16be07d80f9028203f409485ab95f203622d2cae7050d15de28a80d90adf04a428cc0fd028203da257c4bf0b6a176425745038a3217b227bc2b9050d0f960c380dc870b0afc12440c788e2173c1f240c5818a0e12055c0c70155032628184f680af032c02b408d81920232238c50508e114f62bb853c8a8316bc2a045698ade15a2294c56f0a51148e2b785228a4f169429345218b4a14822b6c5e90ad9169e2e485d68b3b17842e0451f8bc2147a2b9c5df0ba914362ef85be87f316ec1fc43e58b560f92285c5a707c908562b982148a1313d421f84588173031405c405981960162283c43f145511ce0f485b081a71414239406781a6019a032c0d300c9018e06980628167033c05940b1819e02c223bc50d08ed11d6286847481a31124144409581a20252278c50909e1133e28584ce8a03141c28044cd8a161332265c50b0995030e06680c289ff141c27f44fd8a0e13f2277c50909dd13b628484ec89d714242754575842a0f942ce8574970702ec0254adf88320b7c12a4a9f888a111c4e94a2b888627a22e3c5c7145629242468a9e945712242458a2a9577111419e838115bd171e2428487090628b20b0c3f91576171a0aec15d043605825c0c441050d2dfe1228b7d9596151a5bcc46b01b116ce2d983f88a27144c145837f16f20c625bdc44115d517961bf8aea8b2b13742f2859496f30cec5674b7786fe0c625bac01700912b6e56d828a96e709745b8cb3504892dbe599822c96db02ec05445318ade14c258bcb1701dd14be2d2852e96d712fc2574b69821203b25b3c39d0535162612484af0b1217762e485dc96cb09245b1cacb0abd2d8600d80868a8b0374235c3f908d615125afc43f090613d42f14b5d956a15ea5adc48309ea13725acc579046116162f0858504912b1622283830515178e26e8ac50bc5176e21f84f50bb6171c22c4b5788862b225aac5610491179e05d80888acb159426e856f0bcd16e62dc83f896a7111c0e9848315912d4657b80ec969f02ec02845c58bc217125a6cb0101dd2d2e57b80ee8b7b16f41fc45b58b6a0fe25a4c33b04912ce612e822c959b03ac2418af687e70fe45668244816b0fcc1f681ef0169172e57185ca8a870bdc1db83f48a37033c05a438581720e1428d85428ba32ce411745358ba216bc29a4b4788062d1620884009687104c14145a388121002299c1d30255145e28b85328a37146c2d145d98bc217625a0c40b09452cfe1188b2f965e036a59ecacd07f12bb61fc8aed050d2cee1168b39965e03622e7c5170b9d156e28d855a966f091c59ac22f16672b542c1447382ca0bb42394abf957e04aa598cb0b01d92cbe2a6857f8b4a15fa29cc51b0a712cb6116857987f215e4235c5df0b6511a623583ff08d12cae20b84629653106412a4b2781760292574c2a315d114762ef851c964b0d5412a4b238322037255ec0cf03d6080c11343a5862a0e922d8c167027911e628682fd08f116b628684788b530fe455e812885cb0bc417283f4851b0a3415942e584d20b922cec51b0b610c9e1d583c906be0c141f283270b5217a42ce45198a3216b41f2457187d20b922b5c2150ad617a42b84b2183a2268a58fc44910a52b96572812a8a5714ac2f085908bcb16942f2455387f2154c0754b1d808614b42c34b1b956a164258cc41708012c5e02185550a5b176c2964b1589f2105c25d4b13889610024a7c4190826253a2f5c5db0bc5168620584008b1717ac2d045618b4a162a288c5110ac12c460a2812c961f03ac586c0db16172bc42a845158a2a1592584c44905162c1e572812c960b2b6c1224b0381de156628a85589603156412485150b192bfe2f0852a95fb0d540444aeb95d60fe22c9c5db0b25153e28a854e95f7037457ccaf10ab92ac62218ab08b3716942cd45998b92166257bc3f90aa7154c2f085b495eb05340774af384ba0912578c5df0a8914962ef852495df144c1444aed9576164a2b3c5c90acd2bae2dd8ad195c60a2a2dbc5b715a12ba61448ae795ae08b2572c56315c716942ca45138b2a0fe428985ba8a1f051c2878ab295c30af456fc28b15bb092456dcacb0b212b66144823115af163c56ac5df0af12b4e0d080ee8a1f157c287855301d52b4623d83f8959f0fe41248acd8b6a2b2e2f085848ac315840954ac987f22af40964ac78bb61582562c511158716dc1fc4ac186aa0c62558cab1157f0fe455ec5611577176c2db4ab981de2ade2af8ab58bc2154a559c147088604b2558c1470259) (ReplayFast.packedGroup 6 0x17a623d85e880af059402b447188962c62176c2ed08e1334e2088cd4824710446694121824608940904b2b88962caa62fc16718bd046e208811a97b3113c5ec4c73880e31ca143c449050d33be2108254827f104c09f4cc184263302259c42104a50c061b684b282ef0c040bb4ced84ca08ba675c1f519d30efc2774ce78816065c072453581b606340c5877e80af0bb402b853508e112c624184b099cb107c0d580fa8fc31f843fb82bd0fc9338e1eb84fe8a8b04d42a245a9888616a2670c40f1715142621f850899bf2ad40bf80ee99bb0d5c18c4cdb86a60c6266cc2d9196d17362e6845888e3059423840c782ca0bb406344b189ea12c230bc06b0c2d335e199831699ab100c260843499a7100c260843699a30b040a58ba281670eec0594ccf826a0362141ccc505052e3612e8b8c999b0dd404a4ccb8296110c22b4cc9965231ec5fd4cc78356321a295c2c1029a14aa662c25305e20952288c3f70a212cd659a824299870a64177829a855f00dc1db82ae99830f8c27e4cbf88860fe265ec39d06312d0e1f483eb04aa2d0c1274cbb889e13c2635c2ef034e0c64635831699730d141894cb7889a0a6a65ac411171532ce0898438996310fc2a94b2b89f22caa618c10318622e7a585cb0b01b12cee12f8103167532be26084a295cb03442248ae4995b100c260843a99572b54578822f00fa036a0dfc1bf036e03e22e1c265097e08bc2e1842c99532db405183bb0a3504fe13a8250827704ec110813e95e70b0c5794ca786d60d72652c0c306a20f6418c4ca386e20da41294be787ce0fbc17345c38afe170a2d6c2d3052d11a612a846708d2112c25a447988f22f9c2d645bb883616ea650c44d05b20a5a64fc1a901f5018e0a88062993b0bcc23a4c39808214b461c42838506094a649cc93141b283416082c31409283650d82bf1419326e1dc84ee99330bd40334c9781be03da232c41b08c9325627784a699271f343e182bd0f89324620a8113037a03e2647c463191b11b40b685ac98f70f4c63d4c8b854608b25c4c2a3171208c21e2c3c50a353226132822c990f106c0ac80fa93f3282412f89f8990b0d6c04342b58226105407c42b1856a0fbc1584c8384be08b20e2c1c5010531be637842c99030e6c18c4c7f862a306418c4c7d823a03da63dc36b0a8531e6160828a98ef0aa413482268a570a2c295804298eb0c941174c738226105421d4c1f883a307a638c1db01452efe5df855098df15842e14c6d88420942635c36918d30f6c11345c9882e13e425b446588ca11b42e480f698cf2b2c28f8ab5048e004c076833b011606840434bd987360a62259c4b317b131961b684cc98c7112c2078ba898c30d5c18a44b587ba083425a84fc83930dec0e4809482ef05dc0334c5f88ba11da5edc40701c92f1e1cd8316834f0edc1de83168237046c0d380f88c47188c5ed4baf8c462eba55ec623178d075e31181d68a87188c2a143f58c462af2172c62305c9089e31183f483bf188c11341dd839e074c406419f83ba085c0ef419d833e087c0ce4b6396c6091262ec29d18b70ae414b416182c21162288c51101b92cbe597822e98b30b4c14d4c5785660abe00482ae8a770e7c05245178a2e14ea62ac38115dd314e08480ea98a30ae45754c4f83a604b2626c1cf1591312e24183f8989311ac06d4c4785462bb2284c50909060582622caf715e9310e297854c8c570e7414c46238c4601ac3154c418ae616ca61fc1cf02592c1e5838286987b04140754c3b8322036a61cc58704892c8e09a8b22986f11ec1fc4c3595aa15725d1c449174530ce08280d918632c2c0754ba397460a1a617c25d07e512ae25f84aa985b0e745604c2b888604a2614c561048915962b2812c96d711ec5b54c27829a03aa612c14701d516ae2d5812a984700640334c21814600bc0244ad18af208ba2eecad10ac512b623e84bf09ea12b42ee85b8983f0d6c12a4c1d88922bb260dc5b50b3a10b2582c2bd08822c1414345a9828e16a25bcc13516f12dbe12e8b6e96672ccc1224b6f96de09121d2c3ed07d20dd41b783a498330ed41d4413d83e604f260bc16d08ed10a625f8428982b095c21c4c1380a2012c608c16b00cd303e19e824897af0c6c5eb4c0d80d621ea04dc09b0059302e0d180ec98130cec603c31b0629301619d831b0625300e1cf831898030884112819a97ff01a441d4bfd873e2b025fdc41904a11d4e37f83250ea52fe6441806b140d2fde035889a893312fc24c4bf585f216b25f9c07317e301b442f417182e211da5f7c06b10e92f9620a8be497db020c1b7835c97d70afc143467184be19c25f4c33d048d2f9e179825097cb044c07b4be38b260a225d1cba30b2d2f861bf8ac08b9b14542e64bdf86fe0c6419d8b9897b70d54592825305e22f6a5eec31b062d2f6e129831904e22f1a278c4e909ca07b42784bd9837a132a5ebc37f062d2f5603586fe8a2314442a44bd386a20c625e8cac307f2164c2bf8289179f0dfc18b8bcd863608c2062c3cb01892f2e1cf831689ef095c27b4bc986760c625bbc33b16ed2f1e1c4839307e92f161b583149787139c27882170a012f061978316977f2bc45cf4bbd86660c52184cac307f2164c2bf83089777046c07b4bb984ae09425dac41517692ede1fc82bf16a92ed608d81a501f12ece05680a29763)) (q (ReplayFast.packedGroup 6 0x185a30ec239062d0336066807300d618722b2c33318c114ee24185648447052c284421d889204a2067cab71729033606680cf0446087429d8c709737110c5cd45dd8bba04a26f4c1451865379e0d5835c9bcb0514075461780de185a6f1c25d166d340e1518ad898cb13346328d0282d303e40b480fa9bc304540a780f689db13b464d8dd509dd0dbe1b783750629377e0b980668503105407d427d85e2092c13e8005050137761b483bf044d082e10580869bb70bec15b4dd987de146a6ebc357180537561988316975f06dc5d74dd382ae327a6e8c1ab01f1344e209840098d30ed41eb8226961f040c587445f9a2631a2179c2f308be305a6e7c3b7075132ae28e81031956004a6e6c20902da077a62fc113080e039462f8be49b970d2404a8082962b17242388b15037a10142674c6b87fe31ac14c4c6986d231a2694c44b1a5137261da836907a6089a6e3c2a305110dee264837b010e021410581ac9b8b0f5c18c4dc380d620ba6e0c9bf029a257a6dfc145029a26ba581c147160634c26b4c2d31aa5141620e8952818f14140634a779ad229da6bbcd931aed2f662278bd8895711ec2554caf880632ba299c4470a652a762468a9c989f111c6274271882609c2685c44d1a1533fe2098cfe99fb107467e4dbd80860dfc0e580b7015111e60ba84789b772d746764db985fa05c26dbc2fd06d609fa6dac415089e2ea208ec415023a03e2237c2d304a9115e22b846e9b67068c5ca454588861512237cacb156a091423780ea9a73113c69c4d53889e354a537c44314dd36be12b84bd0875334e260829519a610ec17c8dae9b6310ec6d7c17508ed36b640184410fdd35d62268b189397111c4e54a67889a11da4e3c9c714ce11244e649c7888e11144e34c158882111452145d1820a1742559cab30d61159627a85648a03112422089ae88df03f460a42138426140222bc46f08ad2bd60d18af494ef35d44e949e385461c724f0ca7713c610fc4f04a77888e110c54c49cf94ee273c22289e294ef111c2248a76954b111c2218aa49b57276c21f89d4953f369c54f89e895032a046d4c44508822a92540ca85087e2a026d3c44708922a126d2c1d113d1368e0a5812c9b430a8c09a8ae4866f13046cf84a3077e0cda2efc4bd0bbd367e26084a49b3b0ae460f4d9b898212da675c4a519d6128a6ccc9e3091626a2136c26d08ed365e06582271b2b0e3c14a4d93890e122c5564d9185be04fa6c7c9b3090626d26c6c7d308fa1f3a103c2070a010f0e1e182b688d30b7c0ac8469190d362e25384a1038631921c6c44f07190b4622682d09b13095c1274d87889e10026c2c86f090621b245dc487091622ea6c1c847090e21626c0c933090624d26bfc7d109061f4a6bec97b090625e26bdc8ed1af3120c4774d779482120c5214d7588862a026b9c4410b7935c61138abd06620c4a29ec53d0b3d35be16e82cb044d35b62a684f78afe2b8c27b822c9ad711041608aea9ad3110422489e69acf11041fc4d3987420a621cbc48914250e3669c8397071a34ea585c105028e2c2a69cc29b1a720a621a3c34704a5359620288a69ac706f42674adb857e2b6c1c24d61857201426afc8af0806229a6aeca2f080628e26adc2b9169135660828cce96172c2c61e4d55832228e22d7c1ab0b5d1c1e6aa85b28ba70c7c18e87068ab7062c383410d821a156c2e94857831a062c42b4d57963a09126aacad516712a76240848b1539354e1d0829a9aa3062c06d4b3384be2cca548ca2309162a4262dc29d18b609124e2c32d062523ce4e288f3039a280a6a7c9bd088629626a6c0fb037203da641ca37088626b2599cb331905049607b80fb037204924adc4870916256a67dc10b19f5352e12f82448fe71f1c24587f29a93122424687d2967f0c7c0c58b3e9a8f097c63a42e387ce0fbc1714d458886277a646ca6f0886272a595c3fd07f613e46468b2a9a870da419b4d4187aa306269fc257057231b269ec257067612ca02bc057085534ee0658227058a0a5a69cc2cf019534de2208b9c965f09945974d358af233b2597c10b165d343e12e844715a11f9e68787e69a6711145c64d31888616f25d7c20303bd032e15380ca86730ce45d74d2f87f634ba2dfc54f028216fc06d4d2f8682328c18a4d1d9a3234743f44d1988823462696c38315dd31a614d8cc318d107160d281c501f134ae10280fa86730fbc1f883389a5313e42724d278ee601ac3e14d23862a348c18c4d2580d61dd2682cd050efe062c3e7453581b614d468287ce9a470ed419c4d218b0208c207ac1a101e9347e1dc84ea999301ac31f476980d61da2168c2d10536332414b4d1d88861eca68dc35504a5346622487ba9567074c5594d1784be08ba138c2710692094a68ac10301d9344e1da83bd05313446224828a95af08bc56b828a9a1f11243dc4d0d8eea11243b64d0b858e0a9c14b408b8116004a684c3450629341e12f8b369a0b06340c8876e97b30e6c5ec8c6b98d60a6a681c373062934061da822699ff09d41294cfd86b6094a67dc0db092a10b267cc06b0ef133de22287fe99eb1114679c25d15a133c63ff84450fcd2f8e5f1857c99ab073c09542ad80da1dba065c2ad044d031e06580c68a5711042954565888e1592311c4130c45018e001806288d310642344c7784ce31da24cc47b0931) (q (ReplayFast.packedGroup 6 0xb3c311841d068e089a71ec68b1c7701ac32a4e3987fa129271bc3fb09492be617882ff0095147e12e851f15f138d616482968c3b1024199861d047d38ce1a28091010d2e965d282308a372c9c5b681eb0a35072604381c9097138c636484490d2d327e0aa8c9e9c5f0f4c1d44e2d82ae119410680fa9ab7020c1a5809498f32d3c6ad85e68ae30fc42b84bb3888231e20a9c0bb02a6077c0eb8bb282a7054c02d80489c5710741a9856d86320c5412a8cc507aa0ed4651822683ab15b40ea4baf83ce2eba6f1c3d505de089a6cdc377099509b6209843b04da10da6b3c4111b35359615f82449a5b0c5c18a83870686089a62ec39d05560a94154832b044e0f141ef8cbc878b02a405281eb07892d8e5cd82c316c50bd617a8226983711ec25f8c1a98b704d410e4c2b828e30aa614c4451a592dfe0d18b689663098c5bf85c0961b2bcc61e817d16192c7e0c0817d0ae52bce082817b8b6a16cc55a8af102f603b22d2c2a30b492056037807300d62052063c25d0aae158457980c695b3122c6264aaf86ae3202086c10d132f01ac037881891eb01244cb80508ce3327c0d4820f010517b62f6825d0ce117b62f688f482f705ec06d48838206220a546c1051107068c2b9410d80d6357c075810d112514de29b83f8907b04d466a4513891612045464261857e144a086cd5f155e18841ab8c031bc60984086806b107a22e42408882907b378c6af826100d6122c222883c955f378c6af826100d6121c441cb1f107b0fe45e885370546097c33180010e05188603588b08c3f122c2408aae8b9f01ac44345739662036a2a8c31b06320dfc56c45378ac215fc123851f8676301c117449b826a2afa046c10b011910ae03580731105109e22489de879b0af46148d66876301ac039882686cf15842bf824518ba08b2063c5570aa21584290857f0a1a09141238011002608b4117842d08560f341b383b1018d0d862da87071596316a176c14b159109861308d5e811b036c046846a836b01ac039888e811b042c13180db0a8e2b2c28f859d048e09140098011085610b41b081b5011a115417685cf0a6d0c9e035888084c303ac1308dfc81d70e74075831884c301ac714840d1aca20ac035810d1bc6357c58f88af0c3e188438e84810b66144c1308af105720af43bd80db115a2d3c0ac81051079098615f85b307f22bac57885730ac2036c122838504c2109c193849a9c5301ac43c4de380d601cc44e806b0862221a6cecd9d1145071e1ab81c718c110c61aa84309a67310424d4a618916121c530480f80d601bc4074cf586ae0d54445410d880601ac4538d5f19ea0d54035806f103201ac20488791abe01ac2048cf5067604345e580eb00d6221c44988b3091634ca086c31b10f2378c44340eb87fa0e74086403b81d600ec0084cf599ea357e0358073113933d6035806f1c520c5418d83190812123c035806f091620646af8879073a10c44498cf5110d10c621883189c53206460188b288bf0c64086c45f062d034e08680d29c4f085c110815e9c4b16c40b3821702bd388e1ea82e68423084427e4e2180de2d0e03488308beb0dac11345f387ee0f1a29cc53901190b7613f82dd168501fe1aa831280f70f64061407980f217cc03d860280f301fc03c85f49bb3025411381bb07b60222112c02f044a02541f683f10a3608840334225844a087c6ec80669c3f0ff425043bd877a0bdc113428d85de0a3270ec34f0631386e1a68ac107b2021262ac48918a9377e195822697d30af40a38b08956f121459e8be881df03bc55b821c932f0bd46ef482380de01a44114915932e042c48a4e198622129a414c81f021220a270bc6571c2b01b43524e138d3e09743504e11820a194a707c9f90d3e1a8412e86a693f327e4706c26304ca27ca5e2c3711789082e10580c29c1717544964e0980d62072703c073109d38160c886f69aab01c440548a180d6228238ec71d0316355238ec867031a22ba1afc86f031a22e219fc1350e390c16182835f067d380e4fd82a314311c3e701873d039a1c3a701c1d3039e1c32700c0bb014537fe50c8dfd80d6224a6fdc3d5168537d62108cef198a0f541134375810a02241ba8df49bbb02ec0424ad784be0afc56b4dcd907a01ac4b94c45814a07ac0ed46ad88262c9456083550a8609c41ea8d41198a0e2c1134119887e311208ac1150232077a333c6670d5a064432b4667831a062c3334d41862a350418c4dc980e6269a580cb0101d5365e08485c2819b03346ee4d71819a373222fc0cd08bd31ae0668c6a98d303346344d6f819a37225d7c0cd175d34ee0668d969a0303346b84c7b819a35ba1c6c0cd07192f660668bd8819703340654c77819a34ea168c0cd05a12af60668c7a8c47033463b4543819a188a267c0cd1579075e06681d6893b03342a142e5819a0b92113c0cd044d077e06681de886303341fd825507aa331418a8d2f1a01071e1fd81ab01f212e421881c7093a0dcc2674c13854a0a5a05ec0bd18252e261fb8b889bf302ec2f38df7810a37d60dd8094809f08240274df386a20e5418c4df186a6300a6f7c2bd15892c1e2248b069bdb0a8c0684deb83962d7a638c597050d2cd60a685088c53040c06d45f9881e2c4a066c0cd0c5117de09a8510819f033c58845f18bee17c403e85f88c2f0afc59a40cd819a) (ReplayFast.packedGroup 6 0x33b45ae8c529c5b0d542b645bf887e14242df85bc9a87100c689481380d6204a658c31b06fe01fa5f1c1ab023929b61968ce88b930e246ea44f9829a32c20b3c41709f217241b9816684572f8c11543c38532330c1e1430587920c12531c3111a851f863f08a6314f60afc5364a6385860b045314e23857e2c22709c3d31ca9228603988a08beb0f4c2fa49cd80d620824e5c9cb13993836036886c9bef01ac3be4df5857a311a622cc450151378e0f381da901701ac4054ddf80de23722e1c1350b85374e4ec81471511372e09a873481af035c5a84dc191c636c6034886083bb074c0ee819111d5369603488469ac723bc25bc06910dd0f661ec84b71b4a235a25bc1cf039a24121ecc9ad147a074c47342179c460c620b3c4b71ac612ea09cc16702b6085c09c426786aa093c560826707b238fc18a4d2d86aa3252594c09503762bf216dc2db1651094613382c504a133a66968391062d07b60f68ce89b4709dc11f44978592125a6cfcd9f029a052c4b14d9f8f4e051c3d94251852e0ffc1284d6d86a203041ba4d5d870e2f02163c44d052e0a6416383b29a5f0dd41ec8ac098270cac1348d2f047d16b660985ac992b37dc04441c389de133410f81c3192913be71b84ef0941328e0b982fb0062005c0334c5986560eca611cc5918270ffc23744ef83e213ba5e1c33306252c5e1b48e3e85270a4c1a082c51c820ecc18b4293869a0d040fe829307fe2e841a6834103fa0ecc14a429398260ecc14949498e9e04d44a44551952a13d454b453f8812362c1dc8cd689e3099c11f82ef1741081e27882071785078e16881e283fb0aa472641e386a6081a0eac23f05e20a5a0b5cb4f009605ac61140ef98c20d5c2a840b9889205140778b95019e2c5c0f1855703fa2b8c688828707960eb405c80c50a7e01cc0ea461f88420c5430f8318991f0e746354683871e0a6a33cc6830cf2328c085897c8f4b12343d24bf582822b2223cc06910c510ce219847891f301bc47c4b21952e111c4ef43b387220eca479cbf5191d235647988d503a6073c46f48d5964223525fac21109fa119c10d8bf498df21d403589f6937731bc4dd4d5580da355269ec80d19f723e4671c06911392036036807300e22032659c06d10cd328e081867898fb1a2c32181450d0131be03989a291e323c403789fa98d322940358a2c9837051462945c3828e2ae46154577821e04440ef44af826a153c2bb43b7983634f425743a79942336416c83b7169e014406083a682c311040b043db87b6012a132c50d15e209940858cfb0b8509561ac83d504a9315624184450b7930961c883871bbe0c521f5c3eb16fb2df456e4bfb8216098c6378adc97770c6c59b4ba780d61c0a22dc10d0e6910d618a83190822100c5a38d67041a1304196845b18d209ec21a4b6b85862d9422a4b2b8906111c3024af7888e068c0e780ce95c32ef466b833b06fe2b6a56cc4870b650c8e191825b045d2a862228441154114661fd854d0ac6333c28c8c5a8c1b050462d460b854635b46674609821a35721e8c3d10171181e0e080948c0b2bdc5ca46038812101459583f11629125e16b822686870cb41a1831284a709a41a08252892b04246124493974e0102248c4910926182424b860c89271254249860a8923181c30284910c0528fe51f819110d11e9623f8489148d11ae2358d508bbb36c421a44b9897217743d244b99b8205140a5898087670e1c113420d8982359c25c820d19c50b766e5808884670ecc11982dc8d0f06ac044461f876a328c6fa45f18982100c208812308760bf413f43eb8216036a16ec3eb05b90cde2018336895f11ec2574321891e0c822f4c44115c10d9606a868680fb0d9403e44e1883638b2269c44715b101e603c85f0897f111462a44ab9c1a384a05ec3eb0179126620a8cb288ab110c6d1442d890e187a214c41517750a361db828c87c7100c6cf42df85be2fea1e7c1ed09c10ef61db8de287670dc41de42eb882a31f2109c41b1ba508061f18212819311ec5b585e9097e10a424c84ab085a0bac1d9820106c609242d98455079e134c0644e598982100c25081f11b3d395e6988515173539561b682269ca70bec60842b385f600c415947998f321b9c09a87b88ddf01bc37745dd8bba1f6a702c36b05fe089a2eec1470f5d0f7622485dc85c3012c17083dc86430c74190832513ed156e034886c831f063c2ad8e050e2106ce03581b2905720ac09a8702899f133c18c43dd859a089a103c3dd040d20a6039865180da20320d9c651036620a235ac3b707a6089a341c6790d6a041434142238586088a70fce43072a089a378c82b00d624ba0c7c55b031e0634378436184ba0d82708c42101ed34ae17b893786ee09fa41dc4d908b1167e37b853980d21c320d9c103021620ea03ec07d03660ca429c859e922b01cc18e46d5840634aa33cc679126e042448846518cc23844328420b8416021234ac103020a1a52343c6d5122a1a1a36ac103020a1b5238bcc0101c90c76431886b063a21722adc7170ab61ce264dc3810bc513862708c9a89bf137c70f4e5195962e62727c2cb04ce093a5e9c227099e2f4a726c2a5044d392e12e8c748ae704142b94c13858a304a724c39b1581391e1aa8e4586ea0c52721c319062e39061a68e3f865e089a620c47b188217a21a3c2a9054a)))) (q (q (ReplayFast.packedGroup 6 0xab43e346799ace010a328cbf1140d192e08186a88c47285403688608c070b045c045fd8676301c68b45fb857a110448542198bf21df203dcac106aa0e4c18a820b06ea333410c807a8baf01ac3b9409f80d2027c6e7457180d61db22abc449025913a620c8e2c89bf01bc6d844b988f627fa238c5f91111027e037809e88af0cec2c7831515aa2f32177c0691121027e01a82ef1b620afc04f8da485df0efc01a845708e22b04716837f083201a4432886910c204141778bb288eb0a8c690447180d2217a22bc069006a0efc356885e87870b0404f438d829a11042a940a1889611c426f8b150ae2180a04fc14501422bfc021809d013e2c22050c4490abe16440508b1086fb112c670437b882232b21a6c2c3029a115a050c0a11a210d1e5a289d8861711fc39c42ef9636309a174c07116f50b3e0358826806b2f6401a82ab944a06f6035889c82f301944d4412189ce239a076c4e711ad0196035884e806b01cc4978065101a00d469c82ab00022eb46a982b91a720a740398b330d5100d6032880d006a024e69c83a1006700cc593403580ca203469c82ab0742039c00082e9024200d4525867905a20e341a4815d097217ec18685fc806b03b417480011a720a741d08d5301ce2fcc168838d0692057464e8035006200cc0bc80a703ae024c04381a1037a0bbc2bd857f156a2e5468a864b0c86123465f40ed85d2000469c82ab053a354c1d080e7059e1a54168838d0692057464e8035006200cc0bc80a703ae024c04381a1037a03b42ab857f137a0bbe116823104ae0c6c1be42e9869a2fca167c001136e1a3c4d28103167e212a138c8e105a223a2032c5d700ca2032100c3a1040234e211cc0731349019669c80650742080605d83c480cb2e4c036807300ca113c11c880d1aa634e41d082b9040232d44d681351c6e1f240028b310c8508064d682010f9508ee09a8103177e379211cc06d00e601940e0880d0ede090411c8d390742354c15c8201828a080211ccd391aa60bbc1d0844f056e0f0c1f38d2905d108061e2886d016e2c7460741c180da01cc423406580e60c2c3288d390552354c17782b90742113c07380050276019441482d1059e05741a381fd0c460f1411d823904e20d241008475024205e465d84e906f6075c1be81c1094920a641489a48ca3139c328430b80e60c2a414c6a10f861cb40818055028a333c62180408617139c5d58e3f07ee38bc4148d39053a0c2c03682310ede1bdc2be8145026a2e1271fce2f1b9601b42d4885f05a221a271bc8f710c938be0368846893b09cc24e493b883a361a282c505127537a612f8366818708640614b01857205045804dd1828201321cdc39b19ad373e037876e9b7701a44324d8980d22172680c2c316ca30aa2ffc2c3029a17fa671c0690cad336e6408bc706760c6c683403b8206352c12f803a88f301c423c49c580de01a43b744e780de13960348866877f01c4671434180de369214dc1470886154a126c39b0682113c14d8cc3049a0b3c6804341868227121a6c2710719078e5e38c810736113c66d834d03c5081e035877683c7081c1df84e703c613926bdc06f14152dee0378a0691ef04d46f448c1857a2dea45fc8bf083a2302464c8c9119a108447b40f3828203ca2cecd7b0b3a122c48643cd84c60f322b9c17d030215ca464c41b0832232228ecac106aa0dfc18a850d95d60c6c085c2b91b122b4202bc44907f215842d9850d0a3a042c1318011079a2de46b280569b6f0cac5e94cab8572093a5cbc25f1a9632ac2c144db88822e5a254c33309b505860a382bd16060fe40b0856109522e626bcc48703461812271c4e3119d359e0ff80c49a8f04d42d44d4384be242a63fc081018231fa5bec8e70b8301ac40c44699ca2151a219cb7d0b81045e0a7811685bf0b7c23484330b752fee5658d4a96ef2ddc68841c786ae071a41dc4450b7a14542da85c5029611546b582c110752fa615e85be97bf0afc6a54595888a16546884b97857a0fe4575856117bd242e1228b710b0e0c6c2c98b97062d137e2048b1889870d0c26184de82cf059c18a4307860e091a47fc8ff09162392475cbe911d6242a5f4c47d090223ba33ac675091619b2475c48b11d52f4646e848b11a52d46185822e96730af45b74abb828e2d7240bc2bd1665202e1ab8435886a0c6222bc5c508ad09ae1358d1a8c3b01ac40b45e9866618745de823f07a6373a2e6c06b0c9d172e15e8aba89e30ccc5de8cd70a7e38ba26dc317062a0dfc26cc33b0bd1135e2788bbc89ab11140a382bd09b2135426b84db08b2172c68844d5857a051c2228be9025a13542e644d9828e11145648aeb09b205823b3c2b9188d01f60358766802701f400945db85462ce22d3c80b11a5035e06b81848b3b121c6bc45558bb615522a5c2a317a1138e24388c684db19b4000870c82db040c5a8408b810e03f404541238226384409184c10806350c0b6845d04d90f5e20f8dd08193036c2a3854b15e22b2c2ce85d90b4e03220e3c41f18c206ac0e38319097610041eb84e318312d1e2bc8d4688d7040c2354435886a2d1c2718d668be3000c089800b0be1177e20a8113086e36dc63943eb97f6177c1f541999cb206641f144f186a60d341a08409066614fc278822698a70dc418a4a8d9b762da2471c18d1519204e40988e296bb) (ReplayFast.packedGroup 6 0x25cc03788ca8bbf121c24589a0841b000c2ef416588220832069c16501a50c76114831c8bd310242f44123824617c2277c3fb09dd27961aa8d2e8a7f0ccc29f44c3865a130a0eac2a503a908ce1b882329393111c61f449987a637ea13ec36b04f90b7e21082de876b0ed45314225802a0892128c4070931035615282508173035405c499f888a11044cf421786aa085a4dbc38303a62d7a485c5ab026a116a474ce1f0716390a172c00504a634b41f082e491570d5430f488386aa104c10bccc5042e2c923f8c4871a611fae1c58dd48adb0d54209856c85cb0b941c58bc08e5712bc2de469b883210844ba45d586b633f46ee801d06f237e2272c0b90ba90b3e05c82ce880b2b9c14342cf859e24b20d9c2cb174102e6202869b00de2df405c809f01ce13941cf8c0317960cec1e087f1000206ca272c40501721dd42728bf68d3713942028775017201bc5be8bf7073e2b04035888489cb13943f58105080a1a6c04f44e589ca1cac3f58405006a20a444047eb8eea00d439584e5111d1cae0828405013e1fac395869b80de1a6a425c4411a051cae3f584050e5620a6560839f132d1cae39584e510951cae395840480bf017c02447eb89ca10143ba884f0e570414224817a89cb01ac20244798e56000434f44058f7a11e404f8405020a139434dcb7d073e300c5e5833b0fe110163de84790172027c34d87330002219420287d68d37027c014869b16fa1f8e1cf83c117951f5e0348b7c88f311e43de8a0b1c5a0d5420c8c030d1b2df433cc06910d111e605c809f08f22df433c839f18062f2c346814710522c2c09a8ac106361f8c0648b5d13e51a3656089a48cf31dd405c87d7028e288c58581350d1a1cc4352800913ee218c587807716b911e634d84791b4a051c585813500d219e23f1c72d00021a8233cc85f0dee19e41aa80090cae0c5442e831b16b91f6e560838906aa393c6db469b817236ea30dcdb116fa28545fe8a048c3309bc127456b889211044e48adf13c9064e0c9861b0c3215aa337c57b16a216d2325c485146514a6207840088d30004367432189ee0fe218ec31d06420c7c51441898cde289a05cc4e705562f2c1cf809f0172032600483c0817302e427382ab1796300c19d839f013e00d46ff80c908d21f9c0c4806b110619620c4c06b18060cec5e5831b1a0e025c18181890c660da41cf80bb06ae2c9c33480af005e068c2438b0305c21b5a234c0c9017200d404f84e7055637fc3f3806b0892150c3ed865a8193027c27382ab0fce0324202cc0306762f2c1cf864b0fe103262a18a0a8173139c1558c0306762f2c1cf809f006a14a43f18229080a001466b85f9017211a444180c90d3611045cc8481167911a6423868b136226bc0818469187502e620289a7017212044eb47e38a52139c1558c0317960cec1cf809f0fc61fac71d888382061fc605d8b27078200bc0248b0100951fae04f84e705561f9e1cf8bcb00020f023f1c31b13460f040008d070d150f0659383c10a3514a61558303006a14a44d647db820605ee58f817a88d701ac44740b9909a1a440c5846b110602e23ebce2f1351182e224860a82d702ec0b542ab8eea0aaa3eac06b0cbd1ef63ba8a248a2301b432b41898a2206223ddcc2b14351ed62da8cdf15911dd60398cb2861b16d45758acb061a0922375c1c102f11ba603589a88d5b01ac0c4468d80021cc233cc0010ded1856447861380d628522b9c87300d627d2273c4e716f90d4e26f8b7c868f1cbc5918a1c865330dc2b08d4a85d30ba45be42199af62df20b0ca270e62051c15181351745032634c837d0d1902e621e8346813f19e401a809f16fa0d4c05c832902c201cc2b880c9089201ac3bc857315e5032630986150fc61f941cf8c03020a335c19d8d050fd603241ab87ec82c302e433c809f16fa01cc03581610eee300c1ab878082c300d41a980b90cf201cc035809f16fa0ca43568487006a1dd4224840502c20862356c7b30fce10143da86ad180617e4240833b173a1eea356c7b50a7a1ef22ebc06b11d114f61998bca8a5301ac35643ab80d6212a1a9c679006a027c5be80b907563494194835300e61f54601833b0a52121c1ab87dc8a5311242948af30fad14a622483f9021a15842fc8b990fb50d4e19483ab006a027c5be8679017234941a980730fe2300c5e5833b06362cdc12f806b000218fa1a9c07306a6121c28886e31bae1baa288c135030605f42884353889201cc03583f9021a2bcc0c485610dc61b9460185f906762e64374432986520eac01a809f16fa19e405c8d250a52175c1a9844900d62bcc3bc4529865219e405c806b0eee150c3b94189889216f41fc85290a9e15fc571818886a7121c03587771be21e02194c0730cf102e61d580350cf237f422481450cf2027c5be84d1065201cc0358d79017214f444d8c03110a0d4c455453d8cf211246bc806b013e2df46af8c030a860d5c44543ab8cf20d8e03588528653041458640b9857e02e42248145030205fc5644189826a0a8c6f680dd005a08c411683ab031a062405583630a7a0ca2474c84b17fa213a356c84b0d5a213a33cc7cb006a027c5be8a191966289433c8c0306aa282a414c35514111a5603688648d1f199c06e4679857e134451289ad18060514224833b070a2b6c1e38b4d0b0e0eb42968678855b)) (q (ReplayFast.packedGroup 6 0x1ec1aa8005177a232418a832b06ea02dc13382b915020fe42978043029a05144ea43479c56250a07dc07d04d603ec03e807b12260a4e21082538186094a07dc07d04d603ec03d8e2b132201ec03e8e2b0a56030c54440fb80fa03ec135c29301aa309456040fb80fa09ac03e80c3068e01f403d8a1b131a275453d82e7090e108454584d7099e073c07d8a86868f114c03e807b05ce0d1c21f852b0a1a25c2295c4530842094a1a3ca2113b6121c72b8009026a1d2a135c41304d50b9e573807c858b30d41174217873a117a0e8c34710c103ee5fa80fa80fb13a403e409f876e1bf203ec07b00fa027c16287c4813f01f403d809f058a286a04fc09f185a027c71683ff03a1027e03e8e2b00f6287c49582170826108450b82e712e20414510814d087e2b3203ec07d013e0b1671683ff191e0746635838707220d54105836f076631dc00682c50c31027e03d806b112901f6715807b013e01f43ca879f17b21e847168c8f18d61ff43c2407d813e38ac2958bd9078614d45ec8e2b00fa2024716843f082616cc3fc8af1020a35443c0407d8f0e38b46478c6b06fe2d7c0e8807c8f0f2f6403587828a6b14d471588ab0f5114d629a88ab1c5a323c63587fd0f0d14d65ec88ab0f5514ae03d8d24813f027c295853504821e6c7168c8f00de22fa3cdcbd9090e068c08c8e2d191e1e6a29ac5351c5622ac48b45358a6a22ac7168c8f18d61ff445e453597b222ac48c452b9c5601ec4a18487042e108448981a31606247204fce2b0a56027c29a814d1c562014245843f0232154c0d1810500de38b42098c8f11f920167168c8f100701bc7044535829a01ec401848b087e04642a981a3020a14d2401c07b0f2701ac44c452b8a5622ac3c98e2b17b2177c40182ed12d5200e3c98e2b17b2177c1768e2d191e31ac1bf8b5f03a223123fec37f03a22d7a3c9cbd91c5638b4647879285db10fc176452b80f622ac173852b13251f4e0d181188f3b073c29dc14b17c214ea3cdc06f11850bb60e782ec8f27377c221806f11a235e44864789888e1caa3b4cd9b086d15560e787888a6b220c53f452b887e1436245898d12c6367c62644cf888e36aa1b2c06f12550b9e03d809f13150b963d3809f0f290a0e66282e705050a2e22489bc80f738ac03d410b839e2ac203dc4e906ca042c1aa8ac1180634641bf839304160dbc267807b04de093c15c828b15c60b94282c7cb095b121c3fe42e586ca13a468c83f88217042c005836507860d9417287c1093701ac3b842e586ca13a4172851c87c32ae44e443c3871a35fa16dc2b904ae1012061c41906aa0b6c061436586ca042c1aa8c03000601ea1b2ce2b09d2042c24d800b06ca30541f08ac106fe0f0c6bb851c87c30f844fe436586ca042c274800b093630341f0cbe1078705345d9852b0b2202dc55a8ad315f90d962748ac106fe01ac45d8d6b06ca1472129c00506aa331459280c304a62f9c1f08dd90109042e24d810b01720f0c3c9882902150f0e24d84e9021602e41aa8c0316fa01bc48d83c31261042e715810a85cb0a14172410b895a042c28287d10fa6120c222835515822ef418a837f0a1a1f02282c4e90216126c71684130aaa1e7460a849b020a1e6c6bb8c270ab22922085c10b1c5a10642098769071a126c67c81051006153c2ac8d5118161e021c6c48709162022085c49b021638b420c838d12b620b21c6c105163e04140358af3071a0d9622288b68217126c1208e2d0832104c085894f06ca1412085caa11546042a256c49b1c5a106420e8413119212b460a85bd0a9e20143e48793020a14d2402ce2d083212b460a8413083a232424d85550f361e76499893512da24c23cdc49b0b7a15646df8c3c8aab28cc51a896d146112b6716841d1192104c20c849b0aaa33e440188050f3e1e6c3ce87a112aa068c25648058ab2153c24d810501b6063460588048aab107420c855511c620b24aac441088a2562416c06b15820dfc6b5882c91c704141c68af3088a2ab44718aaa8aab104c20e84191542042c4a7895306cb2554160814d0aaa2bd2085c0e707f205ec571835515820c541bf831b1766042c1b2800514a5200e6b985bd088a200a172c4451b59030e5928d1b06aa001412982e504162ca4061809492db0b0459a495d936211f44da48078916120440348c9885a291241dc14b16ad1e8e1aa83151582306400289e48217042c57547238e42120c391469b9402138e2418a02893722ac271422d854616cc56a8aed1a7e08b21dbc1cf09350c86151832081f7108407d80f7034203f41db44e389c61a6c1aa8c031686231a271ce2b00de1a6c12083551c5a2b04601837f0f0e23242718d6a8d3738ac34d876b8f4601ac3b5469b8d3625cc037806b0bbe2df441d8419133e20fc56082c10bc920ee1428afe8d372cdc4bd8d7d12da1114580869b1076257259bc06b0bbe2cdc20c8ac106fe35ac41f4b3780d620cc2ef806b1602111442244b989722802598c44913592c562a586dc961f121c2408804954f121c2408aa6961b112422289b485cf0fa41734aa3890e122c5514a49947a315451d4a45948a11f423d8a48948b29142418a46961328f423e8a3896030fe42bf8d1b164a095c15c822f19622baa57fcd1b05ca2c92573c355000a300c03d4a6392da001434049a192da232e03588328be3) (q (ReplayFast.packedGroup 6 0x2b7c14981ad010a30540608bbd148a01fc5be8ac30b2612dc6148ac5053a0ae4609826681830a4c1154085810e039c14981ad018101fe1aa80851a5a0dd41d2807e835b01ec7158355017637742f381bb035a086c104820300a2012461082cb00cd03061498087004e01ec715835515be203c5de8b8f085a36a403780c111b6241c085890c818316d455a85cd16fe1872047c14707c1013e03d83551c56021c0738273050a008e0138ac1062a350460c824f0182386c57e808f0046013c0d6429380f600141aa8e2b010e039c1398adf004e0a4c46f8a01140627f44db89a2852701ec1aa8e2b010e039c1398005101d09ce05d8ddd0bce023c00a81ad04120122137c0bb1c8d021e0438229045601ec000808711560d54142831506360c641bf8adf1c56009c1498d030e46147200fc355096633bc03d801f003a38440238084810f0a140138355010e06e421887a284570a140dcc02706aa01ec56083150932056e60c813981760dd2043c005001e22ac4658a62808b1b3424386a2806f208c5be402780f60d5418a87db0636300c72485431c562b7c0228813010e009c05c8365000600dc53f86cd1ba62d7201bc07b06aa2b7c2a18e49062a0c6c01b804518061f6c0438139004e204c05c83650006056c03782ef1b2e1a8a0adca7d150e2aec365402786aa300c7248139008a150c01b807b15be38ac30f831506361f6c0438989132226344c7847b197e15fc67680270d0904e603d83551c56150c7248c030c3e0c5418d87db006e011404389d713a2258c4ec8d9701721a44001891c810f204c03789f4808b00dc0228087000e000c09c844902b60d5418a831b06320dfc2a1807b1c562b7c68181b90a3a11ec3ad863d15761d8a0dcc7610eb22aec31d415b86aa0c5418d831906fe187c7158d030a3a056c38f413986aa01ec0438007006e000c022831506360c641bf861f0a8638ac56f8241027206e4220856b13da27ac6cb8698837300dc0438355062a0114003831b06320dfc7158d030a3a1ca423d87268273259c4258718810f011401b81390372009c2a180b908920d5403d83150fb60c6c18c837f1c562b7c691836f06e21474043824f03420ae46888591156a08ac23d8953151a19fa115c95712a2125433e41b988920d5418a831b0c3e150c71580270a3a06e423d8999122e1a245978191108506e61aa8c0316fa187c034884082b711ec3904139808a20a401b8355062a0c6c2a1807b1c562b7c09c80b9123e248c4938925088211ec6cb854b0cee00043884139808a00dc1aa861f00f638ac56f896b12ce25a423d84410a390116414803700f60d5418a87db06360c641bf861f0a8638ac56f804502b604e422480031a462f141b7824f010e0ae40d08d110b22164c55a81b90b6e295c5b486ba83731ae452a849514bd04e61aa807b15be38ac18a87db006e0c641bf89c3137e2704220813882b70d5403d8adf1c56187c18a87db006e0c641bf8981130a260c4af8443027311ec6918aeb178a32aa022c045017224a2022c911130226144c1895f12fa110c62081911065009e03d8355062a1f6c30f8e2b1a4638cc0488273010a093c05f8045035a06e4013403786aa300c724835306aa0c6418a807b0fb600dc0038e4915be29dc18d837f02b604e44fd415b86aa300c03d8037000e0c641c48315065a2f4c63d824f04de1f6c7248adf14ee095c18d837f0c3e150c715815b101e01bc481867311f6068c546415b92fe278c115403786aa187c7248037131602e449f403780f60d5456f8c030632187c1c48315065a31ec5e9824f05fe0bdc1378375017e00dc3ed831b06fe39244148a7702b602e449c8d030e29056e4bf81399a061cd201bc04d0272056c01b8221016510c603d83151c9e0cac474434795922bac0a08d6085cf0a8c5d142e59b4e0b44552429b80d220ba149c99f131a10fc4c942838892111c5104271821a2c4a135c37f1b8d093628a821c80fb01ac42d407b80f60b4403e8355185a3204715824d0f1e1e443c5878d15820dfc2aa8b5e849b01f44e241e388f61f3a061c24f0722127203ece2b03c622ac061807b05a201f41208355086230b42ce824d11de23b4463827111a636fc2238b2b0aa614242d481a101fa0ae40978087049e000c07283790c0d093603d8c2d05a209341358283120e0bb448642839b662bdc2ac8d31121109ae46e88db0fa62362126c8cf11a223143ce88cc83c738ac037855b018622ac0378da500f60b440f18dbf16a601bc06184b683c725d44bd81d30a75030e03d80c305a2078a061c07b089e01f412685a080f7030c03d82539a4a1f12061c07d001615b471580c300f6094a08cc483090e2882061c4e900f6030c135807d0232286c50b8a21134e120c14d810900061a8a08cca81034635e44d389db13aa121c08c426b80f60c0c120861b00f601bc5fe881284a7133c50f40c389d201f41aa80c300f605364b880fb80d620da061c00308420a0c677407d80fa09ac03e825300fa030c03d80fb029a0b943f7807d1c561fb424187e50f4e1fa421f85bd0ab200143238b7f0f890536149807c81f701f4135814d00f60d1c03e825301f6053403e807b127a0b9c4a284d7090613e408480050cf5135e0618940829b01f4135814c899f01ac44b42538826094a0a6c07d018603ec05c807d1c56) (ReplayFast.packedGroup 6 0xf146504017802e00040d580170012000405d816906920e641d280310002002407882b90592171c2838105144a01ac1ac8874820b16d45658073181e1abc6a58a0081e300240b4837f017600045c1836f005e028c0e582c90a0e171c1878c6f18d22d7c36888a3168e2a6a018c16907320dfc07882a7044e00c415c82d7059210542e386f108a6141c2da8acb05fe0c3c6378c691a96199c082430f8b8e16e42cc830f067a01cc70642ff88060cba16bcca705fd00c65c18031052d03c620a839907fa0a445a78b83029e03c402e8a67087210dc1bb8d3a802f005c164cbf314d102d6246839681532a74516847d1451024634182b7052d019e19a823e802f114c05d80a9002e019c00d85c7000a0e3c28380b50572125c2da809115962d246ee40b59706376c14b4067817602a41cc81ab0b8e0e940d281a905ae0e8c15c82c90442019c02481410a0e02d42da85c50aa2116205ac5b5159601b40398249067a21b200bc0bb01520e3c1cc837f08a60ffc21e8291038a2d3c5c1815505ae00140308017002a089c00d80f91bba02d41b4836d0b8e16d41fc81a1067638e42ec859b061e31a42588a94861f0c3c036891485af06ac16783f105ad0fd612e825f0d8d0fa60cb84a6878b013465180f6815302a41e280a5053207ac1ff86d503b50f9e05483f501490e8e0ed8ca886f301440258e5305290d760cc83a307d237e21accc2f113601cc43240b5816a378c051434987ce0fb41ae8c94846b0fb41f48418803b0de400e80948357107c05d81ab0d0e07146ad40d581aa33bc636834906b208d46ca8226892b02ec1df8af9071e17d2167c2cf169d11ae21f8b5a888309742208ad117ae2302218c25f05462c12153c2a71c6904e6000835702723182211c22704ee0d6c11f441d86da13ba16dc25f05b510661d1851a869702441a58ddc83330f4c1d183ed06b9046e08d819887e70e7466e43e186fe0d1a057c25f0a6d00ce01980ae87b70d5c0d583d716c20722107c32d1a1104561ab8ce507ae1a1c10781148783097c2fd43bd80020ef21dfc16900190ef63f18996877705a404443a184620b2e124829d0595085615c8ace826f04dc10a420586762eea0b4c0bb16da2c9c0f5802f03b608140244033873a00cc59340af873a02261e08316806700cc0578cbd052a0d1424b40479aa6011c1d040838176020c0448091002a0f6c1ae401b835633941eb841f077605a400d86710176057a1ddc1ab07ae006c04143a19a720e841e241159c4e0452045c1ab01160f5a1d8cd531a720ae414e8b32874b02ec5f685e68713097c02a82c3029630e21b9c8f501ed0dbe05d8d5300a22e0c0aa803100ba00bc14a829701460e641fe81db079e34ec0f384a306e6129a1b2cb3d1a950d6e17d83bd1705072620f81ab06ae0722127cac70b26093a1aac48b039e13d42ca435388120fc413c832f898e177216bc0bb012a325419782d706b90cbe05d8df9017a379c04143218762382a184c39d19ad0bfe1bc8ddc85ef0b0c66542ef889a342c22f8a6d076509d612e82751719098e13183f285b70d9c1fc42cf98222e0a165c2b9052909be1ce831706320da41978c5d04dd014e0298dd08527108c200427598122b42137c497052909565b680bb04aa09ba139c073037909be1d183bb0145099e24586d2845708ac67e424f97660b040a58dbd08a906f600f81bc846700244a4422d817623d2082c5bf0da100960128105003e188a082c00500060412115c2db183d086e717813f803e2892095c2a30611041601280850256041409f82a3097e13940b0c06d10dd04fe5d581048257086c082c001003e27dc496873101720a8c5168445135204d40828a23082604fc27b82b90ac605842818d910f8d041609a801f020a2c2c3058419144d021600280030109033e20c80c2810b04ac00080cf0a8200941158b91125e0a8c2108449010908ae01289fa843700045c841bb826a0a8c66841b9890a28ea095c0251359033e00f8a25004b01cc00f802508d5021e0438af4804b001401240879636180a012c0730006009203dc1830302033a012c12b0892007c043802500f600040dc821b054606ec115894d128e073c09f82b9160e05140a387971b22252a115c01f0d5a171c5488a9d083a09d41bd80fd0c1506ee00f81bb129a122c0e780c3156210644a541bb8892007c09a810503762c2c30584191531086e00f87130eae122c0e78ab10ea206ec3a68cff1b220d6c3718af70ea906ee2458af28373007c167412b80e6000c09541ad80d62292095c1ad003e021c000812b13ba1c944e78d9908260c820d6c01f025600940358827114a0414222817a825704ac03982410bad04ae00f8814810f01cc04340c3854611241fc8c1d0afe0ae45dc8c8a804b0094039801f00d620e2060c1351cad013e09a812a804b01cc012804f010e030400f844900c9030600f800100d608b437f4087803e2fba012ccfd07ae06ac0128c84810b182c27b80fd0ac61834708407f828a313a03dc01f077d013e00f8027944a008e2438a94803f0d5403d801f00460b4c2d6824f04660c52011c04f004e008c409404f803e013a011c02709bd007e03f807b06aa38ac00f8273004501fe1aa807b05a6308c06185ac809f09bc03d4027850a009c114804f0371009e04380e7050a009c03d8e2b06aa))))) (q (q (q (ReplayFast.packedGroup 6 0x10540f380230de2188438e806b17d222b20f3c06b1165076e4cb80f38b76056419a80bb16e900960118285082a100c200845102b210a41758c87022e009405d8c2107ce0f3c10180f303bd064639781350ade2de2079c017000202ec1dd80ad1c0239140f38e1881db106c589407198062f2c1cf80bb0fc60d441a280c90671008e0118dff002e2f64018801702d2123c464801f00e21bc45618ac7141626b401983d9009e1cd400080090d52219c5a389fa80e3005c378848f119201c4037803311ad01c60c6803102d216f42a780db01fa15a401983d9030a06840798ac88047008c5418a39002e00cc03789008047008c03880ed032228620e6c25f038b300c1028bca8323008c0388191090e133a0c8c023032206d620d82708323008c0388a77004601c40c88017003e29944e98017015e2b0c56381b516fa0734364804f00021d220dac0af0b7a2f2c18d8ad1036a105403584af0cba000437e4191949e005c1998bcb132d03b6011893f00e32f6400b4023804600c450c8023006237f2011c0170de201c40768023150206420ccc1190332287a0c8c415003e064418d81c5140a287c50b811919e5071620a801f03322b4419381b584ba29e20c8c3fb062e0c540c883b91b15008e20a801702d2323c1ff8c6b070e064418d832d092e0ecc14b82a7053a0bec5ac8231009a16742be814100de2b1c0118d8e83230fec0c840ed80e203b40da80171502007c2288401021a281450f8a1704ba046429b41b58de201c40ed89ad002e05a40ed81c5036a07ae2ce84b70906070a0b4c50702d1076e0e2899683af122c55441c58066005a076c403080203b422841998232122c54740ed802e066401980ec837b01bc2d34199802e1bc403881990806100401981bd0387156c47641bd887a06d42ce8483096d06d600f85bd095e282c39a81b3815e06ae00086a8833300cc4cb4071802e01c40cc8415149e0ccc18a833307f614fc20e81c2833301c42b9840900f311442004071802e01c420a8199191e23546a78a5b00f22b0c52e85eb03560dfc63541ab88d629620ccc3fb066635740c8c4ef038613246324071802e01c40b58409080205e6204833319ae2ef41478d8b047e13b40f8836b043e133471c4071802e01c40b5ce2913f501e653084e280e3100c200833306a600240028d5d092e011c14a837917860f7c0fe4047851e368c1d940278af2322200bc017004e09cc5124027802e09cc65940239b9604a200bc775144a1dd44ef8023198e0c84011877500f2112400b806b004e2524037807116f9009e2dd80fd01b22bc456c88a280471dd4512877500ca008c3ba8321008e009a0a9c4af054631c205ec4af08e901e602381b4804f29dc03c874f132e00040d540238eea28943ba8321008e29a453b802314ea009c1fc85611526294415e8df51a9611a43a74023804608cc05e411d857217941f340f1863e218206ac117082a02ec5da8c9f03ae077c05180ad0019024e224893e80e3106c0ac8d4d0426054a023c071144a01c41908047002e024c000820111f1024e00b800d012623e2023c031002e08cc023841f004602f644e818b01ba2bc42d980959a8a2a4a023c04711f101c60388073002e025404988e6812b0804406408590a6110c4564047800a0024023802480f3107c03c4083961a0a0c4d34079826a16ba02fc3ef059d016e0ac841b004b02ec1b9401b87aa02f200cc1250092016c1b94017802e017c67d4017802e017c00c81bd10c5006602f86e9002e0b7c00d80e700320a1400b808500be06f416f892d13c210842e38025017609541df81cb07c1006602f80190c25017e406801705be006c036801700be0b7c210807310d221b4430886f070237ac12a4025802e009421080090366020c00b84b3084206cc00480250176327c12a8235074607140f381eb03d2025411082dd07ce35bc6e58078810709a40b5824b1bf1017e4068019802e0b4c6368b8300320b4c636842108de035424a401780be2fe4406808300be005c5fc40218322151200bc05f0472017c17480f1002e00841a440f1802e017c4e382c901e201b4444888b10be220427a81cf193503c6187805f80be33ec406805f80be020e663801a80bf017c0418017004205e40788dc880430564175802081e301b442a885b0b962162041c08300360d2202fc05f198e017c078815905d6005c01040f180be020e663834880bf0a0400b8a810176006c2e38349000a185402f808306fe23041a380f1039e0cf2041c0bb16da02940f581db0406020a02fc6150176017c2e38bb5033204740a083e706fe0cf426988c1144d0cf64608a988503006c19e80170b8e0d24002806d00e603c4140886c80bf053c02f43498176005c1a4835d0a3600241df433d867a2f8c0d5433d802e01b4039886d10d20a0643785cb10c1066608b84150502353417580bb06920d741f34021883605646a685bb190e0cd46f080bb07ce01240cc80211bb90cd62dd841b02b204940b981d8845b16ec0ac8009000a08b2197c48d0912290a187c06d11190bfe09a8532846708cc4ef4017802e34f216bc447135d0b26242848914e5045e20a811682d32a944f341058ed210e200bc0170063106c01840f1944e290c43489af13fa28c418f8d0e8037006c0d54017802e28ac54940678812019a018c2d902b2) (ReplayFast.packedGroup 6 0x345c688833b07920c14045858b0c5a18bc28540c580e601ac125888e80cb03cc12584e7012e019403580731142223c0048449057e06340a48265018a153461b80dd01b604d407e83d70ea903162978ae3050e34441d686ff00aa070c0624149831a05242a6894901b9052626882bf0a5e2b8c1438d11075a03143a780550d9d0316020803f02920312125c4e701e6092c1358d5e84e319340e1863084ab0ae412a426b873a2f641b18239090201ac43c8cdd116622c4331844704be30dc10a836684d30e745ee8d1684cb18e436981c3888e070a12acbfb0af5092e6af8bd9001208e40c6836303ce111c0e18ba6847301ac457423580e61f52119c44915c108c62238a3c845b052c1618b6b0492027458e421b8586052c2498b9a840b2f1c1028c80842b10f405742078836113420041f1888e20f20e5c06f0b99070e41e813515f506b6223848b076d05d65d589f682e701cc103406580e601920b7c01f035904960928a0a81e704940798a0a824b007c0798a2501e632ca08ec06b0df503ce13985ce81ab04346c340b3813602b64d2821b01370eac035801f1c0d023620a8ba880f3112420f80788107269c18488d280f302f4257831b0b2e09ac18b4057802e0f6c009404990e602bc32e40258632081418b4023873a1fac1a18e1d092e032c14a4019998e004e00b801f004a282c01289ad0032000402b83f7004a004c011804902b2106c2dd80ed05d603f40798b7d125e01e4485845b026a14642938ae313f60a8c04d8dc680f3168c0174049802e006402b80250026008c37887e716fa28dc000873507ee001415e80491b120a8c59c8a2e809310540a989fa805f28ec23d8a38803300944d6805707ee00940098023050a005c00f802f02b2106c64385bb089603b403c80fd125e020c0468125044205cc0ba816f08ce0ae4166804908b60064040831901660aba024cccf0a8e2b2c0a980490d3d0236212860908f628ea041c0130b7603f4225841b02b2005c011800906fa372c092846501b205d427d854d08ce2b8c15c82cd1a220dfc18c8b17062d00be0118025002e00bc056404993f20912017c02300ae00940098017009211ec01781c28093012451c4057804a26b402b8001004a004c0118449010616ec07680fd125e2de422d40838046015c0008025000a11240464057804a26b4012892f0106008c009801700ae11244fd80af0d51015e2dd80fd089200241be8b7900ad020e00b8083004a008c056ca370d520f044fd408d8e6a28dc6fa89fa8107005c0128023125e00240248735146e1c742a2404999ae2ef41bf84d9146d00960128017003e173a012c0250026008c00b83bd090e265c017c01718060e7c19d80710fc602ec5b68b2719ae00bc02581cb00920ae40a08b650aae1a740e689c2804b004c0da802480f3004c11680d501e500960098023132e0a1400b8c03073e0cec53b87e3164e00bc10a8b82802701e400b801f0026009450984831421009603c80131b02008c6c78285010600940468001000a02b46bb85bb01e603f45be81f1147902b608e848314662804056873a823b28d439e8a03015b0a8c59c408d80f2008c00b808d1aee03cc0f5408d948a023424186af078212a4500408d89520232012c0790026291401281ea811b1ac41e08a02802701e400980170043007c505401380460a1403c80830de200842dd80fd002600044d68b790e69004e0118285002e02b401080f316fa01e42dd80fd0de2020c00f8303046204744da89b30d1626ac4d18c4b13f233cc2d98c2900d2099404682a10a42004a08ec5bb02b2106c092817300460a140798b7d00f2020c08e838318a2013202bc73300ae18d2118c5bb01fa0a140418009046228f208ec6b100ae28d2010c6f1015a008c14280790106005c11a8b7d023a00042de83f90a2a15fc5718233004209546f78a351406176c39e4021850a13c40104233936a37bc4d7402196fa008452182ff0e6d00865be8def0e7a291c2a2802106bd0476142808307f204741258ae31bde08ca11ac0ad00f2008c00b8239000a0004142808307f215fc11a825594621cdc2ed89fc847302b403c80230472092e4d7868b079a26aa11cc02300f202b400b86f1046608d6460837f077508ce51880570d55047652186b1079a28d2056c079002e007c5058023050a01e40418017015a0564643811d16fa28f41c18aeb057231fc0284231935a07c60e98dcb0b5504760568c8702b210a408b8023050a01e4041811c815b008c03c81f1015a2df41c188c10cf102b600b83bb06fe045c5da8415193e077c05d86f100f2008c142808315d616f446082b90a2a26bc5a783470282072c62d8e01015a1cda0f8c01700f2008c142808314860af4575837f0776358a0edc08107520c620ebc487091627c203cc079090e075a03cc07903b6265c03c85bb01fa1bc40f88023050a2a7c0128857189107c603c81db132e01e40ac8c87022e008c224841b1a9a047605d811d00a101e60118da903e201e45518023002e007c243848b14e6364c15e842d0952298412e83c10b4a08c203cc42d050a1054201807884631d9400086d88407007c1d541f1932e0d8c00b801f0b9e07c401180171b521bc40f385bd0a2a01ac41e88a7115a1c0c02b84410002002435b41f1802e007c0f885ce840301ac44641f1804a)) (q (ReplayFast.packedGroup 6 0x6ec24587bf0fde01e437641bb883e33c410d854b0dcd03ce079804901ea03040b980bd010a0454678838d0002087420d84150375087602480c1017a0214000838d0f3233c456185bd158e153c06c80fd01ee050410d821d0f71086e3f787b30f121b8208accf10fbe1ebc2458001022906ee13a81ba810b02f4060808509161ffa08ac3b70dbd02f605e80c10f9502f60da81730092045407980c1009203d40b989970fb22f2c18d8bd91a3a000405e84150376141467940bd9a3a086c3dc80bd0dcd086e68e87e90f661fb437084af0fe106ee3fb87e50dca1fe42438df482e7030415680c102e506c64378447108d054e6dd88e481a714b412740c181ea012407982ab018227ec4d680d3047a286415f81bb146e106c0a981b0837728640dd81b180021cd2069c9ad001e039c00087351b96034c51b841b089a2f640f88a3d095e16342c0851f145e0234584878881a72e6c10d8b630abe157412e85c515e20bdc06e80d90362034a12acdc509f90306155804901e60304245806f00d604340be818316fa0004133800101da095460185f706762dac3ae426793d217dc3af425581da04546c140c181e603d40248085018201ac086800104aa106c5898a9f04ce0afc42981530e05099e4e987490f122a1212aca7704cd030612a89bd0182106c0868b13000229741db873e818326f452c800101821cfa133c8ad112637d4381408580920aac0868207000201ac0378853010a20643818c8f0e5509962138a7484ab0a2c52741e383c61f42121c13504832e44398411b857e046a11ecb311431046e1868a2481eb001402440db9a0a0372062c8d7088e2412032c48d04cd012602480650f95027e134825516cd020e61d885c80cb0194079804909ce020c15f87bd0d5227ec5988243039a28f462580f481070124273808301b6012450c80c5091e020c032804901e6139c226809f13f61aa412f81f1144a28f42448ab706c228ec3048b18813f318c6a98d390572027a062c0830092139c06280db81b62862062c0f309ce01240328083018a046c50c844d02ea02a40f882da8237286407980f19aa634e415c829d166627ea062c6a301b6385a041c065009203cc27380830d5228641ce83190676031412482470586097c4fe40c58b062b5413489fa8107019402480f301061aa406280f102360b0c0c8c32f144d046e12f8d4b159628941fb866e81e3280c24489f6818b1aa408d81910586289c4fe825f07f22b442b083068107020c032804909ce1aa40798241018a08f44fa8a1504be03c45b8423d848203146da8d39013f28bc14e8b6f13f5020e032804909ce03cc04f86a91612020a119ca1d08fa2882041c233010502a63d280a884670b0c51b419181061aa208dca3d087e0b5a04fc09f17b21a8c0e689f4813f090406286a9144a020c23f8a388107320c1fc85611a9627ea032c0f30106027c02484e700ca2ef41998cd706762f2c1bf8b0d15b5025e2428a268107027c20480f30092139c04b8065177a0ccc004830906762f2c35183eb142e1054046811b087a06645618ac70322020a118c695144507c611889ac83171a9424486b0818b0ae46a98a0c813f01940628265018a027c0248065161a098407940c5813e019402484e701e62f2c062823d01d9031660180c5147211ec07ac1c914750316280826a813f139c0248065013e03144d680f5143200240ce813b1b960e742268cb705320b5462e82a903fa0c4c275836d092103d650e839d089a32dc14c82d518ba32e40fe40c5813e2c246418009158616f4563854f135a372c5cd8a3f01b9027e5ec8a18811704d439740658f7a012604f804909ce03cc0328173011633dc66487d9015e121c24580f4811733240e6849a80cb027c024806509ce03cc204808b177a0ccc004833b179615c422480c507d6062c24583c304961fea0c5cac300d62b1c36d81f10f05031631f818b04e1027e032808b09ce01240798d2517b203ac6478309073a100418b831906360cec324809f042a126a04fc48b1a0e1f7a045c1730093019427380f31abe01241b1823308920984086808b01da01ac0e488ba811701ac224808b18060cec5db848703062dac139408b839222ec26d88b70cca21ec22280ae809301946af84e701e6012404f808b00d6031444c848b088e1b240578a4e818b19740e6887281172f641ce80db06320cec03580c5011509ce0e488b4818b122c17688ac811701ac45b81c91176022a04fc309066600245e58793088e122c035809e809301946af84e701e601ac0868273018a09cc14088990916012444a841b080226e410a8690809310fc0244281991e100442d88490caa10f424580ae84e70c24426424b8982128472c84ec8487097c2b0857f0bfa090a06dc0eb040d03165ec89b9039a1a42032c0c500ca092c27380f31a4a08e4240857100d6043413980da81eb072440440db889212040c685b30b722bc42b380db01fa136c3be841b0f06073c2698185028203d2139cc0301da0cec69b88ac847301ac3bf40c581e60314032836304721124240826084d70cec5db4265839223220a4c48b117103161258dfc81170b0c5aa8cbe80cb05cc079806500d601cc06282bf11420634427844910ea197c12f8329080a0a8414f808b0a9a036c07e83d71145022e12f85610a4215fc57182430646) (q (ReplayFast.packedGroup 6 0x47c072412b857e1f2a092c2bf0b1a165c5bb8384823b00cc478410b873a3174189408f85ca023a079c06907e623aa008c0070021031e35886a109aa1aaa061c481029102ce3a08c410e8d025e23e80f2811f111c5384087889a14a203dc4510525019612382490fc2097456e8645051e1aca008c0030021009e00588788023002c008402182820e9a008c16b002201f40328011080e102c013807b0042007c11b402180421bdc396826b039a14e2010c22913f20fdc11b8021004a336c1bf8ae9143101ee0138011080e102c043801f04ce01ea043c02700ca0044114840713f2102c3de8087047a0814505408787f202bc2bf8a0f18ea217a032c01100ca01f608686a880cb0044203840b004e07c4032801f015201ee18e8d35145d01960f88b09045227e4568831d015e282a013c10d00230044013806500f61aa41fb848d090e01f400f86930da218e449d86c5054608aa03ec6370d7e1b0455782730d7901ee0328027002201ec03e801f0dd6007c043844f05a224ec689809704e2051c5ae813f063e12144364087803e090400f8623054608ac0dc813e80fb269442f807d0e5a217c1fb8a05054601b4503806911c203bc5e587e314220c6c3e1847b171205145068a0f16ba318c504407b810e007c3758087004e007c243848d07ee01ec0358cfb114617543bb4087804e019400880b3023a121c1fb842b064e0a8c03580ef111501960138011010e01940c5801f0d410196032848b003e1b0a043c0270022021c047801f016b026c51240ad8e7a1224398409b89120582047c3f7134a1cb4509885f016a0a1c2418a1104e6281403481bd19b9021e246848b02de122c100405f80be146a013c0270022021c32b86a1003e3852043c011004e021c00f8234810f01ac32d40278022009c056809b004f0044013812480fb01b45ec8a06804f01f40438027127601cc168801f00d633ec451889f1ad2068c22186050eed009e00f808f00e6007c035888f08920a8c01380c31135021e008811d00fa004404380b397b210aa043c42b00d601bc44088110fc611241518c030ee6009c67a8885010e11c203ec01100fa02cc37b872d003e01b439840b3823a007c047c07317a901f603e80110166023c1418a0b003e188c063812b10c5031e00f80c6819f0d5c169408f8b9e007c039806b111e229415181cf019e227c0a3808f160e068c6ce40b381660492063c06d144902ce059806b05a2007c03988a50216227a059c42b00d622340378811073a00cc66e877315ee222a04dc011013501f6059801180220b3c00880c7055604dc03e8e3d02ca195c35182a300d219b460187e3067617cc321416587ee01ec035806f0c7e1f8c327407d87ee01f435886a309060a8c07786ae826f2f6403e86b10cae120c357806907e619d203ec48b0395004606382ab002201f40e6859f039a0b1a03ec735091601ac385401184be031c1fb82ab0022073466d807d004a0dfc5748dc080fb0fdc243806b00de206c13988128023097c06383f7055601f409b8165004a0dfc574820d03322184313862500d2204c630835706360cb41178df90b0200443e2416587ee122c03588bb04e6226209bc25f026e00941ce81bd00d221bc23e848310d621b46ba8c6106ae1a340b2831b028e2d7443241bd873a23ac2ce8d7518c20d5c34681650636051c5ae88fe826f0fdc245807b00d601bc3c18033103901f61fb813700fa211c0de8273134d06f612f81b100d22f420d8c39d004901f6245807c818f031c16780c703620aac0de8bd9038a1a8c22482a30e0e1a9c2fc8bb10d550716035806f0cba193c22482a318061f8c19d83c70c7d06f671e80c783620aac0de80c717b208f405740c7815e110c2248cdb00d601bc44a88130bf21f8c44880c71a1906f60d882ab135a097c0e281bc836306c4354806b0cc50b1e03586ee836306c41638da7015e0aaa169c16506310b3e319806b0c690b2622382a58d62072e035866a83630b1c0d882ab0d52072c1ce806b0cd600cc66e863f15ee19a20d8c2c705560b241528447059e06c403488ee859f111c152880285930a8415542c786c626b2150c2a107f10b060398510855f111c634806d00e606c2154c2bf1a850a9e39e86dd00fe1c32152c43d013d0a5e15f8296854308546f4429f86ae12ea14bc2a316650a3e15f82c114990a2e17e8436850f281c2458a6a850315fc571810884e70a8c07742718c96288a135c30b0e61025e04b8a4082cf0d5c0b3410985462f3c6f640c78212031c60d426985461f12133cc8305a208f2061c4130185099613282d10129093e151845a846f28e423f8a2484672574245848113dd08760f8806f0189086e0fe8e34841b144c11941ff8ff6073c3e441dd828231e20eac407041906ee20583e882c70fc41ad413783ae363a083c8071b19018e031804880af015c02440138026012200bc017009101060e781dc802301540a285230a62156428a8011008200f45ca850302c6041c0ff813707a105ce15f8aea822b113420b8401022a33a41f882a5058d04561958237058d03d6204833319ae10040ea8d5d09de384c5de40f3888a0982060c7b10c820fac3db40bd88f60982024c0490de1024e0498920810b26f42238a5c8093030402487ca80f327143c54049817a05cc06080f50092021408a80f30002) (ReplayFast.packedGroup 6 0x40288e168053090c2d98af115862b1c1fc852701b203740948abf020203fc0a181e10c4609040338192801b006c0b7802315862b1c00780b901ce0034014802b054200b40008040805b0fe42b0839d062e0c6418d833b05962d62015cac3158e02e429b825d00560a9c09a8d47009e2e1c3e6808703fd00ae1ce845f0056372c2268d47170e1f32014c00d003605bc0118ac3158e003c05c82a1005a00a40198075000209b455986aa805b006c0b7800d0046003c29b825d1b9616a40198153010e1a32006c01b02de008c00680af0d5200040168b8704c2022a016cb150f890036007801b02de008c05781ab007200345be80691b962b0c56380b9157e14cc387802d144100366e5800d15862b1c05c85a9025205040308b4f00a61d9c50d400d80220032011c16f017202d4021800f02de02e400d802300ba07ac02e82ef00f501761ce802504be06aa011c0430002008c00d816f01721aa412f802506fe01740cc82a907850176630831b14322b5c3e540238086003c00d816f00ba02e4011807500f7000405c868d00f6040c1ec850e80f7338c33a402380460e740008079804a01de12f813680bb02e402e8b7d00d200040ad8d8480bb02e403b813903320f0402e8d7680ef0004351805d018d010e007816f0172006c0218077015a04d403c807b11ee140c2af807f0b8e021c2018411069a064203dcd490fe501e602182291a7a02e405681350b8e01e40948c31186608c42ae818b06962bc41f2833680f3171c0a081470322113416c8ca1082e119c17c809080ef003c0b7801b00ee02640218083017201e447b823b00f6054c0348087019e361203dc07b0cd902660b7801b001e010c03b8083026a02e41ce845f0632113419d8cdd1aee34041e1408381721cf437b84830e760fcc29c407790ce05bc00d800f00ee010c0088033001a01a403dc13501721674630880b0636054c12e85d080ef1bdc05c873d09061cec02185390fd60e7464780eb036233641a1825704ba125c6698732808701ec03b88670106026409a80430a9a15242bf8ae3158e042428187c481331cbc36e8145024a372c126408381ce020c09a8099047609a459d40998c8631f435182bf05cd020e39786350dba0afc5cb407f9522122451a407790ce1f5c4338011001a02e40308053026a010c2a685490afe2b8c56381090f75014e397873d09aa1cda021c1350172333c6ac80dd01fa061c02182a300ce01dc5d240438332285c1bd8435195e0f8c13d834f01990036114800c808331f43588c4f0cd9003e021801b02de020c00783f90afe014c0b7801b0106010c0d9800e80571b746e58b86801f2b0c56380b90022003c020813508b61cf436e802b00fe1c346478240808316cc5788b8701b500ae2d98af107f215fc39c86f7031e30ec725832518ea34cc07e8daf0e65003e08a800f01720104019802b0482351c0c440418b662bc45618ac7013204d402780dd0082358a04cc6f700d209b2041c04302de02e405488c901e621bc23e886a80a70c7468b81aa8087006c029816f008616d400086a90206097c63340438b662bc40e880830b6a2ad45618ac707f22b8c2978561028a2e1c15f81731aca2fac5888b951bca316c099813100860eb41e5825b04b207ec0d786110c1e15d2041c5b315e20fe4293873500ce00b2029c08302dd00ae5618ac707f2149c16c8ca1053a2d6404c81350056014c09440998ba61d4a03ac2ef0195016618c831706760c6c1d0402d8b662bc45618ac707f22b8c293813516f2311c151802b005a371c0278b9f01ba03fc15d805901320ebc0f285170155019e09a82a3005a01d406e401b93f6282c00886f10036019c433806d00d2289447383090012001408a406780ce006c50c886700da0984512401b80ce004400d86f1013601ec00886f10172039c04180f50612002466b844d0d1a372c09d829102ba17fa04dc0110de202e405a806700221bc405c808306662b8408c8c61143d020e05c8b0880cf1f2c00dc01b00ce05d4041865080f701ec5124083944a01ec69e806d000a014432b407b8172026a033c01100360c82028c1030b6a05b42a98acb00a1006e05f808313f6004466b83330812006c01a81648037335c5de83d308120ccc008801b0de202e403383a909e217a41dc84a1085e11445c5406788120ccc3f5807b023a09e41f88c5700cd01ee00886f101721024073807a80370484004853d0035032e2268cd905b232840438d0b07220e1c06588f3065a0c5470984ee80bb00043f580bb1c8a0d441a2822700ba0b82030c7eb011202ec1ca820f044e0184170416581ea0ffc226817906a6011a08ec3d30845020e05f8011023a12e449489ff0b7a153c0b284790206020a0b2c01112522c8c42e411d817e00140b780090172232408ac5bd0a9e045409a8b9f0d1d04560088635031e18a2028c1a103b9006e00280890176006c1c58e4506220d1411382e1059a058c57c817700a208fc10883fb07fa118a05fc16b017e0472043c403010d02fe2b2800504de002400881150de200d43468c6106ae33746b683750656316405f821b09fe05941ff84bb0342170a0b5c16b032b02e40b7c0110de105ae4fd800502b731841ab8cdd1ada056a0b2c19f033a04ec388818f0e1e372c300416180d6229a09bc6af09061ac208fc40b032a)))) (q (q (ReplayFast.packedGroup 6 0xb620a802d00e5043e44888850e02198421888a882170bf423b407b805a101c0898415020a36e403d817081b30fc4265402d880e00b46488db918e5025e35189f501b22182026c00901161dac026809700a503d606a84570be500de1bf80aa805b044420a80368047008c01640218906008200dcc03003503be530869a807301bc006401980720062075c0ef001900a60088029123502165048a0f0e5a28444f98a05095611ec04240c1821e1c5a05ec06b0de5028620a811304a234ac21b409584a224dc21b4085854601d2026c37d0012022c3b58047017a01ac0b38978808f00243b582850116007c05e884306ae337441880a106fe1204460883e806f324421b4009801603d402380c1001204644b84009809a011c5de803709a20ccc00485e9157a0c5a004c0c101ea013414e8bbd0012001466b837f012a163c29283450d6a058c37880eb0e361a043b580850bc103ae07a801f001a269407587ac81eb002c0048363009a0a740238037039e335c1bf806b10562b9444940c186660302026c33300160134060cc61002501365de8333081208fc66b804d04ee17d43f58b7d00de25cc0068da4809b2ef466b83d30666102411f801f0aca00140058047067600dc268853f04fa13c47028b830de2013407a8119001a269407580c081eb007c00586f1008e00dc245806b018e224444280eb0ef101361998cd70aca00dc268804709e22ef4204823f04fa0f4c00f853f1c0a2e0c0a6804d0ed5011e01b84d1066603d42268cd7008e042a08cc00d134d042e6308178808f00dc26880f5008e0ffc1a94037806e0ccc630804f8016004a01bc03702162672023c4090666011c07a4037821600141cd801f006e00d40058049029a01360758986806f00241998bcb003e002c66b83150b922df419d804d0bea09dc6308013130e00dc042804f08662ffa026c40900162f64199823f0b920acc66b828d009a2f2c630801302820a741bf8b7d0de2053404280950b2e1454048829a82170ccc008810b179602e401b410b82160014152410b82de042c08ac10301b5042e00689b4821300344b7410180121bca012c2bf0201005e12f8024801b005c0064107802e05ca059c017016502f600b80bc8203005c6a140ff802e098a07ec01704c103ee00b8d3481e7005c29b40f1802e340a077c0170f6903ae00b8ae081cf005c56840db802e05ea06cc017168d035e00b80ee81ab005c5f540cf802e311a066c017186d032e00b8abe818f005c57940c5802e2b2205fc0170bc502d600b8ada815f005c38340ad802e2d62055c01715d502a600b8aee813f005c1e3409b802e16f204cc0171585025600b82888127005c26e4091802e04a2047c0170259022e4bb806b1081021e00b8364810b0cfc4b24083802e02ba03fc017169501ee1f884cb18e5019e0248113082a019c03d407d802e0fe203dc0f7176a0ad47138d71020901d600b8b2c80e704440df80e480db005c2da4069803e1f0c008876b00ce00d400587c1078600ec3e4405d8ef601ac3e54043806a041a020c2390f9d006e00d8318806b007c693805d006a010426d8bd904a5010602e8bd90082007c034806d008601cc64980170092350c001864280e701a4256406d8fda121c3e2404380d2010c02e806d090e1f3425487c080db01743ee84a9100101a6020804900cf000c0e4405d808203b408687ca80872c3c0f14041832a1daa01dc01704e900e60a8821303be069420d82130aee03e201acdf70f99006600c804880632d3c64c81d8805b042c1a281fc802f00c400b84470082010c0164031807601040188049001601740338035008200e403980f11019017601d806700ba010401c8035144a01a452883b111f101a6018800b0091019e00b82af00bb010401d803100920174206820680bb017421e8035008200e4042809f043900d600b803500d229ba01ac01700820b440478035130e106c589810d141500ee020816917b2019c04a4017802e00ec6468069803e0994033c073190500ee020801700760b4401a8961083603544d2403b808205a416889ca802f00ec02e80390082019c00b89bb0762355404a841b00d1005e033805d0016005a034c0d51351019e020803512c901765ec804180ba0104033844912c9019e020898a80c3055c5f284e080bb08f453b81b5153d010654f80110081014e4bd806b108900d6008803480a300444b8801101f5013e0348652807300e4021c011007600d4020c0b9012500ee54f843d008200ec1a082170189010601d81c1164100ee22388b3153e111c21e806900da031410b8a96807300e401d804102d200c4024800300820b2434b404180720104021807d01d9010e01c804300060122020c039008601240018040808700ec01c803100822f64001801680831a5c22186d6807700e4718800300ad00e64b280390892053201cc965088e00b62a0899d17b22652015c0b9005300444e6402385aa0e6465b4021888e00842de81a3039e14542b480d719a90086223800c80370e4c105400d996604fc006400f873a0862006ca0b003605bc0078023001a008401485b5156a0fe42908561000200ac160806d00761dba015c6a500761f1a014c241026a2e1c15640218056123c0148ac3158e02e412081351a8e04a40108188805300a4311811b055900a6014802b9a7a) (q (ReplayFast.packedGroup 6 0xe401b805300760534557800112f100ee15180d7133500de01b81d3000200344b9805707b628ec24180c502822f9401d8a2e807b00044d6403780023692019c0b30e8900c604b8a1c805700040844029800225ca013c001001900960038003056a2f941a883450102089c57c825102ee0bcc025402381220f74563804501310086001800b07da0fbc13f847704a100560a7815503bd00465ec8a64800b102c103400180d6007c4438005132e0004035801506fe0e7c0108023004a004400580030392039c439887b004e21f2008c011001620ca012c06b0002265c0028021002a0e7c1bf8011004a0144029883f09162302012c06b0002265c0028021004600541cf837f0006072445d8025112e225444c84f5039e02fa012c06b11760004003802505461c2c3848705004f0af41aa40258002001c002806b003e02bc068810f0b2e2f9428a81411392079a011c855109a001c00580031092008c40b86548043265c00a839f06fe0014000806b00c6030c010884d000e002c01180a8804300040088dcd004201ac4cb8015073e0014000806301860e54109800702a2000c0e4807909fa134c0a08be50062119410a80f30c7d008603580270001005600080111b9a01ac0008005132e001c0058003002a018c18c8089067601740108385013e161c01180d310f60a8c382402390920a8c37a4021909a21cc37e88950712197200ac0010006002c4cb8007000a007c010801500be0b8c28d40158002000c003806b021a001466e801f002a019c243807d0ac22f2403240218002000c0058997000e01ac086800519ba106c58982131176311405b80bb19821dec04c85930042197432c863305460352010c07d0ac2008402a86fd17be1be2010c0990a5a00fc01e82b9057e0504439821508d9005644b870910fa19a414b8780800b01ac00f888700d6265c5ec839d19ba22ec01980010006002c0028017004a18fc334866b0caa088c332400580222124419865910fe1dc40e780c51076050443d8be5196e21dc15c80fe800301bc2e0806b003e00040028825002a004c4458835017200844464015803e00040358825000a33741cf888d039e00540248773106a05140774015803e33741ce8881073e0dfc09c815b0df6368408840058406000602b801500520054011806b01b6040c0008655000a2122012c44d0159000600a8023005600041ce8cdd03ae01f42b0857f00b1000601180db020600540158069028201ac32a885b109a000424586f501320a8c067859301aa0ae45a7876c8047005402b8dc2802b01ac086805700d2050400a881f006e1dac0a58025191e0e746c38cdd0bbe20fc226862b004602b4419402580d2015c00a814100d6207c01b876b02960534020876b00d620fc3298025009a20ca020c057002a01a40a0806b103e00dc3b5814d0082010c0d68053008e2682021c2bf054603d460e40418002005402b80bc806f01ac5a7808f0572022c0388481031a014c0e181011066021c32980010de50056034807f008201c401986f102822d3c15c81d900d6036c08180e90086052405d807d0ac2092419d8ddd002a089436580370149010e240818d0126026a020c1450de2010c02080db0136063407480938a9e15a406e8127030901fe034814100fe023e3f5820f169e07646f982f480ff01a40a2806b0de2036c081863f032a1bc4034814500d61e0c00081ad0db501a6034808f00fe032471d407f80d201ac04980090de202e4047885b1092122c01d807f10a2068c4058858811f03ac0c181811572023a049c06900d6041c410802b10b608cc063885100fe02640d0817f034617ac42c8cdd08220a7c1bf84f30125041e034806b032a030c07540698192015c035881f105e01ac329806b00021bcc09a80690aba2b1c57880dd02fa0262064c10700ae01ac417810700ae01ac0778047039a20ca023cbd9029a2f2c1cf80c9008d041e08a86f081df134c0f340798022014c0e4842d00d6007c446806b00f2039e005887e80f3001c335870b04be085403a80ad05462262034c1350121018e004801f00d2103c5d4811b0032001c089800317ca0ac42dd8ce70282118422e8063025e07d412881bb04ae0c6c03c80e700d6224c3318703110e1dec02a82a3057e17ba073c9ad058a024203cc0090ae601a46318009023600640898ce703e6001c2dd8be508e6050400f80e7014e0dfc03c884910ba21c443f8771039e388a03cc00900d627ea034c01100d217c40778069081600240e38019042603b40038003043e065c63284a519d60c6c1988ce7020e01746528e4506760ed400f82190006007c03c806f102617b430b407980f203ce07e83f501e5041e0ac8c871ada076c47a40ef801201a447840e7801223c2034c40b0012001c08d801901da000c10f8197039231942528b4103ee07b470080a706fe01a407785730012039c07dc01f1495039e083805c80d3001c08d8019032e087c2058003039231945a081f7094a03b40f680a706fe380418d801f00d2066407383f514c901a600f811d0c921fd4034838d01f5047608e80f10e85047615f8b7302c228ba08dc0111b990466089840b0246092c1b8837a8213007c08489a4805300a44874111803e0014438406d8b0a01b2056c06d15962d9c315839d05720a741248c05015901ce0d281a903bd) (ReplayFast.packedGroup 5 0x10401840159192026c28a80010122007c4d589a51366211c4d1803913610036004841b0026003406f80f8801b004c0718013000a002407688c90836000c0db819b03de30045d781870802081c003800b192e037c0ac845d020a006c1bf8017062a0c6c006801501560004018400d803e003401980f101f5005e00f833b0102005c051821880370024103801f0632029c19d8219002f004c002800901da232403680158026001400480ed1192000c000812b0061003e0008084800b00240028062801b007c5324009801a00044b98009002e0ad402b40098052005c00f805700120114005801518e60754629800e802b0c042628d22801f000c639804b04fd002602b8017011a002409184c30231002600b800f0002002402b80030226101c20a81a1003e005400d8bd9003a00f4010811f17b6339c64b8d7104a20284023843705e212f424f8295062a0e7419d805d0d1a08b416188ed0b3a1622010c01700ae044c20a8e2501ed007600380568037005c0078001002a02342288035003e324c02b80030226101c20a803d004200ec22a814b173604bc08f8bdb19ce325c6b88251086e095c00e849f1aae006c18b8bcb013a0cec1bf80b510250086004800f0002157c28a8acb024a09144fa825f0d45005600f801700ae044c2038117005a2f940a080150042339c0f481f303ea00940978e0103760c6418d837f00562f640078001007a02442b180570006012434686a3057a008a024c00f001215fc68b88f0805700f400b805717ca05040048003001e0004478809107b2158c2bf80cb00ee08ba007c00f009200ac00b82b5002501261ed802a801f00ac1ed802b002e0114004802b002e01140468013082a007c0078047182e325c62f40478226000c20384150129003e00f802b002e004c0898045082a012c0238221000e03dc2d88bdb093e0c5c007802b002e023400f8451073e0862023c0170056004c02280470091012e0898407082a0a2c6394049803e00ac00b80130226101c0728007027a2f94104847302be380410c4047832e01ca022c0130226101c20a807b01822f6c0db8105008a036423b4045820a042c21d4017802e010e00f80011415010607e87ca802f005c014800b00ad005e00b803f800227ea01dc001146d00e612e80cd0afe31d200bc0170072000400387348073015c01440178052015c0008037145e239c51b8039073a000c00b86a8807308a47018b39143100a6014800d800200344d64037806e00f401c8e20806f00dc5ec800100ae00ec01e82291432380c14080cd1472018c0018a37102e1aa201bc037000228f201dc03b07b6000451d403b807a))) (q (ReplayFast.packedGroup 3 0x2e00980050012106c00f800b16261034003800f001a00440008e0f002a01d41028083049e1a8a00ac0090836002c5898013081a00fa008caa7005d0036006800f8006004a006c00b001a007c008400d800e004c004841b00162c4c2068005003e0a140074007800e004a005c0130012106c0018017001603e40708206801700240098017089a002c003800d19860a640d382b6801b004c0038009002e0e7422680610036067c1c380b1000a347c2328141001a00640fc812f002600140058014803712d412a40178026001c00480170b76321c0ac88f500b631fa00bc013000e0014005801f001e004c00288c90002) (q (ReplayFast.packedGroup 1 0x44b983db0086001c001804f007d000e00980050012002c20385f91192000c000873504be08a401b88e7042a01d40568e028007004c00180010d51) (ReplayFast.packedGroup 0 0x155803d004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19561 : (runProg 6 (evenMask 217) (s19561,get4 s19561 0) p19561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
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
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h66 h67 h74 h75 h85 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19561 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z7168,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u32 Z1579 32),(R Z7695 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z5432⟩,⟨⟨(R u75 Z557 75),(R Z7257 u74 74),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1869,(R (R Z7808 u54 54) u118 118),Z1869,Z1869⟩,(R u49 Z2902 49),(R Z6807 u89 89)⟩,⟨⟨Z991,(R (R Z7480 u54 54) u118 118),Z991,Z991⟩,(R u112 Z2076 112),Z3262,(R Z6911 u74 74)⟩,⟨⟨(R u9 Z1270 9),Z7593,(R u9 Z1270 9),(R u9 Z1270 9)⟩,Z2312,Z3641,(R Z7051 u74 74)⟩⟩,⟨⟨⟨Z184,(R (R Z7203 u74 74) u85 85),Z184,Z184⟩,⟨(R u96 Z1649 96),(R Z7711 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2617 113),(R (R (R Z6215 u54 54) u74 74) u118 118)⟩,⟨⟨(R u9 Z637 9),(R Z7275 u74 74),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1929,Z7839,Z1929,Z1929⟩,(R Z2993 u121 121),(R Z6830 u89 89)⟩,⟨⟨Z1038,(R (R (R Z7507 u54 54) u85 85) u118 118),Z1038,Z1038⟩,Z2146,Z3357,Z6969⟩,⟨⟨Z1360,Z7632,Z1360,Z1360⟩,Z2341,Z3716,Z7094⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z7224 u74 74),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1765,(R Z7728 u89 89),Z1765,Z1765⟩,(R u49 Z2693 49),(R Z6736 u85 85)⟩,⟨⟨(R u75 Z768 75),Z7409,(R u75 Z768 75),(R u75 Z768 75)⟩,Z1993,Z3080,Z6854⟩,⟨⟨Z1148,Z7542,Z1148,Z1148⟩,Z2217,Z3465,Z7003⟩,⟨⟨(R u96 Z1451 96),(R Z7649 u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2387 112),Z3794,(R Z7118 u89 89)⟩⟩,⟨⟨⟨Z386,(R (R Z7240 u74 74) u89 89),Z386,Z386⟩,⟨Z1824,Z7768,Z1824,Z1824⟩,Z2829,(R Z6758 u74 74)⟩,⟨⟨(R u66 Z925 66),(R Z7435 u89 89),(R u66 Z925 66),(R u66 Z925 66)⟩,Z2023,Z3141,Z6893⟩,⟨⟨(R Z1200 u85 85),(R Z7569 u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u48 Z2248 48),Z3521,Z7031⟩,⟨⟨(R u32 Z1520 32),(R Z7669 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2436 112),Z3868,Z7139⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z7172,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u96 Z1603 96),(R Z7699 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2556 113),Z5491⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z7261 u74 74),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7813,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u49 Z2910 49),Z6816⟩,⟨⟨Z999,Z7485,Z999,Z999⟩,(R u9 Z2090 9),(R u112 (R u96 Z3306 96) 112),(R Z6915 u74 74)⟩,⟨⟨Z1312,Z7606,Z1312,Z1312⟩,Z2327,Z3647,(R Z7070 u85 85)⟩⟩,⟨⟨⟨Z247,(R Z7209 u74 74),Z247,Z247⟩,⟨Z1712,(R Z7715 u89 89),Z1712,Z1712⟩,(R (R Z2650 u50 50) u51 51),(R (R (R Z6514 u54 54) u89 89) u118 118)⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7279 u74 74),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1955,(R (R Z7848 u54 54) u118 118),Z1955,Z1955⟩,Z3018,(R (R (R Z6834 u54 54) u89 89) u118 118)⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7512 u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,Z2159,Z3380,(R Z6980 u85 85)⟩,⟨⟨(R u75 Z1403 75),(R (R Z7636 u85 85) u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,Z2345,Z3759,Z7105⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7228 u74 74) u85 85),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7732 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u49 Z2700 49),(R (R Z6743 u54 54) u118 118)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7414,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2007,Z3094,(R (R Z6858 u54 54) u118 118)⟩,⟨⟨Z1162,(R (R Z7547 u54 54) u118 118),Z1162,Z1162⟩,(R u75 Z2224 75),Z3491,(R (R Z7011 u54 54) u118 118)⟩,⟨⟨(R u96 Z1458 96),(R Z7654 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2402 48),Z3823,(R Z7122 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z7244 u74 74) u89 89),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1846,(R (R Z7777 u54 54) u118 118),Z1846,Z1846⟩,Z2837,(R Z6762 u74 74)⟩,⟨⟨Z941,(R Z7440 u89 89),Z941,Z941⟩,Z2028,(R Z3157 u121 121),Z6897⟩,⟨⟨(R u96 Z1232 96),(R Z7575 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2269 112),Z3561,(R Z7039 u74 74)⟩,⟨⟨(R u96 Z1547 96),(R (R (R Z7681 u54 54) u85 85) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2473 112),Z3875,Z7148⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7193 u74 74),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1607 96),(R Z7703 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2603 113),(R Z6059 u89 89)⟩,⟨⟨(R u75 Z600 75),(R Z7266 u74 74),(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1911,Z7822,Z1911,Z1911⟩,Z2958,(R Z6821 u85 85)⟩,⟨⟨Z1017,Z7491,Z1017,Z1017⟩,Z2110,Z3322,(R Z6948 u89 89)⟩,⟨⟨Z1327,Z7610,Z1327,Z1327⟩,Z2332,Z3663,Z7081⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R Z7216 u74 74) u89 89),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7719 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2669,Z6713⟩,⟨⟨(R Z719 u74 74),(R (R (R Z7285 u54 54) u74 74) u118 118),(R Z719 u74 74),(R Z719 u74 74)⟩,(R Z1973 u118 118),(R Z3025 u51 51),(R Z6838 u89 89)⟩,⟨⟨Z1096,(R Z7518 u89 89),Z1096,Z1096⟩,Z2168,Z3390,(R Z6985 u89 89)⟩,⟨⟨(R u32 Z1424 32),(R (R Z7640 u85 85) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2359 48),Z3764,(R Z7109 u85 85)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7232 u74 74) u85 85),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z7749 u54 54) u118 118),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R (R Z2731 u85 85) u118 118),(R Z6750 u74 74)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7422,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2015,Z3105,Z6867⟩,⟨⟨Z1181,Z7554,Z1181,Z1181⟩,(R u75 Z2228 75),Z3498,Z7018⟩,⟨⟨Z1485,(R Z7661 u85 85),Z1485,Z1485⟩,(R u48 Z2410 48),Z3831,(R Z7126 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R Z7248 u74 74),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1852,(R (R Z7790 u54 54) u118 118),Z1852,Z1852⟩,(R Z2864 u54 54),Z6787⟩,⟨⟨Z967,(R (R Z7448 u54 54) u118 118),Z967,Z967⟩,(R u112 Z2061 112),(R Z3210 u118 118),(R Z6903 u74 74)⟩,⟨⟨(R u96 Z1242 96),(R Z7580 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2279 112),Z3615,(R Z7043 u74 74)⟩,⟨⟨(R u96 Z1558 96),(R Z7687 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2481 112),Z4906,(R (R Z7153 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z180 66),(R (R (R Z7197 u54 54) u74 74) u118 118),(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u96 Z1644 96),(R (R (R Z7707 u54 54) u89 89) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2613 113),(R (R Z6189 u74 74) u89 89)⟩,⟨⟨(R u9 Z624 9),(R Z7271 u74 74),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7829,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z2968 u50 50),(R Z6825 u85 85)⟩,⟨⟨Z1023,Z7500,Z1023,Z1023⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3337,(R Z6959 u85 85)⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z7621,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2336,Z3703,(R (R Z7090 u54 54) u118 118)⟩⟩,⟨⟨⟨Z300,(R Z7220 u74 74),Z300,Z300⟩,⟨(R u66 Z1756 66),(R (R (R Z7724 u54 54) u89 89) u118 118),(R u66 Z1756 66),(R u66 Z1756 66)⟩,Z2677,Z6724⟩,⟨⟨(R Z747 u11 11),(R Z7291 u74 74),(R Z747 u11 11),(R Z747 u11 11)⟩,Z1977,(R Z3049 u121 121),Z6845⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z7526 u54 54) u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R Z2188 u74 74),Z3439,(R Z6989 u89 89)⟩,⟨⟨(R u96 Z1444 96),(R Z7644 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2377 112),Z3771,(R (R (R Z7113 u54 54) u85 85) u118 118)⟩⟩,⟨⟨⟨Z378,(R (R Z7236 u74 74) u85 85),Z378,Z378⟩,⟨Z1819,(R (R Z7759 u54 54) u118 118),Z1819,Z1819⟩,(R Z2813 u51 51),(R Z6754 u74 74)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7430 u85 85),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2019,Z3121,Z6883⟩,⟨⟨Z1193,Z7563,Z1193,Z1193⟩,(R u75 Z2233 75),Z3506,Z7024⟩,⟨⟨Z1508,(R Z7665 u85 85),Z1508,Z1508⟩,(R u112 Z2431 112),Z3852,(R (R Z7132 u54 54) u118 118)⟩⟩,⟨⟨⟨Z471,(R (R (R Z7252 u54 54) u74 74) u118 118),Z471,Z471⟩,⟨Z1858,(R (R Z7803 u54 54) u118 118),Z1858,Z1858⟩,(R Z2892 u118 118),Z6796⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z7469 u54 54) u118 118),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,(R u112 Z2070 112),Z3248,(R Z6907 u74 74)⟩,⟨⟨Z1250,(R Z7586 u89 89),Z1250,Z1250⟩,(R u112 Z2286 112),Z3632,(R Z7047 u74 74)⟩,⟨⟨Z1570,(R Z7691 u89 89),Z1570,Z1570⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z5095,Z7161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z7169,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u96 Z1599 96),(R Z7696 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2550 113),Z5436⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z7258 u74 74),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1870,(R (R Z7809 u54 54) u118 118),Z1870,Z1870⟩,(R u49 Z2904 49),Z6808⟩,⟨⟨Z992,(R (R Z7481 u54 54) u118 118),Z992,Z992⟩,Z2083,(R u48 (R u32 Z3274 32) 48),(R (R (R Z6912 u54 54) u74 74) u118 118)⟩,⟨⟨(R u9 Z1273 9),Z7594,(R u9 Z1273 9),(R u9 Z1273 9)⟩,Z2315,Z3642,(R Z7052 u74 74)⟩⟩,⟨⟨⟨Z185,(R (R Z7204 u74 74) u89 89),Z185,Z185⟩,⟨(R u96 Z1650 96),(R Z7712 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2626,(R (R (R Z6216 u54 54) u74 74) u118 118)⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z7276 u74 74),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1931,Z7842,Z1931,Z1931⟩,(R Z2994 u121 121),(R Z6831 u89 89)⟩,⟨⟨Z1039,(R Z7508 u85 85),Z1039,Z1039⟩,Z2150,Z3359,Z6970⟩,⟨⟨Z1375,(R (R Z7633 u85 85) u89 89),Z1375,Z1375⟩,Z2342,Z3741,(R Z7096 u89 89)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7225 u74 74),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7729 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u49 Z2694 49),(R Z6737 u89 89)⟩,⟨⟨Z774,Z7410,Z774,Z774⟩,Z1996,Z3081,Z6855⟩,⟨⟨Z1159,Z7544,Z1159,Z1159⟩,Z2218,Z3467,(R (R Z7004 u54 54) u118 118)⟩,⟨⟨(R u96 Z1452 96),(R Z7650 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2388 112),Z3799,(R Z7119 u89 89)⟩⟩,⟨⟨⟨Z400,(R (R Z7241 u74 74) u89 89),Z400,Z400⟩,⟨Z1828,Z7770,Z1828,Z1828⟩,Z2834,(R (R (R Z6759 u54 54) u74 74) u118 118)⟩,⟨⟨(R u66 Z929 66),(R Z7436 u89 89),(R u66 Z929 66),(R u66 Z929 66)⟩,Z2024,Z3145,Z6894⟩,⟨⟨(R u32 Z1212 32),(R Z7570 u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2253 48),Z3524,Z7032⟩,⟨⟨(R u32 Z1521 32),(R Z7672 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2437 112),Z3869,Z7145⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R Z7190 u74 74) u85 85),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u96 Z1604 96),(R (R (R Z7700 u54 54) u89 89) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2557 113),Z5492⟩,⟨⟨Z565,(R Z7263 u74 74),Z565,Z565⟩,⟨(R (R Z1897 u5 5) u33 33),Z7814,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u49 Z2911 49),(R (R Z6818 u85 85) u89 89)⟩,⟨⟨Z1005,Z7487,Z1005,Z1005⟩,(R u9 Z2093 9),(R u112 (R u96 Z3309 96) 112),(R Z6916 u74 74)⟩,⟨⟨Z1315,(R (R Z7607 u54 54) u118 118),Z1315,Z1315⟩,Z2328,Z3649,(R Z7071 u89 89)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R (R Z7210 u54 54) u74 74) u118 118),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7716 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R Z2651 u50 50) u51 51),(R (R (R Z6516 u54 54) u89 89) u118 118)⟩,⟨⟨Z694,(R Z7281 u74 74),Z694,Z694⟩,⟨Z1957,Z7850,Z1957,Z1957⟩,(R Z3020 u51 51),(R Z6835 u89 89)⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7514 u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,Z2164,Z3384,(R Z6982 u89 89)⟩,⟨⟨(R u75 Z1406 75),(R (R Z7637 u85 85) u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u48 Z2349 48),Z3761,Z7106⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7229 u74 74) u85 85),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1796,(R (R Z7736 u54 54) u118 118),Z1796,Z1796⟩,(R u113 Z2718 113),Z6744⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7418 u54 54) u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2010,Z3101,Z6860⟩,⟨⟨Z1164,Z7548,Z1164,Z1164⟩,(R u75 Z2225 75),Z3493,Z7015⟩,⟨⟨Z1466,(R (R (R Z7655 u54 54) u85 85) u118 118),Z1466,Z1466⟩,(R u48 Z2405 48),Z3824,(R (R (R Z7123 u54 54) u89 89) u118 118)⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),(R (R Z7245 u74 74) u89 89),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1847,Z7781,Z1847,Z1847⟩,Z2838,(R Z6763 u74 74)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7441 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u48 Z2047 48),(R Z3205 u118 118),Z6899⟩,⟨⟨(R u96 Z1235 96),(R Z7576 u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2273 112),Z3564,(R Z7040 u74 74)⟩,⟨⟨(R u96 Z1548 96),(R Z7682 u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2474 112),Z3881,Z7149⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7194 u74 74),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1608 96),(R Z7704 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2604 113),Z6137⟩,⟨⟨(R u75 Z601 75),(R (R (R Z7267 u54 54) u74 74) u118 118),(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R Z1918 u97 97),(R (R Z7823 u54 54) u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2959,(R Z6822 u85 85)⟩,⟨⟨Z1019,Z7493,Z1019,Z1019⟩,(R (R Z2130 u97 97) u121 121),Z3326,Z6952⟩,⟨⟨Z1330,Z7611,Z1330,Z1330⟩,Z2333,Z3665,(R Z7084 u89 89)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z7217 u74 74),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1749,(R Z7721 u89 89),Z1749,Z1749⟩,Z2673,(R Z6714 u74 74)⟩,⟨⟨(R Z720 u74 74),(R (R (R Z7286 u54 54) u74 74) u118 118),(R Z720 u74 74),(R Z720 u74 74)⟩,(R Z1974 u118 118),Z3035,Z6840⟩,⟨⟨Z1100,(R Z7520 u89 89),Z1100,Z1100⟩,Z2170,Z3395,(R Z6986 u89 89)⟩,⟨⟨(R u32 Z1425 32),(R (R Z7641 u85 85) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2360 48),Z3765,(R Z7110 u85 85)⟩⟩,⟨⟨⟨Z353,(R (R (R (R Z7233 u54 54) u74 74) u85 85) u118 118),Z353,Z353⟩,⟨(R (R Z1815 u67 67) u97 97),Z7755,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2787,(R Z6751 u74 74)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7423 u85 85) u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2016,Z3107,Z6868⟩,⟨⟨Z1184,Z7555,Z1184,Z1184⟩,Z2229,Z3500,Z7019⟩,⟨⟨Z1486,(R (R (R Z7662 u54 54) u85 85) u118 118),Z1486,Z1486⟩,(R u112 Z2428 112),Z3832,(R Z7127 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),(R Z7249 u74 74),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1853,Z7796,Z1853,Z1853⟩,(R Z2866 u54 54),(R (R Z6788 u54 54) u118 118)⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z7452,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R u112 Z2064 112),Z3211,(R Z6904 u74 74)⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7583 u54 54) u89 89) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2280 112),Z3618,(R Z7044 u74 74)⟩,⟨⟨(R u96 Z1559 96),(R Z7688 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2483 112),Z4953,Z7157⟩⟩⟩,⟨⟨⟨⟨(R u66 Z181 66),(R Z7200 u74 74),(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u96 Z1645 96),(R Z7708 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2614 113),(R (R Z6191 u74 74) u89 89)⟩,⟨⟨Z628,(R Z7272 u74 74),Z628,Z628⟩,⟨(R (R Z1923 u69 69) u97 97),Z7830,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z2970 u50 50),(R Z6826 u85 85)⟩,⟨⟨Z1024,(R (R Z7501 u85 85) u89 89),Z1024,Z1024⟩,Z2136,Z3339,(R Z6960 u89 89)⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z7625 u54 54) u118 118),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2338,Z3704,Z7091⟩⟩,⟨⟨⟨Z310,(R Z7221 u74 74),Z310,Z310⟩,⟨(R u66 Z1757 66),(R (R (R Z7725 u54 54) u89 89) u118 118),(R u66 Z1757 66),(R u66 Z1757 66)⟩,Z2678,Z6728⟩,⟨⟨(R u75 Z761 75),(R Z7292 u74 74),(R u75 Z761 75),(R u75 Z761 75)⟩,Z1978,(R Z3051 u121 121),Z6846⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z7533,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,Z2189,Z3455,(R Z6990 u89 89)⟩,⟨⟨(R u96 Z1445 96),(R Z7645 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2378 112),Z3773,(R Z7114 u85 85)⟩⟩,⟨⟨⟨Z382,(R (R Z7237 u74 74) u85 85),Z382,Z382⟩,⟨Z1820,(R (R Z7761 u54 54) u118 118),Z1820,Z1820⟩,Z2815,(R Z6755 u74 74)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7432 u85 85),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2020,Z3124,(R Z6884 u74 74)⟩,⟨⟨(R Z1196 u85 85),Z7566,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u75 Z2235 75),Z3515,Z7025⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z7666 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2432 112),Z3854,Z7133⟩⟩,⟨⟨⟨Z472,(R Z7253 u74 74),Z472,Z472⟩,⟨Z1863,Z7804,Z1863,Z1863⟩,(R u49 Z2895 49),Z6798⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z7474 u54 54) u118 118),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R u112 Z2071 112),Z3251,(R Z6908 u74 74)⟩,⟨⟨(R u9 Z1257 9),(R Z7587 u89 89),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u112 Z2287 112),Z3633,(R (R (R Z7048 u54 54) u74 74) u118 118)⟩,⟨⟨(R u32 Z1573 32),(R (R (R Z7692 u54 54) u89 89) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2506 113),Z5334,Z7162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z7170,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u96 Z1600 96),(R Z7697 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2551 113),Z5440⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z7259 u74 74),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1871,(R (R Z7811 u54 54) u118 118),Z1871,Z1871⟩,(R u49 Z2907 49),Z6810⟩,⟨⟨Z993,(R (R Z7482 u54 54) u118 118),Z993,Z993⟩,Z2084,(R u48 (R u32 Z3284 32) 48),(R Z6913 u74 74)⟩,⟨⟨(R Z1276 u17 17),Z7595,(R Z1276 u17 17),(R Z1276 u17 17)⟩,Z2318,Z3644,Z7068⟩⟩,⟨⟨⟨Z187,(R Z7206 u74 74),Z187,Z187⟩,⟨(R u96 Z1652 96),(R (R (R Z7713 u54 54) u89 89) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2628,(R Z6501 u89 89)⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z7277 u74 74),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1951,(R (R Z7845 u54 54) u118 118),Z1951,Z1951⟩,(R Z2996 u121 121),(R Z6832 u89 89)⟩,⟨⟨Z1041,(R Z7509 u85 85),Z1041,Z1041⟩,Z2156,Z3372,(R Z6975 u85 85)⟩,⟨⟨(R u75 Z1394 75),(R (R Z7634 u85 85) u89 89),(R u75 Z1394 75),(R u75 Z1394 75)⟩,Z2343,Z3756,Z7097⟩⟩,⟨⟨⟨Z335,(R Z7226 u74 74),Z335,Z335⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7730 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u49 Z2698 49),Z6738⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7411 u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2004,Z3086,Z6856⟩,⟨⟨Z1160,Z7545,Z1160,Z1160⟩,(R u75 Z2219 75),Z3488,Z7006⟩,⟨⟨(R u96 Z1456 96),(R Z7651 u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2389 112),Z3820,(R Z7120 u89 89)⟩⟩,⟨⟨⟨Z401,(R (R Z7242 u74 74) u89 89),Z401,Z401⟩,⟨Z1834,(R (R Z7771 u54 54) u118 118),Z1834,Z1834⟩,Z2835,(R Z6760 u74 74)⟩,⟨⟨(R Z931 u81 81),(R Z7438 u89 89),(R Z931 u81 81),(R Z931 u81 81)⟩,Z2025,(R Z3152 u121 121),Z6895⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7573 u54 54) u85 85) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2255 48),Z3525,Z7036⟩,⟨⟨(R u32 Z1531 32),(R Z7674 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2471 48),Z3871,Z7146⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u74 74),(R (R Z7191 u74 74) u89 89),(R (R u66 Z87 66) u74 74),(R (R u66 Z87 66) u74 74)⟩,⟨(R u96 Z1605 96),(R Z7701 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2558 113),Z5506⟩,⟨⟨(R Z588 u11 11),(R Z7264 u74 74),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1899,Z7816,Z1899,Z1899⟩,(R u49 Z2913 49),(R Z6819 u85 85)⟩,⟨⟨Z1014,Z7488,Z1014,Z1014⟩,(R u9 Z2096 9),(R u112 (R u96 Z3310 96) 112),(R Z6935 u89 89)⟩,⟨⟨Z1316,Z7608,Z1316,Z1316⟩,Z2329,Z3651,Z7078⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7211 u74 74),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7717 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R (R Z2652 u50 50) u51 51),Z6645⟩,⟨⟨Z705,(R (R (R Z7283 u54 54) u74 74) u118 118),Z705,Z705⟩,⟨Z1959,Z7851,Z1959,Z1959⟩,(R Z3021 u51 51),(R Z6836 u89 89)⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z7515 u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z2165,Z3385,(R Z6983 u89 89)⟩,⟨⟨(R Z1408 u89 89),(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2350 48),Z3762,(R (R Z7107 u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7230 u74 74) u85 85),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1808,Z7737,Z1808,Z1808⟩,(R u113 Z2719 113),Z6747⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7419,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2013,Z3103,Z6861⟩,⟨⟨Z1167,Z7551,Z1167,Z1167⟩,Z2226,Z3495,Z7016⟩,⟨⟨Z1483,(R Z7659 u85 85),Z1483,Z1483⟩,(R u48 Z2406 48),Z3825,(R Z7124 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),(R (R Z7246 u74 74) u89 89),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1850,Z7783,Z1850,Z1850⟩,Z2839,(R Z6782 u89 89)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7442 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u48 Z2050 48),(R Z3206 u118 118),Z6900⟩,⟨⟨(R u96 Z1236 96),(R Z7578 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2274 112),Z3591,(R (R Z7041 u74 74) u85 85)⟩,⟨⟨(R u96 Z1549 96),(R Z7683 u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2477 112),Z3885,Z7150⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),(R Z7195 u74 74),(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u32 Z1642 32),(R Z7705 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2605 113),Z6139⟩,⟨⟨(R Z617 u74 74),(R Z7268 u74 74),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7825 u54 54) u118 118),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2962,(R Z6823 u85 85)⟩,⟨⟨Z1021,Z7497,Z1021,Z1021⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3328,(R (R Z6954 u54 54) u118 118)⟩,⟨⟨Z1348,(R (R Z7613 u54 54) u118 118),Z1348,Z1348⟩,Z2334,Z3668,Z7087⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z7218 u74 74),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u66 Z1751 66),(R Z7722 u89 89),(R u66 Z1751 66),(R u66 Z1751 66)⟩,Z2675,(R Z6720 u89 89)⟩,⟨⟨(R Z723 u74 74),(R Z7288 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,(R Z1975 u118 118),Z3044,Z6842⟩,⟨⟨Z1101,(R Z7521 u89 89),Z1101,Z1101⟩,Z2176,Z3397,(R (R (R Z6987 u54 54) u89 89) u118 118)⟩,⟨⟨(R u32 Z1432 32),(R (R Z7642 u85 85) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2375 112),Z3767,(R Z7111 u85 85)⟩⟩,⟨⟨⟨Z354,(R (R Z7234 u74 74) u85 85),Z354,Z354⟩,⟨(R (R Z1817 u67 67) u97 97),Z7756,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2790,(R (R Z6752 u74 74) u85 85)⟩,⟨⟨Z883,(R Z7424 u85 85),Z883,Z883⟩,Z2017,Z3117,Z6870⟩,⟨⟨Z1191,Z7556,Z1191,Z1191⟩,(R u75 Z2230 75),Z3501,Z7020⟩,⟨⟨Z1489,(R Z7663 u85 85),Z1489,Z1489⟩,(R u112 Z2429 112),Z3842,Z7130⟩⟩,⟨⟨⟨(R u9 Z465 9),(R Z7250 u74 74),(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1854,(R (R Z7798 u54 54) u118 118),Z1854,Z1854⟩,(R Z2887 u118 118),Z6792⟩,⟨⟨(R Z984 u81 81),Z7455,(R Z984 u81 81),(R Z984 u81 81)⟩,(R u112 Z2065 112),Z3222,(R (R Z6905 u74 74) u85 85)⟩,⟨⟨(R u96 Z1245 96),(R Z7584 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2281 112),Z3619,(R Z7045 u74 74)⟩,⟨⟨(R u96 Z1560 96),(R Z7689 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2487 112),Z4959,(R (R Z7158 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z182 66),(R Z7201 u74 74),(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u96 Z1646 96),(R Z7709 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2615 113),(R Z6206 u74 74)⟩,⟨⟨(R u9 Z630 9),(R (R (R Z7273 u54 54) u74 74) u118 118),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1924,Z7831,Z1924,Z1924⟩,Z2986,(R Z6827 u85 85)⟩,⟨⟨Z1025,(R Z7504 u85 85),Z1025,Z1025⟩,Z2144,Z3351,(R (R Z6966 u54 54) u118 118)⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R (R Z7626 u54 54) u118 118),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2339,Z3708,Z7092⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R (R Z7222 u54 54) u74 74) u118 118),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u66 Z1758 66),(R (R (R Z7726 u54 54) u89 89) u118 118),(R u66 Z1758 66),(R u66 Z1758 66)⟩,Z2681,Z6729⟩,⟨⟨Z765,Z7398,Z765,Z765⟩,Z1989,Z3052,Z6848⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7540,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2203,Z3458,(R Z6991 u89 89)⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7647 u54 54) u85 85) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2385 112),Z3774,(R Z7115 u85 85)⟩⟩,⟨⟨⟨Z383,(R (R Z7238 u74 74) u89 89),Z383,Z383⟩,⟨Z1821,(R (R Z7762 u54 54) u118 118),Z1821,Z1821⟩,Z2817,(R Z6756 u74 74)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7433 u85 85),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2021,Z3131,(R Z6890 u89 89)⟩,⟨⟨(R Z1197 u85 85),(R (R Z7567 u85 85) u89 89),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2236,Z3517,(R (R Z7027 u54 54) u118 118)⟩,⟨⟨(R (R Z1517 u85 85) u89 89),(R Z7667 u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2433 112),Z3855,Z7135⟩⟩,⟨⟨⟨Z475,(R Z7255 u74 74),Z475,Z475⟩,⟨Z1865,Z7805,Z1865,Z1865⟩,(R u49 Z2898 49),Z6803⟩,⟨⟨Z989,Z7477,Z989,Z989⟩,(R u112 Z2073 112),Z3260,(R Z6909 u74 74)⟩,⟨⟨(R u9 Z1264 9),Z7591,(R u9 Z1264 9),(R u9 Z1264 9)⟩,Z2292,Z3635,(R Z7049 u74 74)⟩,⟨⟨(R u32 Z1575 32),(R Z7693 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2507 113),Z5335,(R (R Z7165 u54 54) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z7171,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u96 Z1602 96),(R Z7698 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2552 113),Z5441⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R (R Z7260 u54 54) u74 74) u118 118),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7812,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u49 Z2908 49),Z6814⟩,⟨⟨Z997,Z7484,Z997,Z997⟩,(R u9 Z2087 9),(R u112 (R u96 Z3300 96) 112),(R Z6914 u74 74)⟩,⟨⟨Z1307,(R (R Z7600 u54 54) u118 118),Z1307,Z1307⟩,Z2326,Z3645,Z7069⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z7208 u74 74),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1658 96),(R Z7714 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2648,(R Z6503 u89 89)⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R Z7278 u54 54) u74 74) u118 118),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1954,(R (R Z7846 u54 54) u118 118),Z1954,Z1954⟩,(R Z2997 u121 121),(R Z6833 u89 89)⟩,⟨⟨Z1044,(R Z7510 u85 85),Z1044,Z1044⟩,Z2158,Z3378,(R Z6979 u85 85)⟩,⟨⟨Z1395,(R (R Z7635 u85 85) u89 89),Z1395,Z1395⟩,Z2344,Z3758,Z7099⟩⟩,⟨⟨⟨Z346,(R (R (R Z7227 u74 74) u85 85) u89 89),Z346,Z346⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7731 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u49 Z2699 49),Z6740⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7412 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2006,Z3092,Z6857⟩,⟨⟨Z1161,Z7546,Z1161,Z1161⟩,Z2223,Z3489,Z7007⟩,⟨⟨(R u96 Z1457 96),(R Z7652 u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2390 112),Z3821,(R Z7121 u89 89)⟩⟩,⟨⟨⟨Z405,(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118),Z405,Z405⟩,⟨Z1845,Z7775,Z1845,Z1845⟩,Z2836,(R Z6761 u74 74)⟩,⟨⟨Z936,(R (R (R Z7439 u54 54) u89 89) u118 118),Z936,Z936⟩,Z2027,(R Z3156 u121 121),(R (R Z6896 u54 54) u118 118)⟩,⟨⟨(R u96 Z1229 96),(R Z7574 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2261 48),Z3559,(R Z7038 u74 74)⟩,⟨⟨(R u96 Z1546 96),(R (R (R Z7678 u54 54) u85 85) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2472 112),Z3872,(R (R Z7147 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z7192 u74 74),Z141,Z141⟩,⟨(R u96 Z1606 96),(R Z7702 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2602 113),(R Z6057 u89 89)⟩,⟨⟨(R u75 Z599 75),(R Z7265 u74 74),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1905,Z7817,Z1905,Z1905⟩,Z2946,(R Z6820 u85 85)⟩,⟨⟨Z1016,(R Z7489 u85 85),Z1016,Z1016⟩,(R Z2104 u33 33),Z3320,Z6945⟩,⟨⟨Z1317,Z7609,Z1317,Z1317⟩,Z2330,Z3661,Z7080⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R Z7215 u74 74) u85 85),(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z7718 u54 54) u89 89) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2662,Z6647⟩,⟨⟨Z706,(R (R (R Z7284 u54 54) u74 74) u118 118),Z706,Z706⟩,⟨(R Z1971 u118 118),Z7852,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z3023 u51 51),(R Z6837 u89 89)⟩,⟨⟨Z1095,(R (R (R Z7517 u54 54) u89 89) u118 118),Z1095,Z1095⟩,Z2167,Z3388,(R Z6984 u89 89)⟩,⟨⟨(R u32 Z1418 32),(R (R Z7639 u85 85) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2352 48),Z3763,(R Z7108 u85 85)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z7231 u74 74) u85 85),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7743 u54 54) u118 118),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R u113 Z2724 113),(R Z6749 u74 74)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7421,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2014,Z3104,(R (R Z6864 u54 54) u118 118)⟩,⟨⟨Z1180,Z7553,Z1180,Z1180⟩,Z2227,Z3496,(R (R Z7017 u54 54) u118 118)⟩,⟨⟨Z1484,(R Z7660 u85 85),Z1484,Z1484⟩,(R u48 Z2409 48),Z3829,(R Z7125 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z7247 u74 74) u89 89),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1851,(R (R Z7787 u54 54) u118 118),Z1851,Z1851⟩,Z2840,Z6784⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7443 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2058 112),(R Z3208 u118 118),(R Z6902 u74 74)⟩,⟨⟨(R u96 Z1238 96),(R Z7579 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2275 112),Z3613,(R (R Z7042 u74 74) u89 89)⟩,⟨⟨(R u96 Z1557 96),(R Z7686 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2478 112),Z4868,Z7151⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),(R Z7196 u74 74),(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u96 Z1643 96),(R Z7706 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2612 113),(R Z6174 u74 74)⟩,⟨⟨Z618,(R Z7270 u74 74),Z618,Z618⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7826 u54 54) u118 118),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2965,(R (R (R Z6824 u54 54) u85 85) u118 118)⟩,⟨⟨Z1022,Z7499,Z1022,Z1022⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3335,Z6956⟩,⟨⟨Z1351,Z7619,Z1351,Z1351⟩,Z2335,Z3670,Z7088⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z7219 u74 74),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1755,(R (R (R Z7723 u54 54) u89 89) u118 118),Z1755,Z1755⟩,Z2676,Z6722⟩,⟨⟨Z724,(R Z7289 u74 74),Z724,Z724⟩,(R Z1976 u118 118),(R Z3046 u121 121),(R (R Z6843 u54 54) u118 118)⟩,⟨⟨Z1103,Z7525,Z1103,Z1103⟩,(R Z2184 u74 74),Z3436,(R Z6988 u89 89)⟩,⟨⟨(R u96 Z1440 96),(R Z7643 u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2376 112),Z3769,(R Z7112 u85 85)⟩⟩,⟨⟨⟨Z377,(R (R Z7235 u74 74) u85 85),Z377,Z377⟩,⟨Z1818,Z7757,Z1818,Z1818⟩,(R Z2810 u51 51),(R (R Z6753 u74 74) u89 89)⟩,⟨⟨Z894,(R (R (R Z7429 u54 54) u85 85) u118 118),Z894,Z894⟩,Z2018,Z3118,(R (R Z6874 u54 54) u118 118)⟩,⟨⟨Z1192,Z7561,Z1192,Z1192⟩,(R u75 Z2231 75),Z3505,Z7021⟩,⟨⟨Z1502,(R Z7664 u85 85),Z1502,Z1502⟩,(R u112 Z2430 112),Z3847,Z7131⟩⟩,⟨⟨⟨(R u9 Z469 9),(R Z7251 u74 74),(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1856,Z7802,Z1856,Z1856⟩,(R Z2890 u118 118),(R Z6794 u85 85)⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z7457,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R u112 Z2067 112),Z3235,(R (R Z6906 u74 74) u89 89)⟩,⟨⟨(R u96 Z1247 96),(R Z7585 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2285 112),Z3620,(R Z7046 u74 74)⟩,⟨⟨(R u96 Z1561 96),(R Z7690 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u49 Z2499 49),Z5089,Z7159⟩⟩⟩,⟨⟨⟨⟨(R u66 Z183 66),(R Z7202 u74 74),(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u96 Z1648 96),(R Z7710 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2616 113),(R (R (R Z6213 u54 54) u74 74) u118 118)⟩,⟨⟨(R u9 Z631 9),(R Z7274 u74 74),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1925,Z7832,Z1925,Z1925⟩,Z2988,(R Z6829 u89 89)⟩,⟨⟨Z1030,(R Z7506 u85 85),Z1030,Z1030⟩,Z2145,Z3352,Z6968⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z7629,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2340,Z3715,Z7093⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z7223 u74 74),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1759 u97 97),(R Z7727 u89 89),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2692 49),(R Z6731 u74 74)⟩,⟨⟨(R u75 Z767 75),Z7402,(R u75 Z767 75),(R u75 Z767 75)⟩,Z1990,Z3054,Z6849⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R (R Z7541 u54 54) u118 118),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R Z2212 u11 11),Z3462,(R (R Z6996 u54 54) u118 118)⟩,⟨⟨(R u96 Z1450 96),(R Z7648 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2386 112),Z3793,(R Z7117 u85 85)⟩⟩,⟨⟨⟨Z385,(R (R Z7239 u74 74) u89 89),Z385,Z385⟩,⟨Z1822,Z7763,Z1822,Z1822⟩,Z2823,(R Z6757 u74 74)⟩,⟨⟨(R u66 Z923 66),(R Z7434 u89 89),(R u66 Z923 66),(R u66 Z923 66)⟩,Z2022,Z3139,Z6891⟩,⟨⟨(R Z1198 u85 85),(R Z7568 u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2243 48),Z3519,(R (R Z7030 u54 54) u118 118)⟩,⟨⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z7668 u54 54) u85 85) u118 118),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2434 112),Z3866,Z7136⟩⟩,⟨⟨⟨Z478,(R Z7256 u74 74),Z478,Z478⟩,⟨Z1866,Z7806,Z1866,Z1866⟩,(R u49 Z2901 49),Z6804⟩,⟨⟨Z990,Z7478,Z990,Z990⟩,(R u112 Z2074 112),Z3261,(R Z6910 u74 74)⟩,⟨⟨(R u9 Z1266 9),(R (R Z7592 u54 54) u118 118),(R u9 Z1266 9),(R u9 Z1266 9)⟩,Z2295,Z3639,(R Z7050 u74 74)⟩,⟨⟨(R u32 Z1578 32),(R Z7694 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2511 113),Z5423,(R (R Z7166 u54 54) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19561 ok19561)
