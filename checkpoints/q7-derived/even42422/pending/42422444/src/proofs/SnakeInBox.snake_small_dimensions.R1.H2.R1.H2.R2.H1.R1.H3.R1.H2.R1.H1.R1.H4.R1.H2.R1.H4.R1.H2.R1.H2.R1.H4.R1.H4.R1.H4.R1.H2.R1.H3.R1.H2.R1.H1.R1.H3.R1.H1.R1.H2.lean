import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s10690 : Store4 := (node (node (node (node (node (lf 1188989886728962057) (lf 185823505596499) (lf 9530032142) (lf 1188989886728962057)) (node (lf 1319069) (lf 131957301805228) (lf 15972810822) (lf 1319069)) (node (lf 11879686313) (lf 3178761) (lf 11879686313) (lf 11879686313)) (node (lf 138001260109995) (lf 1157522970835828758) (lf 138001260109995) (lf 138001260109995))) (node (node (lf 113810124972175) (lf 1108007568621101206) (lf 9932718100) (lf 113810124972175)) (node (lf 11879653543) (lf 139104933028021) (lf 134156257230956) (lf 11879653543)) (node (lf 12416622771) (lf 3211591) (lf 12416622771) (lf 12416622771)) (node (lf 12819325087) (lf 141299190120498) (lf 12819325087) (lf 12819325087))) (node (node (lf 116558702772373) (lf 14832804045) (lf 11140677670) (lf 116558702772373)) (node (lf 11611234445) (lf 136905775554745) (lf 11611234445) (lf 11611234445)) (node (lf 135802102669479) (lf 139650191573046) (lf 135802102669479) (lf 135802102669479)) (node (lf 2105529) (lf 141303216980050) (lf 2105529) (lf 2105529))) (node (node (lf 14631256222) (lf 1826977) (lf 129754318340146) (lf 14631256222)) (node (lf 97318524477583) (lf 9445872513900345000124) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711622837) (lf 9298122883533751631926) (lf 16711622837) (lf 16711622837)) (node (lf 61028197556295) (lf 93467883945996) (lf 61028197556295) (lf 61028197556295)))) (node (node (node (lf 352269) (lf 64327135158293) (lf 1098956382189207566) (lf 352269)) (node (lf 1409192) (lf 62129856700463) (lf 15972810826) (lf 1409192)) (node (lf 16174686377) (lf 3260711) (lf 16174686377) (lf 16174686377)) (node (lf 8389107741) (lf 17248206870) (lf 8389107741) (lf 8389107741))) (node (node (lf 927837191354318991) (lf 14564368537) (lf 9003083046053221351444) (lf 927837191354318991)) (node (lf 12416524425) (lf 138554908508340) (lf 9076897092324469669996) (lf 12416524425)) (node (lf 12416622741) (lf 3195219) (lf 12416622741) (lf 12416622741)) (node (lf 17114325175) (lf 1157562555134066738) (lf 17114325175) (lf 17114325175))) (node (node (lf 117659959279767) (lf 14832738461) (lf 11409063978) (lf 117659959279767)) (node (lf 11879686285) (lf 69827377979483) (lf 11879686285) (lf 11879686285)) (node (lf 135801968418967) (lf 138553095848026) (lf 135801968418967) (lf 135801968418967)) (node (lf 179225630408775) (lf 17249026170) (lf 179225630408775) (lf 179225630408775))) (node (node (lf 12684861581) (lf 1810593) (lf 134148203790404) (lf 12684861581)) (node (lf 131404458746027) (lf 140204578889919) (lf 131404458746027) (lf 131404458746027)) (node (lf 1531963) (lf 8043744299713359953998) (lf 1531963) (lf 1531963)) (node (lf 130856783577295) (lf 9395798028) (lf 130856783577295) (lf 130856783577295)))) (node (node (node (lf 614443) (lf 1761367) (lf 9076861011850404134926) (lf 614443)) (node (lf 161631296618535) (lf 131957436039342) (lf 1099008059235991626) (lf 161631296618535)) (node (lf 168229171806259) (lf 3244331) (lf 168229171806259) (lf 168229171806259)) (node (lf 12685058221) (lf 141298384846886) (lf 12685058221) (lf 12685058221))) (node (node (lf 114908697059469) (lf 67626072694859) (lf 10066935830) (lf 114908697059469)) (node (lf 102266259734699) (lf 69826975031351) (lf 102266259734699) (lf 102266259734699)) (node (lf 16443220149) (lf 3514795) (lf 16443220149) (lf 16443220149)) (node (lf 9371806279240076607646) (lf 141303216980038) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 119307280507029) (lf 17114587355) (lf 11409178666) (lf 119307280507029)) (node (lf 15906349229) (lf 139654890217658) (lf 15906349229) (lf 15906349229)) (node (lf 7010591510958326464662) (lf 9150404811357684154414) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 40136939708425) (lf 93467615510536) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 10671546511) (lf 1712289) (lf 134148203823172) (lf 10671546511)) (node (lf 131403384938639) (lf 9445881518900173848766) (lf 131403384938639) (lf 131403384938639)) (node (lf 12685107371) (lf 9371909873022863589454) (lf 12685107371) (lf 12685107371)) (node (lf 16174948559) (lf 1062926485121712140) (lf 16174948559) (lf 16174948559)))) (node (node (node (lf 112160656195725) (lf 65426780905495) (lf 81368827068436) (lf 112160656195725)) (node (lf 11678318759) (lf 1153054011731607728) (lf 15838576722) (lf 11678318759)) (node (lf 12483723443) (lf 3309875) (lf 12483723443) (lf 12483723443)) (node (lf 16980091053) (lf 1157560355305472038) (lf 16980091053) (lf 16980091053))) (node (node (lf 7674638256168252833928) (lf 8389369885) (lf 134150485868566) (lf 7674638256168252833928)) (node (lf 1417261) (lf 1144050661371592886) (lf 1417261) (lf 1417261)) (node (lf 30239992635415) (lf 3187075) (lf 30239992635415) (lf 30239992635415)) (node (lf 2105535) (lf 2105418) (lf 2105535) (lf 2105535))) (node (node (lf 7969822190145161576584) (lf 1827037) (lf 137450362978346) (lf 7969822190145161576584)) (node (lf 1433647) (lf 139105067245805) (lf 1433647) (lf 1433647)) (node (lf 12416639157) (lf 9371909855430677545006) (lf 12416639157) (lf 12416639157)) (node (lf 130306960629901) (lf 639588117866725388) (lf 130306960629901) (lf 130306960629901))) (node (node (lf 105014031999119) (lf 958533) (lf 16375513156) (lf 105014031999119)) (node (lf 8781505959233624260750) (lf 2105593) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138001528610995) (lf 88520081883148) (lf 138001528610995) (lf 138001528610995)) (node (lf 16174948497) (lf 9076861010750892507148) (lf 16174948497) (lf 16174948497))))) (node (node (node (node (lf 92369178460297) (lf 1744981) (lf 1062927584633339918) (lf 92369178460297)) (node (lf 1319065) (lf 138554371571884) (lf 16375513158) (lf 1319065)) (node (lf 11879686289) (lf 3293461) (lf 11879686289) (lf 11879686289)) (node (lf 16845856947) (lf 141297311072278) (lf 16845856947) (lf 16845856947))) (node (node (lf 95668115996815) (lf 14564384981) (lf 1098959680724090900) (lf 95668115996815)) (node (lf 12416524455) (lf 138555110105300) (lf 135255768875116) (lf 12416524455)) (node (lf 12685058227) (lf 3293511) (lf 12685058227) (lf 12685058227)) (node (lf 17114325179) (lf 141299190218802) (lf 17114325179) (lf 17114325179))) (node (node (lf 116560313385109) (lf 16980353237) (lf 129753513033766) (lf 116560313385109)) (node (lf 15906218155) (lf 1153058410315055288) (lf 15906218155) (lf 15906218155)) (node (lf 105015642841255) (lf 119860592590926) (lf 105015642841255) (lf 105015642841255)) (node (lf 2105521) (lf 141303753916498) (lf 2105521) (lf 2105521))) (node (node (lf 1286173) (lf 1810649) (lf 134152364916786) (lf 1286173)) (node (lf 105015105904807) (lf 9445872513899808129212) (lf 105015105904807) (lf 105015105904807)) (node (lf 12416524441) (lf 9150566945342316298294) (lf 12416524441) (lf 12416524441)) (node (lf 43435743043599) (lf 9002776796880513089548) (lf 43435743043599) (lf 43435743043599)))) (node (node (node (lf 614413) (lf 134704738771093) (lf 129751902421006) (lf 614413)) (node (lf 1474728) (lf 69826438094895) (lf 16375513162) (lf 1474728)) (node (lf 32439284441139) (lf 3309863) (lf 32439284441139) (lf 32439284441139)) (node (lf 12685107381) (lf 1157560354231730198) (lf 12685107381) (lf 12685107381))) (node (node (lf 113261375897743) (lf 14564270233) (lf 93468555034646) (lf 113261375897743)) (node (lf 828759099802173576) (lf 69827109511255) (lf 9224471044914414518380) (lf 828759099802173576)) (node (lf 16443187381) (lf 3293523) (lf 16443187381) (lf 16443187381)) (node (lf 12819226783) (lf 17247584326) (lf 12819226783) (lf 12819226783))) (node (node (lf 1253401) (lf 16980353181) (lf 11409080362) (lf 1253401)) (node (lf 15906250925) (lf 69827377979451) (lf 15906250925) (lf 15906250925)) (node (lf 135802505322663) (lf 139654083887216) (lf 135802505322663) (lf 135802505322663)) (node (lf 179226167279687) (lf 1157560360137310318) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 14832345229) (lf 1777873) (lf 5503533124) (lf 14832345229)) (node (lf 131403384971407) (lf 140204578824383) (lf 131403384971407) (lf 131403384971407)) (node (lf 67623924949035) (lf 8855401038958056620110) (lf 67623924949035) (lf 67623924949035)) (node (lf 122059751022734) (lf 1062926485121695756) (lf 122059751022734) (lf 122059751022734)))) (node (node (node (lf 1155085) (lf 65426781003847) (lf 675621312529612820) (lf 1155085)) (node (lf 161631833489447) (lf 1144046262788145326) (lf 1099009158747635786) (lf 161631833489447)) (node (lf 102266796671155) (lf 3195187) (lf 102266796671155) (lf 102266796671155)) (node (lf 12685058205) (lf 141298384912422) (lf 12685058205) (lf 12685058205))) (node (node (lf 114908697043081) (lf 16846135515) (lf 1098960780235718678) (lf 114908697043081)) (node (lf 11678351531) (lf 1684412239320891446) (lf 11678351531) (lf 11678351531)) (node (lf 16443154581) (lf 3285391) (lf 16443154581) (lf 16443154581)) (node (lf 1564861) (lf 141303753916486) (lf 1564861) (lf 1564861))) (node (node (lf 119307280490633) (lf 14967070879) (lf 129753781469226) (lf 119307280490633)) (node (lf 15906218125) (lf 138555311210682) (lf 15906218125) (lf 15906218125)) (node (lf 9076653869361651925158) (lf 7896134300734210031662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1486237360290627659) (lf 134149546344456) (lf 1486237360290627659) (lf 1486237360290627659))) (node (node (lf 12819095703) (lf 9445732885817342951584) (lf 671812) (lf 12819095703)) (node (lf 131404458745999) (lf 1056893) (lf 131404458745999) (lf 131404458745999)) (node (lf 16845873339) (lf 8855419053356566134862) (lf 16845873339) (lf 16845873339)) (node (lf 14027448465) (lf 9395847180) (lf 14027448465) (lf 14027448465)))) (node (node (node (lf 112161729937549) (lf 135804653068439) (lf 9932668948) (lf 112161729937549)) (node (lf 12215189671) (lf 1153054011597390000) (lf 15972810834) (lf 12215189671)) (node (lf 12483739827) (lf 3326259) (lf 12483739827) (lf 12483739827)) (node (lf 16980091037) (lf 1157562554328760358) (lf 16980091037) (lf 16980091037))) (node (node (lf 1220629) (lf 14832853205) (lf 765703201084489766) (lf 1220629)) (node (lf 11879686315) (lf 1144050661371592886) (lf 11879686315) (lf 11879686315)) (node (lf 65424633258023) (lf 3219847) (lf 65424633258023) (lf 65424633258023)) (node (lf 1548473) (lf 141303216980042) (lf 1548473) (lf 1548473))) (node (node (lf 12483543196) (lf 1827033) (lf 11945934898) (lf 12483543196)) (node (lf 61026049810471) (lf 139105067180253) (lf 61026049810471) (lf 61026049810471)) (node (lf 12416639145) (lf 9372062977818008420398) (lf 12416639145) (lf 12416639145)) (node (lf 129757137731789) (lf 6272640659568023879692) (lf 129757137731789) (lf 129757137731789))) (node (node (lf 8191210140627843072142) (lf 68727060930605) (lf 16509747268) (lf 8191210140627843072142)) (node (lf 11879702701) (lf 2105585) (lf 11879702701) (lf 11879702701)) (node (lf 12819325099) (lf 141296774234126) (lf 12819325099) (lf 12819325099)) (node (lf 1522266157846528083) (lf 765690006944956430) (lf 1522266157846528083) (lf 1522266157846528083))))) (node (node (node (node (lf 109962438246537) (lf 64327135158341) (lf 9530064910) (lf 109962438246537)) (node (lf 1319057) (lf 69826572574799) (lf 1099008059235991622) (lf 1319057)) (node (lf 16174686381) (lf 3490077) (lf 16174686381) (lf 16174686381)) (node (lf 16845856939) (lf 141297311105046) (lf 16845856939) (lf 16845856939))) (node (node (lf 113260302041231) (lf 16711885015) (lf 129752305074196) (lf 113260302041231)) (node (lf 11342766217) (lf 138555110105268) (lf 137454792163436) (lf 11342766217)) (node (lf 12148170901) (lf 3342663) (lf 12148170901) (lf 12148170901)) (node (lf 12819292335) (lf 1157555958064201778) (lf 12819292335) (lf 12819292335))) (node (node (lf 116560313417877) (lf 14832803997) (lf 134151559610406) (lf 116560313417877)) (node (lf 103915460059277) (lf 1153058410180837560) (lf 103915460059277) (lf 103915460059277)) (node (lf 105015642841239) (lf 138552290541646) (lf 105015642841239) (lf 105015642841239)) (node (lf 9445588753034933305504) (lf 17248911468) (lf 9445588753034933305504) (lf 9445588753034933305504))) (node (node (lf 85837127663781805736230924) (lf 1810641) (lf 573508) (lf 85837127663781805736230924)) (node (lf 96218744414351) (lf 69827243729007) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711622825) (lf 9298140897932261146678) (lf 16711622825) (lf 16711622825)) (node (lf 61028197556239) (lf 801717704049704972) (lf 61028197556239) (lf 61028197556239)))) (node (node (node (lf 352271) (lf 134155184308437) (lf 130851414065166) (lf 352271)) (node (lf 1474732) (lf 139654084813006) (lf 16509747274) (lf 1474732)) (node (lf 168228903354419) (lf 3326247) (lf 168228903354419) (lf 168228903354419)) (node (lf 12685107373) (lf 1157522971909570598) (lf 12685107373) (lf 12685107373))) (node (node (lf 79724190736521) (lf 16711884953) (lf 10066886678) (lf 79724190736521)) (node (lf 1342104577880981547) (lf 69827109511223) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 134702591025301) (lf 3342675) (lf 134702591025301) (lf 134702591025301)) (node (lf 17114325167) (lf 17247649862) (lf 17114325167) (lf 17114325167))) (node (node (lf 84122774184073) (lf 14967070935) (lf 11409113130) (lf 84122774184073)) (node (lf 130304007577741) (lf 140204713140443) (lf 130304007577741) (lf 130304007577741)) (node (lf 135802505322647) (lf 7896134299634698403884) (lf 135802505322647) (lf 135802505322647)) (node (lf 179226167328839) (lf 1157562559160598638) (lf 179226167328839) (lf 179226167328839))) (node (node (lf 121506572181645) (lf 2105561) (lf 606276) (lf 121506572181645)) (node (lf 105015105872015) (lf 140204310388959) (lf 105015105872015) (lf 105015105872015)) (node (lf 12685107379) (lf 9150548944137946316878) (lf 12685107379) (lf 12685107379)) (node (lf 1071978771065200782) (lf 1098955282677530636) (lf 1071978771065200782) (lf 1071978771065200782)))) (node (node (node (lf 112711552868493) (lf 47834326425623) (lf 93468420816916) (lf 112711552868493)) (node (lf 161631833538599) (lf 139654017433774) (lf 1108019656671526986) (lf 161631833538599)) (node (lf 102266796671155) (lf 3227955) (lf 102266796671155) (lf 102266796671155)) (node (lf 16980091061) (lf 17248337958) (lf 16980091061) (lf 16980091061))) (node (node (lf 7674638256168252850316) (lf 16846151899) (lf 129752439291926) (lf 7674638256168252850316)) (node (lf 12483657899) (lf 139654621749462) (lf 12483657899) (lf 12483657899)) (node (lf 9002857885867424759956) (lf 3252619) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1564857) (lf 141304022384710) (lf 1564857) (lf 1564857))) (node (node (lf 6789122479188201341064) (lf 14967038159) (lf 134151828045866) (lf 6789122479188201341064)) (node (lf 130304812884109) (lf 139654822838458) (lf 130304812884109) (lf 130304812884109)) (node (lf 9076653869361651925142) (lf 8043708253324154880046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1679437) (lf 9003074032256896827400) (lf 1679437) (lf 1679437))) (node (node (lf 14966579351) (lf 958573) (lf 15838576708) (lf 14966579351)) (node (lf 8781442908838841073806) (lf 2105599) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 105015911276715) (lf 9371927887421373104206) (lf 105015911276715) (lf 105015911276715)) (node (lf 16174948557) (lf 129751768203276) (lf 16174948557) (lf 16174948557)))) (node (node (node (lf 112161730035853) (lf 135254830153943) (lf 1071938082557165588) (lf 112161730035853)) (node (lf 12215238823) (lf 2007157) (lf 16375513170) (lf 12215238823)) (node (lf 1482805) (lf 3350935) (lf 1482805) (lf 1482805)) (node (lf 12819325111) (lf 93469293494314) (lf 12819325111) (lf 12819325111))) (node (node (lf 1243039680132513813) (lf 14832853197) (lf 93469628776486) (lf 1243039680132513813)) (node (lf 97318390292621) (lf 139654554370230) (lf 97318390292621) (lf 97318390292621)) (node (lf 65424633258007) (lf 3506557) (lf 65424633258007) (lf 65424633258007)) (node (lf 1548465) (lf 141303753916490) (lf 1548465) (lf 1548465))) (node (node (lf 14631026844) (lf 1827025) (lf 11945984050) (lf 14631026844)) (node (lf 97318524510351) (lf 139105067180221) (lf 97318524510351) (lf 97318524510351)) (node (lf 12416622761) (lf 8855364996966898057270) (lf 12416622761) (lf 12416622761)) (node (lf 120960239378572) (lf 747674508923813900) (lf 120960239378572) (lf 120960239378572))) (node (node (lf 270365) (lf 138554573168844) (lf 606278) (lf 270365)) (node (lf 11879702697) (lf 3219847) (lf 11879702697) (lf 11879702697)) (node (lf 16845889723) (lf 17248141326) (lf 16845889723) (lf 16845889723)) (node (lf 185823237144659) (lf 93468018163726) (lf 185823237144659) (lf 185823237144659))))) (node (node (node (node (lf 122893) (lf 46734814781461) (lf 1071934784022331406) (lf 122893)) (node (lf 12148121769) (lf 69826572574767) (lf 15838576714) (lf 12148121769)) (node (lf 11879653521) (lf 3211559) (lf 11879653521) (lf 11879653521)) (node (lf 9224227824150620029098) (lf 141297311170582) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 113261375783055) (lf 16711885013) (lf 134150351650836) (lf 113261375783055)) (node (lf 11879653513) (lf 136355885252788) (lf 135256305746036) (lf 11879653513)) (node (lf 16443154611) (lf 3195211) (lf 16443154611) (lf 16443154611)) (node (lf 12819292319) (lf 1157560356110778418) (lf 12819292319) (lf 12819292319))) (node (node (lf 100066162573463) (lf 16980353229) (lf 97867943788586) (lf 100066162573463)) (node (lf 130303739125901) (lf 2056315) (lf 130303739125901) (lf 130303739125901)) (node (lf 135802505322675) (lf 139651802185806) (lf 135802505322675) (lf 135802505322675)) (node (lf 5704851525) (lf 17248927854) (lf 5704851525) (lf 5704851525))) (node (node (lf 10537312397) (lf 2105565) (lf 129749620408388) (lf 10537312397)) (node (lf 105015105904783) (lf 140204578889967) (lf 105015105904783) (lf 105015105904783)) (node (lf 16711622809) (lf 7896134307331279798330) (lf 16711622809) (lf 16711622809)) (node (lf 61028197523471) (lf 76971317428236) (lf 61028197523471) (lf 61028197523471)))) (node (node (node (lf 614415) (lf 120960776315028) (lf 134149948997646) (lf 614415)) (node (lf 1368103) (lf 139654084812974) (lf 16778215498) (lf 1368103)) (node (lf 168229171789875) (lf 3195179) (lf 168229171789875) (lf 168229171789875)) (node (lf 12685107357) (lf 141298384814118) (lf 12685107357) (lf 12685107357))) (node (node (lf 97316511015053) (lf 1794139) (lf 1107967979624628246) (lf 97316511015053)) (node (lf 102816082665643) (lf 66528440148023) (lf 102816082665643) (lf 102816082665643)) (node (lf 12685058197) (lf 3318163) (lf 12685058197) (lf 12685058197)) (node (lf 17114325151) (lf 2105414) (lf 17114325151) (lf 17114325151))) (node (node (lf 101715094462613) (lf 14967070927) (lf 1098971775351996458) (lf 101715094462613)) (node (lf 12684992653) (lf 139654890217690) (lf 12684992653) (lf 12684992653)) (node (lf 135801968320663) (lf 7896026214343152943150) (lf 135801968320663) (lf 135801968320663)) (node (lf 1646665) (lf 1157562559697469558) (lf 1646665) (lf 1646665))) (node (node (lf 8117414157133615890572) (lf 2105553) (lf 129749620441156) (lf 8117414157133615890572)) (node (lf 131404458746023) (lf 140204310388927) (lf 131404458746023) (lf 131404458746023)) (node (lf 138001394393267) (lf 9298122896727891165262) (lf 138001394393267) (lf 138001394393267)) (node (lf 14027448525) (lf 1125976880844406796) (lf 14027448525) (lf 14027448525)))) (node (node (node (lf 94568470151309) (lf 65426781003799) (lf 81368558632980) (lf 94568470151309)) (node (lf 100617059377319) (lf 132507192107185) (lf 1126034055449444426) (lf 100617059377319)) (node (lf 12215287987) (lf 3277107) (lf 12215287987) (lf 12215287987)) (node (lf 12684992669) (lf 1157555957258895398) (lf 12684992669) (lf 12684992669))) (node (node (lf 7674638256168252850312) (lf 137453853442267) (lf 130851950936086) (lf 7674638256168252850312)) (node (lf 12483674283) (lf 139654621749430) (lf 12483674283) (lf 12483674283)) (node (lf 1499191) (lf 3342711) (lf 1499191) (lf 1499191)) (node (lf 1564849) (lf 17247649866) (lf 1564849) (lf 1564849))) (node (node (lf 7969822190145161576596) (lf 14966972575) (lf 135251339690026) (lf 7969822190145161576596)) (node (lf 8707709976289488486540) (lf 114852675792886373586534460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9076653869361651826838) (lf 9150548926545760272430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 130306155323533) (lf 6272532573176966791180) (lf 130306155323533) (lf 130306155323533))) (node (node (lf 12819095695) (lf 892997) (lf 15972810820) (lf 12819095695)) (node (lf 8781505959783715618958) (lf 2105597) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12819325107) (lf 765700456734605324) (lf 12819325107) (lf 12819325107)) (node (lf 14027432081) (lf 134149814779916) (lf 14027432081) (lf 14027432081)))) (node (node (node (lf 96217938927759) (lf 122060287959190) (lf 1107966880113000468) (lf 96217938927759)) (node (lf 1384489) (lf 8121131093) (lf 1099008059235991634) (lf 1384489)) (node (lf 64324987412501) (lf 3162439) (lf 64324987412501) (lf 64324987412501)) (node (lf 12819325103) (lf 17248370730) (lf 12819325103) (lf 12819325103))) (node (node (lf 98966516727957) (lf 14832853149) (lf 11140628518) (lf 98966516727957)) (node (lf 12684992683) (lf 136905775554777) (lf 12684992683) (lf 12684992683)) (node (lf 65424633159703) (lf 119857237147676) (lf 65424633159703) (lf 65424633159703)) (node (lf 1515697) (lf 2105426) (lf 1515697) (lf 1515697))) (node (node (lf 14631256220) (lf 2105567) (lf 1098976173398507570) (lf 14631256220)) (node (lf 131403519221931) (lf 9445872513900345131196) (lf 131403519221931) (lf 131403519221931)) (node (lf 12416622745) (lf 8855401025763917086774) (lf 12416622745) (lf 12416622745)) (node (lf 1695823) (lf 765688907433328652) (lf 1695823) (lf 1695823))) (node (node (lf 1319071) (lf 138554573168812) (lf 15838576710) (lf 1319071)) (node (lf 11879702673) (lf 3350935) (lf 11879702673) (lf 11879702673)) (node (lf 12550824107) (lf 1157516373765963798) (lf 12550824107) (lf 12550824107)) (node (lf 185823505580115) (lf 9530015758) (lf 185823505580115) (lf 185823505580115))))))
set_option maxRecDepth 524288 in
private def p10690 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x30416482f7011a062c07e81c48493092403742f9811a057404440a98152022a17bc0c10592057404642f5814a0bd2078c0f101390bd6044819101150b9611e81dc85c7056c0c6c101031a0712041c08501060294001424784fe0a040ca824702a10abe0fa81c083e30a3c14a81f1013104560938114845b08b40dc42898166067c05a4059803a0064081803680830114020815f00b105060a0809a815f02bc157426d815e09b20c7c0af031d09ce0578272838b02bc0e240ad851202b2170c18501690b7e033801c8597019c02242c981820222057c0af07710b1e0528088815f004405742c5830a070a14dc09f05350b0e06380b28577029404c4197824a046206bc19701ad0ac603b80ed00550a2605c8288855f064407d81c4821b04ec08642ad84ea0fda155c27507d905be091816e85370474045429982ba02aa146c127022d0a2e01780168513027c044428780e2008a0b7c16f023109b60b9826c850b04ac25a427b84ee09d423c426f83ee00da136c17d0389099e1168042849704bc046419b8496066c037425f814202620f8c1f102120a6a128c18d01ad08e609382218306046203ec06700bd019603e8064815f02bc1cf421d863a0c6a10bc32f060507b617a8250806b021401a4039810a00e201bc085006d01ee03f807a83830bec14c40578106015a0dcc2f9058905fe17c82c282a70bdc171415185ee0b8209ec2f705bd03e6038802481eb00b400d40eb8426085a072c0f5036e03e2057c3af01ca04f417c82f705ea09b412f8153015e0a2c16782b7056a05a411781370422087c0a7838d06320e4a057c0e505f20bd4136825f02a202bc10f814f056d02be0e0815104be09bc075817f03da039417c82f50572053c1e4823906fa079c05781b8842f08c419d417f81ca0be417a826d04be085c0bf814f043e0ad210bc26704be08dc13780eb03d204f41cb839b07260e4411881e10685054e17c815281cb039417b82f509820f22057c2fb05ee0a1c057827b04fe0f120e1c0c7016906e617b82f506de0d9c165837081cb0704136825f043a0b1c09e80eb04de099c0f482370372039410b821303860eda10bc26704be0b1c11b83bd0387078410b40e584de03ac12f81e9069e0d4414481e106f60ef407282e5044106e6133825f058e08dc136821d069a0e440f0834e82ff039404e4151872a04f6075825f027a023c0bf815104ce0a141458237038606e403084c5016d0a2e17b82f505a10a16199826704be0b1c11b826f01d607a418b821785ee0bd41a1834505920d1a0e0c0eb078d05fe17c813d02a70bd415b8149056a09b412f821e827b03ac04782f705ea05fc0a9813d09820ac20a9c08f02fe0a2c05b413d811e06e40e0815304da097c10e81c301b203dc198813c82ff03ac133825f038607040dc8353046e05fc03080b7098e046a09ec08f027a06e40e0815304da097c10e821705f60d7c1a0828505190a2e075818502d2023c136825f043a0ac419e81b90382054c13781e905160ea41e7813b05f90a2e133825f046e023c19e81b90382054c1a582ab055e0d04144828b0559054617c82f504da097c0e081b902a2087c15d428b84260a2a146c13d042e0bc2075c26f05ea0bec146825f051e03ac0f5435385ee0bd41a94333830a0f22156c2f905ee0bd41b8836d06de0a1c1e583a507820f341568332869b0d5c1cc427b85f60bdc1b5836f04f60d32142c285078d0d461aa835107610d5e1c7821307250d560f281e707550d4e0c082d086a3078c1dd42ab85ca0e5c1d283c1077604ec1a082f905ee08c41b2836305960aac18c434f85ee0bd41b7837105920da21a5c2fb05ea0f2c1de83c303c208c41b98354867b06e40e0815305ee0f341cb83cb074a0f0409d821306820d84165833385920c62158c1b90382054c1d883b507660e3c19e83a0842f0ac410b83b285630ac41a542fd85f60bf2143c2fb05ea0a1c1a942fd85fa0d741a04217875a085c1c142b1842608641c3413d85620dfc199813d07190d2e1e1821507150cf617284be866301c4024430f80e20182158c333027604fc1c04221877a0eac17a826d04be0c141c2822104320d62157c2f905ea0aba143c371050e0daa157c2b1055e0ab4155834e855f0bd417c82b106820abc1ac430580e200aa178c1cd01290a2e09d83a285130a2c144834a806b040c01a425184a20bc2158c35105620d5a16bc30f015901be040806e84730e2410a83be80cb08e403282d7067a0cc418244c782ae131603880f68987019c020434b85f60bd41a54317875e0ee40f083c680cb0624032430981260c2418b810c874f04cc0454333874e0ccc1cc44c1830a0b4225fc13b06830bd41a043398306046a180c339060112f60b1815f0115063e040818f033a071214dc2fb053512ee0bc84b98286046a02ac08300a912de09484b58146022a258c03f09620112259c163096308a402cc08300b112be17382bc86eb030400b432382660232186c32f06450bfe17f830c839b0c340e682ff06490bf617e8094867708040e6832186420cec1944111827604421aec28b050e0d721adc10f060e07fa195c32f06550c661008111060f0cac197831885fb0c1c17e831302210cce09c838a862f0ccc18b42b185620d6a19ac33b06410c4619a831086e70dd41438372861f0c3c256c33b060d) (ReplayFast.packedGroup 6 0x7f209cc139042a0bc2072c0e5016500160e78004860b084c1a241bb837612c20f3c1290151079619981e50912078c24041e583ce079423e42518316061a0e6c139039a024a06ac1f701a904060808250855309e422242a384ee12aa149c27706bd0a2605080a30101067e05080a3079e0c5a06ec101072902be06e80e7015e067c05a427d83be0364182421184220cc212bc0c5016907c616e827e836f06dc0f8424984160e4a111c0bf0769075e0b2838e8043095c01041af847a0eda07fc397052503de1d7822281cb039407f828901ed06460d581a5008d006e0eb801a82c309540f44105840e015a066c2a9079a021c16c82a3055205841e68191020a09f41ea80cd074e09b419d8249034606bc02d40cd85b20b44167817d047a03340ee43d585b20a8c1548161079a0f54168817d04d90f56135816104da05841e9c2e902fd041616c8105038a020416882eb05d20704135817e879f04c404043cd85b20a8c154816101120c4416c827f03ea042409881c101020f2e17581ed838a0b420e1c1ed038106260e1818905850f260338016878f04ec04943c582e60b42010c02103d50d0e0ce8342875f0974135821e854f04cc19183a7075e0a9a1d2c3a5013a0cbc0cf43c381a6075c18843c1809a011a122c24504190efe13b827907a90466092811904c2045a1dec19d034e016a0f8c19f0356016a077c0ef03e206a404e43bb80ce00fa1dcc26b04c607721a3c18b068d0b3616682b4876f093c0f78084876b02ec04081a3035a02da1d9c0fb0116023408080808763030c1b883a9816a02cc04682f901fa067a18ec2f901be02ca01cc023007200aa03dc05d00f6017a0adc10902b6020216ac17905aa06a408d428d863a011203fc07f05190e560b2808080f7068403d401583ee00521c7c1b901560404191419f8316067c040418d811a022c089834303190c0e0d28302807307cc01c41bf80e2011a0dec1bd037e04d21bec01100120f7202bc1d100ad01fe03f8394860701fc18140df80fe037a111c07f04450d1e03f8346863701fc1d4431780fe0e3a149c07f06f9076603f81d8819b01fc066427380fe0c5a071c07f01c509b603f831a84d301fc134426180fe09820c6c07f0319062603f8188815f01fc05741c580fe09b2042c07f04e5020603f81c4802b0054149407f80fe0204042805c875f05941d6c10101550eae05181210115099e113826687530e9404e81ab03890e9604d80fd013900e60838038874706540a843a1820e02221cfc0bb073b029c0444395824e0e521cdc10101ad0d1e0ac834687330a5c123425f81c2097a0c7c1170232056c0c7437f811a0dfc04440df81d2037a1cbc0a1017602221cac2610231088e11d8223049a09ca1c9c267054d0e460c381a100b90dee02d825300bd0bce033826e80cb0bcc0324005805a0012196c06700b5037e06f81c4859f0b64167432181860c8a18ac13907010c4616c8282860f0b6413f42d7825602a20fec1fd0642072a088c0c305c1043613b847e8217084c08881fd06520cb4256821d02160432056c0db0159042e08e810b06f504461098307022102b605c811d021e0c4c18a84ad062202b404840b98116023404f80b905ae02421c7c08b011a028c18b414b829603b404e438d84f2120a1c5c2d904f904560a381148713034c191438784ee114a1c2c107006d07b60db81ec86f30a940548378870709e424e4381861e0cec1bfc11d013e0c22154c2d905510df607d84b703890dee045809f01250de6113817e86ef09dc251437584ee121a1b9c27908a90dc6061808886df00241ec436d84f2122a1b5c00907e50da613c83d286cf09dc24c436584f209dc250436384f2109a1b0c27708690d7e13c849e86bb09e424b4359818602d214dc29b021903ee05f824a8107020c07d433d81820c8a17ac0c101190aee153819983320a9207dc2f505760294163809b011603ec0d2832f03890c0e19780ae85fb0cf417e41d983ae07620ffc20903fd015e02b832106050d5e1038205084d08ae016801680ab07440e4400380aa000a02bc2150395015602a8057045600121aac223041d0d4e05e80b483b30764139435184ca090402c426f802e09bc00e434b832606441a581bd0326064401b80168293052419c4307860e07f2019c1d70066006a036c1d900da00721a7c26b069b076c02c434b803a07dc00b4347833a07121a2c1d103950d0e0cf809c86830b9c16740d581fe00da066c0d5019a071218ec20d045200fa164c0bd01be02ca0c4c19f059101960c48064845b056c18e416782ce08b2121c0c3011906660cc824302a5053e0a7809c8677034c0444333880210340f084048163030c058416d82da0462171c24d043d0a4e081803883f308a41064035806a07cc0fc829285a70b641694271824e0aa2134c0e701ba0712130c19d011a0b8c0454185840e07fa042c269010201fc1308237010a0ccc0c2805a810b0214040801701a609c413481db06750c6610a813906310cee042808100310cce19d8332867b0214040837486770044004837886670ddc005839c865f05740ac809a861f034c046423f80e20c3c037c05b047e01ba18ec15901150c6e06880cb03890c5e06480cf03890c0e10a81fc81c702d405b80bf0176038c0e242fd818202cc05a828905910bee06182828593)) (q (ReplayFast.packedGroup 6 0x3a405840e7809a01fc047834c809b0d9403f82fd07da002c02640df830a07fc100846881bb002405dc363083502e6131822702a609c203fc0b900fe0dca05cc07f01b6087a05bc02d01e602da054c121015102de03b80228167048c0b640ad84f20fba04ac29d04f20aaa036c08104da0e72032c41d04f210a202ac08104e60e72023c2d9008e0332026c2ad07e9011e1a082e7047607cc10c820e807f0ee41af403b866a12b404a8054801300fc004803b024a01fc04680c307a900ee01d8009008e00fc239803f08b600241d88009007e00ec0f380fb009a037c03283a7013e0d841ba8477039a1192032c3ed001e09ea01fc03f001201b41908382808f03ec023404d83ce04ec026819100c901b601f836680a70f241d082f2807f00fc03f812500d900fe01f800901f600ec023c1e70159011605b83ac807f011c0f3800901f600fc05c83b101be04341d88377008a0dd40f280ea808f00241d8804705ea014c13b8403000e0fc2029c047007e014c00483b10116023405c80b3016f059415d40b380120ec4045809f011a0bd407d83b3044601940bd81ab04ee06c40308333061608bc109830d0656072c0e381fa80a701b4023c009076204cc13a800902660ec41e6800902660ec401f832506f900fe004803b007e04ec0f380e7016602dc111819d03420adc15e80dd00560894102403f8076002407d813b0176011c0f3817b00ca06ac0d681a500c200fc12482e3057900fe01f805302ce0b8c15c403f808600fc07b82670571011e026814d00e6011a064c1c1055e09941d182fa817704cc01d81e7001204ec07d83b100ca03640d581a507820fcc1e6827504f60f5c0f18138815b09a4032c0b7017602ca01dc08f01720024032808d018600ec036c009011a030c1ca40658266075c004403b82660e9c01d8322809307441e8403b875a0a9c0b2819880130024009803b0646034c146404584ee129201dc0090646004c06983fe802700ec00880128077004c00583e080270dac2264009801201b40248125061e0a4c0568279025e02e4092830f027a0234064808b002600ec151823104ee063c022834900ca0cfa056c125061e0fca024c373002201b41b98119001204bc05c821b01a60c3c19d82f9023a027c13c845f02d6043c18984ad001a102418480ad078e0c5409b8493092a10cc02483990101086e1f9806c82330dcc036801102310546033839100f904be09780cf011901b6236805180220dca024c07900da011c024815100a2065e10d81d90505046605c835c8013046406d80088233002413c844f00160f8a004c3e900120dca05cc119017206040cb40b98566046405c839306420d52159c0b908b5046608c82b2863302040e282f180ee0cb2159c2b301720b060088446856702e422e421d84e602220f6c38308e502e605c81ed06420cf410e829f853e09dc00583f4853f002c1f4421d86420dd20f6c0b903af0ec41ca413b81f60e7c0f3808081bb03ec1cf81e705e102e604783b501ba075c05c40dd876a02e419183a702660b6406580d1054a0b0406e82e903d902e605c838d08ca02e61da808f0172075c18c821d07b20f6c09d8380843b0f64239813b0426042c10e833705660a7c23c4319811e0ed405c837303af0e9c09982d9019a0a94105837903ad02e61da83bf078a02e409980db84f2004424540b9811e022c046830f01a20f6c16c80cd054a082c0eb80dd05d20b3c168822f02d209840d080b90782036c17184af09360c6421b43db84f200241fb43c5843e0efe1da83bf011e022c04680d106e6114416c80cd054a082c0eb80dd05d20b3c168822f02d209840d08319078210aa1dfc13306e50ede0868464876b0ffc146c01106e9087e008846c8403087c100427d84fa0a32199c411000e0fe2192c21d064a0c141df427584ea0cca1bec279076d09d613c827508cd0dbe0648273038a0c76039832c85ff042405541b18126024409b80d903610bc6040807907810a361da828d07f50ad60b580ac81bf037c18e80b7017702ec0bd808081f309ac07c429b87b60df213ec00d04f9085612c8214848b0b9c122428d800e0f7a13ec01106dd08a61658229077507f6038805a83c3080c06681fd03c21062122c2dd07890116022823b051906ee0c3818b0375086611382b48423098c12d8236807300e404c41af826e084207cc1f7035e03e209fc219027e0bc204ac27d012900fe0218245007d087610e82ff05360f1a1edc01100160f6a1bec37d08750fae008843c85570aac1f543d987b211ea1b0c36108590ffe1c3844886e70dcc22443f384f209dc24843ed88de09d4238436d86da11b21bac37508d909be083826e87bb04ec1bf427b84f6102a1d6c08b075a02321ecc279094d0f5e21c827508690f5613d84748737022c1cd808c879b118413a8462876f09dc25443b58016003c00883d6872b09ec250827908e90e4e230827708b50e3e207827907fd0dc613b840a86ab09e423142a9855210fa1a6c0c304860dc414c8109048d06361d5818c836f06d40db41f384760d52010c1f30041085612e834c83c3080c10480cd08e1073610a81e103990bc60f080db05e10d7e120820e800b027c002433384ee121212ac23d03b5087e1098215085d01be037806083f30b2c0fc83ba840b095410f41fd840e081421141cf8426) (ReplayFast.packedGroup 6 0xbac157402f8026002c188830f05060be416e8134805306cc0d3831a80330a0c13f81f505c9004e0b782210672056400984bb04da0a2404440138472004a00ac26b041d002e03380350016017403b801504e604a425e83ba802b002c03e8067006a017403b8065009a015403881bb02e60b7c145832300da020409481f8801700d4001806500aa002c11a8253049e0cb400a8323025e061c15882a8802b002c129832d049e093411a8035009a000c032805500ce033c0c381b5077a0ac4198804f0961002e026800300ce005416f80cf0032098c11d84c3059601040af8133001609cc1a182a88033005416f8035003200bc0148237010a08a409481c505e209ca00ac035003200bc026823d002a08dc09782f9063100660148067002e00dc00c4029806a0134033826504d600c400c80f903de0104014820d077612cc1d3404f82660aa2014c067002e00d4094827300ee06dc014403580ca0154033804f006a005c00c80cf02a2016411e805280b3019c01a801900ca01540278017019e054401bc23d01a6076a01ac037009e01540328035047a07dc0ed833b009a0e1201bc04f00ca015416f8063019e0544026803704ca014e12e8236809f0134033804f04c609ac02c81db01a60cec13783c8809f01ac039804f06de014a027c04f02520eea039c067008201ec11d820d02660e9c1dd8163096101ae033825904b608d402e8075008208341c4821480cb01ac03380c103120b7c032804d03b601b61318241008101ae035807301fe01b2039c06b009a019c26183bb00e602f406280c70102056409681bf06a20d3c10640738776130c02683c905be019412081db058603540578159037d01b60358067009e01b40b88081017a0b241e4828b01c901b6027806b04ae0d4c040406b82f60c72005c063009a019c19681fd00e60164040826504d6013c096800a80cb0f240fb82de80c7019c00c810305bd0156033812501160eec046816304e605dc1de8112809b0bf4001808307d61102023c23700d6016a011c1a5034e008a022c3b1080a00441fe403b81460a2413681f0804b12dc1368025011100d609781508067022c04680d1051100b6142819f04390096144826d0495006e13b83b10885004e00182a8801708342614009859e068c16940038006002c00484208017002c00980090312000c00884148027004c1d8800b800600242128009000609dc20d4005806a0fd2001c03d008e034c00183dd000a123401e8047000a0624226803d0006011c069800b000a023c01d837f026e0194187812b0262006c02a804d008a00b403c803300c60092026c2ef056e0af415f82a1032d006e01e8005008e000c032808f001600ec19d830f0256034c05580fd020e042400d804d050e011624782b500890136148828f05da0a1c0f5403b80760132032c3150861000e001800508b9011e0028374808b00140068406800b002c01e8005011e0114023804d076d011e022800b007a001404783b700770b64187833b007604c409580a707960152022c045001600f400282fd011e004402383ff009b0b64187833b01a6013413f812b05fd011e00582fd00121124228820702160e1c0238456809b0b6419d80d3078609fc05381c080770b64187833b01a609fc09582970155001601e8005007606241db403b800a00442254005807a0bf4026803d0076004422c802d00160b5c228823107fe0c3c069813101ea01540ea8077004a008c0ef80d903a60014193406382c20cc201dc03b009b004400783fc8077011401e804d00ca0044031845908a208c401d818480cb0044224406384ee114c18a842a809b00441e84045807a01140018189072500ee1948335007606bc1a2404580060b0201ec03d00260ec41ba403d853e0ec4009403584ee0fa2005c0dd001600d4001800905ea0bdc09a818b04ad002e1b6803d00160fda01ec0350016000c13c803d023e02541f380c3041202d41708169015a08c41ad403d80160f9201ac03506e5001625683350392001404840358026000c0048395061e0cec069815d026a064c01a822b001a0e3a01ac30f0006002419d81bd011e0a62001c04500fe08e4001818106b1000e1b9807f007a02a4022800901660ce4058806d026e013416a822f016e000c031833b013e036c0324003808a01fc01e80a9016601b416a8235067206a40d28035008a01fc01e80b1016e02a4059806d067206a416a822f009a069409b8009011e02e4001809f01260c2c195800901be02ea05bc383019100d606980b7006607ac14a4003811200d4001403d807a0dca032c09306160cac06f80650832105c20f813f082500f603f803d00c50326008846a80c70024022808f0192039c0228339030602cc004807f028e0524136808902b609fc14082db03360ee40ee81b9075e0b3402f403d8676027c187811d01a60114004808f0532041c0f68339002e04dc03180930616085c00881e1007a1082073c27d0173060c0b7823f01710326090822d022d02c6054816f016201b205cc16f067208840c1806f0242069c0ab40b182f2051c08d407f808a08e41ca404d82f2051408d404580fe0134022812704860e7c054808d017e0aec04080b902ea04540bf4045809a049c03f8243011e0234022808a809b01fc02680e701860e7c054808d0246091c03680c902ea))) (q (q (ReplayFast.packedGroup 4 0x402b4013801e0154028845108921054082842a801f003c04f808b002a0222007c05100920dcc1428451089200fc1c381cf08ae053c226800f07fa004c0988034807f11442248207082a0006101805100aa01241b98451089204cc021804b00020c0418f803f070e0c14027801308ad015602a83d08093015402880490891015600180830879014e001843c807f0ffc1c48372805b00b40194037807e00da028c47d0022014201bc3ab062e048c01b40518896006e001801a8073097c25b8081006a00a401c4023806a008c04e404f800e0f82026c39b0961010612781e8807f05dc25c403b86d207441c640378512087201ac0e101da0202017c34704c1006e01a801b03ae0a141cb80bf005e020201ac3a9011100be1a180e2805b050c0c6401b803610fa014c1b50051004e0098032802b021c04d83030131004e0a580448013000c00a8013005a002401a402d86da044402840138026002c069833b061e0b1c01782f9014207140168135036601a41a5803b03fa0abc078824502a900b619d80a101a600b200ac441002a0b141f5401582220a6a004c0cd05b2002401284b70266082c0be82a507a60b42004c2d9019a032c069803f07160a1413681c500120b4411982e905d600540e14035819a0c44191803e805b0b64016830705a2) (ReplayFast.packedGroup 3 0x8402d40078512008c01480ef006201040304005814605040028083050a01441c183d900760d5c0e7400580020014012800b002600b2002c01b007e002c1ca83a70646028408080d704ee001400381fd081500fe005839500360e9c0998285014a0132019c21f000100b60068044804b04940164019808a003400040138036002412f8013004a00cc1288039065e005409a8193032a006402f4039850a0f3a009c083036601dc1a1803900dd0046030824f008d003e06982f900160c3c00481350316064c02f801d06f608440ec40038002000c00884408003006c029800f00aa0dcc02884510892004c1d3809f0856)) (q (ReplayFast.packedGroup 2 0xcc0018019001a0dc2001c033000600f40028009061e02340458317019e03b40148343000e00aa004c005002a097c01b8013005e002c0078009007200a400882b080270e9404e80350326005c00f805a80170054044825f012e00bc0058027056200c41448193003a095402f400b802a02240038193002e) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10690 : (runProg 5 (evenMask 217) (s10690,get4 s10690 0) p10690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h52 h66 h67 h73 h77 h82 h98 h116
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have u115 := (R u113 (R u97 Z2513 97) 113)
  have u117 := (R u113 (R u97 Z2516 97) 113)
  have u121 := (R u113 (R u97 Z2518 97) 113)
  have good : Claims4 f s10690 := ⟨⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7139 u52 52) u99 99) u116 116),(R (R Z165 u2 2) u3 3)⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R Z2783 u114 114) u117 117),(R (R (R Z7783 u52 52) u99 99) u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1238 96),Z3351,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1510,Z6252,Z1510,Z1510⟩⟩,⟨⟨Z335,(R Z2240 u99 99),(R (R (R Z7266 u52 52) u101 101) u116 116),Z335⟩,⟨(R u82 Z1016 82),Z2985,(R (R Z7834 u52 52) u116 116),(R u82 Z1016 82)⟩,⟨(R u82 Z1335 82),Z3644,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R u96 Z1601 96),(R Z6500 u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u112 Z2385 112),(R (R (R Z7606 u52 52) u101 101) u116 116),(R (R Z507 u66 66) u73 73)⟩,⟨(R u82 Z1127 82),Z3082,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1395,(R u97 Z4512 97),Z1395,Z1395⟩,⟨(R u96 Z1654 96),(R Z6640 u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R u112 Z2476 112),(R (R Z7718 u52 52) u116 116),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨Z1180,Z3207,Z1180,Z1180⟩,⟨(R u96 Z1452 96),Z5696,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z1989,(R (R Z6976 u52 52) u116 116),Z1989,Z1989⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z2146,(R Z7149 u101 101),(R u5 (R u1 Z200 1) 5)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z2797,(R (R (R Z7804 u52 52) u101 101) u116 116),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1245 96),Z3503,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u32 Z1535 32),(R (R Z6272 u52 52) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩,⟨⟨(R Z351 u67 67),(R u112 Z2281 112),Z7287,(R Z351 u67 67)⟩,⟨(R u82 Z1029 82),(R (R Z2997 u114 114) u121 121),Z7846,(R u82 Z1029 82)⟩,⟨(R u82 Z1347 82),Z3699,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u96 Z1605 96),Z6532,(R u96 Z1605 96),(R u96 Z1605 96)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u112 Z2389 112),(R (R (R Z7646 u52 52) u98 98) u116 116),(R (R Z564 u67 67) u73 73)⟩,⟨(R u82 Z1133 82),Z3108,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1402,(R u97 Z4704 97),Z1402,Z1402⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6672 u52 52) u116 116),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u77 Z705 77),(R u112 Z2480 112),(R (R Z7738 u98 98) u99 99),(R u77 Z705 77)⟩,⟨Z1189,Z3250,Z1189,Z1189⟩,⟨Z1466,Z5823,Z1466,Z1466⟩,⟨(R (R Z2024 u99 99) u101 101),(R (R (R Z6995 u52 52) u98 98) u116 116),(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z2189,Z7165,(R u5 (R u1 Z213 1) 5)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z2836 u115 115) u117 117),(R Z7809 u101 101),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z3521,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1556 96),(R Z6420 u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩⟩,⟨⟨Z383,Z2312,(R (R (R Z7371 u52 52) u101 101) u116 116),Z383⟩,⟨(R (R Z1090 u81 81) u117 117),Z3018,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u82 Z1351 82),Z3763,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z1624,(R Z6588 u99 99),Z1624,Z1624⟩⟩,⟨⟨Z595,(R u112 Z2430 112),(R (R (R Z7667 u52 52) u105 105) u116 116),Z595⟩,⟨(R u82 Z1139 82),(R (R Z3153 u117 117) u121 121),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1407,Z5529,Z1407,Z1407⟩,⟨Z1822,(R (R Z6823 u52 52) u116 116),Z1822,Z1822⟩⟩,⟨⟨(R u77 Z761 77),(R u112 Z2485 112),(R (R Z7745 u98 98) u101 101),(R u77 Z761 77)⟩,⟨Z1193,Z3262,Z1193,Z1193⟩,⟨(R u77 Z1500 77),Z5827,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2064 112),(R Z7004 u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z2209,(R (R Z7249 u98 98) u101 101),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z2891 u116 116),(R (R (R Z7818 u52 52) u105 105) u116 116),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z3560,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u96 Z1560 96),Z6444,(R u96 Z1560 96),(R u96 Z1560 96)⟩⟩,⟨⟨Z405,(R u48 Z2364 48),(R (R Z7385 u52 52) u116 116),Z405⟩,⟨Z1095,(R Z3048 u121 121),Z1095,Z1095⟩,⟨Z1374,Z3866,Z1374,Z1374⟩,⟨(R u96 Z1647 96),(R (R (R Z6608 u52 52) u101 101) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩⟩,⟨⟨Z616,(R u112 Z2472 112),(R (R Z7677 u52 52) u116 116),Z616⟩,⟨Z1148,Z3189,Z1148,Z1148⟩,⟨(R u96 Z1440 96),Z5576,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z1970,(R Z6893 u101 101),Z1970,Z1970⟩⟩,⟨⟨Z767,(R u50 (R u49 Z2530 49) 50),(R (R (R Z7756 u52 52) u98 98) u116 116),Z767⟩,⟨Z1200,(R u112 (R u96 Z3309 96) 112),Z1200,Z1200⟩,⟨Z1505,(R Z6070 u101 101),Z1505,Z1505⟩,⟨(R u112 Z2076 112),Z7029,(R u112 Z2076 112),(R u112 Z2076 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z2136,(R Z7140 u99 99),(R (R Z188 u66 66) u67 67)⟩,⟨(R u112 (R u96 Z822 96) 112),(R (R Z2785 u114 114) u117 117),(R (R (R Z7784 u52 52) u99 99) u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1241 96),Z3418,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u77 Z1511 77),(R Z6260 u99 99),(R u77 Z1511 77),(R u77 Z1511 77)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u112 Z2269 112),(R Z7269 u101 101),(R (R Z347 u67 67) u69 69)⟩,⟨(R u82 Z1017 82),(R (R Z2993 u114 114) u121 121),(R (R Z7835 u52 52) u116 116),(R u82 Z1017 82)⟩,⟨(R u82 Z1338 82),Z3649,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R u96 Z1602 96),(R Z6508 u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u112 Z2386 112),(R (R Z7618 u52 52) u116 116),(R (R Z509 u66 66) u73 73)⟩,⟨(R u82 Z1128 82),(R Z3103 u116 116),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1397,(R u97 Z4632 97),Z1397,Z1397⟩,⟨(R u96 Z1656 96),(R Z6648 u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩⟩,⟨⟨Z671,(R u112 Z2477 112),(R (R Z7720 u52 52) u116 116),Z671⟩,⟨Z1185,Z3208,Z1185,Z1185⟩,⟨(R u96 Z1456 96),Z5699,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z1990,Z6979,Z1990,Z1990⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z2178,(R (R Z7158 u52 52) u116 116),(R u5 (R u1 Z201 1) 5)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z2807,(R (R (R Z7805 u52 52) u101 101) u116 116),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1255,Z3505,Z1255,Z1255⟩,⟨(R u96 Z1546 96),Z6288,(R u96 Z1546 96),(R u96 Z1546 96)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u112 Z2286 112),(R (R Z7337 u52 52) u116 116),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1040 u116 116),Z3005,Z7847,(R Z1040 u116 116)⟩,⟨(R u82 Z1348 82),Z3704,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u96 Z1606 96),(R (R Z6572 u99 99) u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩,⟨⟨Z565,(R u112 Z2390 112),(R (R (R Z7654 u52 52) u99 99) u116 116),Z565⟩,⟨(R u82 Z1134 82),Z3109,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1404,(R u97 Z4720 97),Z1404,Z1404⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6696,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u77 Z706 77),(R u112 Z2481 112),(R (R (R Z7741 u98 98) u101 101) u105 105),(R u77 Z706 77)⟩,⟨Z1190,Z3252,Z1190,Z1190⟩,⟨Z1484,Z5824,Z1484,Z1484⟩,⟨(R (R Z2025 u99 99) u101 101),(R Z6996 u98 98),(R (R Z2025 u99 99) u101 101),(R (R Z2025 u99 99) u101 101)⟩⟩⟩,⟨⟨⟨Z247,Z2203,(R Z7178 u98 98),Z247⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z2838 u115 115),(R Z7812 u101 101),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1301 u73 73) u81 81),Z3555,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u96 Z1557 96),(R Z6424 u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩⟩,⟨⟨Z392,(R u77 Z2331 77),(R Z7374 u101 101),Z392⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R Z3023 u51 51) u57 57),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u82 Z1353 82),Z3823,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u96 Z1643 96),(R Z6596 u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨Z606,(R u112 Z2431 112),(R (R Z7673 u52 52) u116 116),Z606⟩,⟨(R u82 Z1140 82),(R (R Z3156 u117 117) u121 121),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1408,Z5560,Z1408,Z1408⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6871 u52 52) u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩⟩,⟨⟨(R u77 Z762 77),(R u112 Z2487 112),(R (R (R (R Z7748 u52 52) u98 98) u105 105) u116 116),(R u77 Z762 77)⟩,⟨Z1194,(R u48 (R u32 Z3280 32) 48),Z1194,Z1194⟩,⟨(R u77 Z1502 77),Z5828,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2065 112),(R (R (R Z7010 u52 52) u101 101) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z2234,(R (R (R Z7251 u52 52) u98 98) u116 116),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z2892 u116 116),(R (R (R Z7819 u52 52) u105 105) u116 116),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z3561,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u96 Z1561 96),Z6448,(R u96 Z1561 96),(R u96 Z1561 96)⟩⟩,⟨⟨Z459,(R u112 Z2375 112),(R Z7570 u101 101),Z459⟩,⟨(R u82 Z1122 82),(R Z3050 u115 115),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1375,Z3868,Z1375,Z1375⟩,⟨(R u96 Z1648 96),(R Z6616 u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R u112 Z2473 112),(R (R (R Z7691 u52 52) u98 98) u116 116),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨Z1161,Z3192,Z1161,Z1161⟩,⟨(R u96 Z1444 96),Z5585,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z1971 u98 98) u101 101),Z6959,(R (R Z1971 u98 98) u101 101),(R (R Z1971 u98 98) u101 101)⟩⟩,⟨⟨Z775,Z2749,(R (R (R Z7757 u52 52) u98 98) u116 116),Z775⟩,⟨(R u96 Z1229 96),(R u112 (R u96 Z3310 96) 112),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u77 Z1506 77),(R Z6140 u101 101),(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z7110 u101 101),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z2144,(R (R (R Z7146 u52 52) u101 101) u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2795,(R Z7788 u99 99),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1242 96),Z3456,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u77 Z1512 77),(R Z6264 u101 101),(R u77 Z1512 77),(R u77 Z1512 77)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u112 Z2274 112),(R (R Z7278 u52 52) u116 116),(R (R Z348 u67 67) u69 69)⟩,⟨(R u82 Z1018 82),(R (R Z2994 u114 114) u121 121),(R (R Z7836 u52 52) u116 116),(R u82 Z1018 82)⟩,⟨(R u82 Z1341 82),Z3651,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R u96 Z1603 96),Z6520,(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u112 Z2387 112),(R (R Z7620 u52 52) u116 116),(R (R Z510 u66 66) u73 73)⟩,⟨Z1129,(R Z3104 u116 116),Z1129,Z1129⟩,⟨Z1398,(R u97 Z4644 97),Z1398,Z1398⟩,⟨(R u96 Z1658 96),(R (R Z6656 u52 52) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩⟩,⟨⟨Z697,(R u112 Z2478 112),(R (R (R (R Z7735 u52 52) u98 98) u99 99) u116 116),Z697⟩,⟨Z1186,Z3222,Z1186,Z1186⟩,⟨(R u96 Z1457 96),Z5700,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z1993,(R Z6982 u98 98),Z1993,Z1993⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),(R (R Z2183 u98 98) u105 105),(R (R Z7159 u52 52) u116 116),(R u5 (R u1 Z206 1) 5)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R Z2834 u115 115) u117 117),(R (R (R Z7806 u52 52) u101 101) u116 116),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z3506,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1547 96),Z6408,(R u96 Z1547 96),(R u96 Z1547 96)⟩⟩,⟨⟨Z380,(R u112 Z2287 112),(R (R (R Z7356 u52 52) u98 98) u116 116),Z380⟩,⟨(R (R Z1064 u17 17) u53 53),Z3006,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1349,Z3706,Z1349,Z1349⟩,⟨(R u96 Z1607 96),(R (R Z6576 u99 99) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩⟩,⟨⟨Z593,(R u112 Z2428 112),(R (R (R Z7661 u52 52) u101 101) u116 116),Z593⟩,⟨Z1137,Z3134,Z1137,Z1137⟩,⟨Z1405,Z5482,Z1405,Z1405⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6700,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z715,(R u112 Z2482 112),(R (R (R (R Z7742 u52 52) u98 98) u101 101) u116 116),Z715⟩,⟨Z1191,Z3254,Z1191,Z1191⟩,⟨(R u77 Z1498 77),Z5825,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R Z2028 u99 99),(R Z6998 u98 98),(R Z2028 u99 99),(R Z2028 u99 99)⟩⟩⟩,⟨⟨⟨Z289,Z2204,(R (R Z7232 u52 52) u116 116),Z289⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z2839 u115 115) u117 117),(R Z7815 u101 101),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1302 u81 81) u121 121),Z3557,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u96 Z1558 96),(R (R Z6428 u52 52) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩⟩,⟨⟨Z403,(R u77 Z2337 77),(R (R Z7383 u52 52) u116 116),Z403⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R Z3046 u115 115) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1356,Z3854,Z1356,Z1356⟩,⟨(R u96 Z1644 96),(R Z6600 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨Z612,(R u112 Z2432 112),(R (R Z7675 u52 52) u116 116),Z612⟩,⟨Z1141,(R (R Z3157 u117 117) u121 121),Z1141,Z1141⟩,⟨Z1409,Z5561,Z1409,Z1409⟩,⟨Z1924,Z6875,Z1924,Z1924⟩⟩,⟨⟨(R u77 Z763 77),(R u50 (R u49 Z2527 49) 50),(R (R (R Z7754 u52 52) u98 98) u116 116),(R u77 Z763 77)⟩,⟨Z1197,(R u112 (R u96 Z3300 96) 112),Z1197,Z1197⟩,⟨Z1503,Z5831,Z1503,Z1503⟩,⟨(R u112 Z2070 112),(R (R Z7022 u52 52) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z2236 u99 99) u105 105),(R Z7253 u98 98),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2946,(R (R (R Z7820 u52 52) u105 105) u116 116),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1307,Z3613,Z1307,Z1307⟩,⟨(R u96 Z1599 96),(R Z6462 u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R u112 Z2376 112),(R (R Z7572 u52 52) u116 116),(R (R Z484 u2 2) u9 9)⟩,⟨Z1124,(R (R Z3051 u115 115) u121 121),Z1124,Z1124⟩,⟨Z1376,Z3878,Z1376,Z1376⟩,⟨(R u96 Z1649 96),(R Z6624 u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R u112 Z2474 112),(R (R (R Z7706 u52 52) u101 101) u116 116),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z1177,Z3193,Z1177,Z1177⟩,⟨(R u96 Z1450 96),Z5683,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z1972 u98 98) u101 101),(R Z6963 u101 101),(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z2781 u114 114) u117 117),(R (R (R (R Z7770 u52 52) u99 99) u101 101) u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1232 96),Z3320,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u77 Z1508 77),(R (R Z6148 u52 52) u116 116),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7112 u52 52) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z2145,(R Z7148 u101 101),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u82 Z920 82),Z2796,(R (R (R Z7803 u52 52) u101 101) u116 116),(R u82 Z920 82)⟩,⟨(R u96 Z1244 96),Z3500,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1514,(R Z6268 u105 105),Z1514,Z1514⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u112 Z2280 112),(R (R Z7280 u52 52) u116 116),(R (R Z349 u67 67) u69 69)⟩,⟨(R u82 Z1027 82),(R (R Z2996 u114 114) u121 121),(R (R Z7840 u52 52) u116 116),(R u82 Z1027 82)⟩,⟨(R u82 Z1342 82),Z3663,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u96 Z1604 96),Z6528,(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u112 Z2388 112),(R (R Z7637 u52 52) u116 116),(R (R Z559 u67 67) u73 73)⟩,⟨Z1131,Z3105,Z1131,Z1131⟩,⟨Z1399,(R u97 Z4648 97),Z1399,Z1399⟩,⟨(R u50 Z1726 50),(R (R Z6660 u52 52) u116 116),(R u50 Z1726 50),(R u50 Z1726 50)⟩⟩,⟨⟨(R u77 Z702 77),(R u112 Z2479 112),(R (R Z7736 u98 98) u99 99),(R u77 Z702 77)⟩,⟨Z1188,Z3248,Z1188,Z1188⟩,⟨(R u96 Z1458 96),Z5726,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z1996,(R (R Z6994 u98 98) u105 105),Z1996,Z1996⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R (R Z2184 u98 98) u105 105),(R (R Z7160 u52 52) u116 116),(R u5 (R u1 Z207 1) 5)⟩,⟨Z936,(R (R Z2835 u115 115) u117 117),(R (R (R Z7807 u52 52) u101 101) u116 116),Z936⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z3519,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1548 96),(R Z6416 u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩⟩,⟨⟨Z382,Z2295,(R Z7360 u98 98),Z382⟩,⟨Z1070,Z3009,Z1070,Z1070⟩,⟨(R u82 Z1350 82),Z3756,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u96 Z1608 96),(R (R (R Z6580 u52 52) u99 99) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩⟩,⟨⟨Z594,(R u112 Z2429 112),(R Z7664 u101 101),Z594⟩,⟨(R u82 Z1138 82),(R (R Z3152 u117 117) u121 121),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1406,Z5526,Z1406,Z1406⟩,⟨Z1818,Z6712,Z1818,Z1818⟩⟩,⟨⟨Z723,(R u112 Z2484 112),(R (R Z7743 u98 98) u101 101),Z723⟩,⟨Z1192,Z3255,Z1192,Z1192⟩,⟨Z1499,Z5826,Z1499,Z1499⟩,⟨(R u112 Z2058 112),(R Z7000 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z2205,(R (R Z7248 u98 98) u99 99),(R (R Z294 u66 66) u69 69)⟩,⟨Z967,Z2870,(R Z7816 u101 101),Z967⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z3559,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u96 Z1559 96),Z6436,(R u96 Z1559 96),(R u96 Z1559 96)⟩⟩,⟨⟨Z404,(R (R Z2342 u101 101) u105 105),(R (R Z7384 u52 52) u116 116),Z404⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R Z3047 u115 115) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1360,Z3857,Z1360,Z1360⟩,⟨(R u96 Z1645 96),(R (R Z6604 u101 101) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨Z614,(R u112 Z2436 112),(R (R Z7676 u52 52) u116 116),Z614⟩,⟨Z1145,Z3184,Z1145,Z1145⟩,⟨Z1411,Z5574,Z1411,Z1411⟩,⟨Z1966,Z6889,Z1966,Z1966⟩⟩,⟨⟨(R u77 Z764 77),(R u50 (R u49 Z2528 49) 50),(R (R (R Z7755 u52 52) u98 98) u116 116),(R u77 Z764 77)⟩,⟨Z1199,(R u112 (R u96 Z3306 96) 112),Z1199,Z1199⟩,⟨(R u77 Z1504 77),Z6054,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2071 112),(R (R Z7024 u52 52) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩⟩⟩,⟨⟨⟨Z334,(R (R Z2237 u99 99) u105 105),(R Z7255 u98 98),Z334⟩,⟨Z989,(R u50 Z2960 50),(R Z7824 u105 105),Z989⟩,⟨Z1317,Z3642,Z1317,Z1317⟩,⟨(R u96 Z1600 96),(R (R Z6472 u52 52) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u112 Z2378 112),(R (R (R Z7591 u52 52) u98 98) u116 116),(R (R Z506 u66 66) u73 73)⟩,⟨(R u82 Z1126 82),Z3081,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1380,(R u97 Z4172 97),Z1380,Z1380⟩,⟨(R u96 Z1652 96),(R (R (R Z6632 u52 52) u105 105) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R u112 Z2475 112),(R Z7709 u101 101),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨Z1178,Z3206,Z1178,Z1178⟩,⟨(R u96 Z1451 96),Z5694,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z1977,(R Z6974 u101 101),Z1977,Z1977⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z2782 u114 114) u117 117),(R (R (R Z7782 u52 52) u99 99) u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1235 96),Z3328,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u77 Z1509 77),Z6244,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7131 u52 52) u98 98) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10690 ok10690)
