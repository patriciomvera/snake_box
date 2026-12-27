import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s18235 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 2105382) (lf 22541666230281) (lf 22541666230281)) (node (lf 16980091061) (lf 16375513196) (lf 16980091061) (lf 16980091061)) (lf 62129453998121) (lf 3408225)) (node (node (lf 102815008792731) (lf 573448) (lf 102815008792731) (lf 102815008792731)) (lf 128107668906181) (lf 1007731) (lf 9372026932528314974224)) (node (node (lf 127555698294953) (lf 11007115300) (lf 127555698294953) (lf 127555698294953)) (lf 7718264917) (lf 140204578660539) (lf 8855401018067335692328)) (node (node (lf 11363716799950966136868) (lf 1098968476817391652) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6241755165) (lf 3440925) (lf 9371909869724328706120))) (node (node (node (lf 112711552966797) (lf 15570313320) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819292335) (lf 137447141638214) (lf 12819292335) (lf 12819292335)) (lf 9150666052578913616040) (lf 3309933)) (node (node (lf 1302559) (lf 76970511679500) (lf 1302559) (lf 1302559)) (lf 128656686547147) (lf 136905641205941) (lf 9371702679952213475356)) (node (node (lf 24741897609229) (lf 16510042230) (lf 24741897609229) (lf 24741897609229)) (lf 134705007206597) (lf 2089087) (lf 9371765739143089799212)) (node (node (lf 3825655849) (lf 16509747238) (lf 3825655849) (lf 3825655849)) (lf 14967070935) (lf 3195179) (lf 9372081032898448162936))) (node (node (node (lf 26939175854089) (lf 1157559260223012968) (lf 26939175854089) (lf 26939175854089)) (lf 2105533) (lf 68727060930605) (lf 3187075)) (node (node (lf 1351717) (lf 9396125708) (lf 1351717) (lf 1351717)) (lf 121509793800333) (lf 136905775538391) (lf 7822338307344378200092)) (node (node (lf 26941189349415) (lf 93469494558756) (lf 26941189349415) (lf 26941189349415)) (lf 14564384981) (lf 2105597) (lf 9371756733043346669614)) (node (node (lf 1531963) (lf 9224254835848416624682) (lf 1531963) (lf 1531963)) (lf 1826977) (lf 3440961) (lf 10805673996))) (node (node (node (lf 14228553884) (lf 1261576) (lf 14228553884) (lf 14228553884)) (lf 125358017413317) (lf 1144046262184165550) (lf 6198808649475800924176)) (node (node (lf 161631833489447) (lf 13153894414) (lf 161631833489447) (lf 161631833489447)) (lf 7583965257) (lf 136905775554793) (lf 9371756729744811786280)) (node (node (lf 7583703057) (lf 137449960325156) (lf 7583703057) (lf 7583703057)) (lf 138003542139035) (lf 3178765) (lf 8855337975369133785142)) (node (node (lf 1126004372998013082) (lf 137452107808836) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1925351) (lf 3539273) (lf 2105498)))) (node (node (node (node (lf 1188989886728896521) (lf 141303619682342) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 4228341815) (lf 137455329034356) (lf 4228341815) (lf 4228341815)) (lf 128108608430249) (lf 3195235)) (node (node (lf 119857371906203) (lf 16375513096) (lf 119857371906203) (lf 119857371906203)) (lf 1663051) (lf 137455464251635) (lf 7600770210677578252312)) (node (node (lf 58827026571307) (lf 11409768490) (lf 58827026571307) (lf 58827026571307)) (lf 745559) (lf 9298289549712696230074) (lf 9372026945722454507560)) (node (node (lf 16443220149) (lf 9224471005331995918372) (lf 16443220149) (lf 16443220149)) (lf 16980353243) (lf 3195173) (lf 8043735291414593568844))) (node (node (node (lf 112161730035853) (lf 16375881844) (lf 112161730035853) (lf 112161730035853)) (node (lf 9371806279240076607646) (lf 9003056054142271029322) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7315742763) (lf 3457393)) (node (node (lf 12819095707) (lf 7231862344203410636812) (lf 12819095707) (lf 12819095707)) (lf 44535388921925) (lf 9298276040563618513076) (lf 9371720694350722990108)) (node (node (lf 59926403915789) (lf 1099005862762938472) (lf 59926403915789) (lf 59926403915789)) (lf 1761367) (lf 140204578889919) (lf 8043618180232095678508)) (node (node (lf 8120639541) (lf 137447141638182) (lf 8120639541) (lf 8120639541)) (lf 14967038159) (lf 3522863) (lf 2214707208))) (node (node (node (lf 82209907429036952849055752) (lf 76968364179464) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450145) (lf 13429788193594314407980) (lf 3277179)) (node (node (lf 160532187643941) (lf 909804095509413900) (lf 160532187643941) (lf 160532187643941)) (lf 1695823) (lf 9372063017957968363734) (lf 9371873816738053865500)) (node (node (lf 11879702699) (lf 8560054952304818077732) (lf 11879702699) (lf 11879702699)) (lf 16711885013) (lf 3219847) (lf 9371765743541136310324)) (node (node (lf 11585104751533025091626) (lf 8560199070791429079082) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1810593) (lf 3178821) (lf 10805788686))) (node (node (node (lf 1499289) (lf 10335649800) (lf 1499289) (lf 1499289)) (lf 1468220762757857351) (lf 13577380161131920359472) (lf 8043537100045640073232)) (node (node (lf 22542605918217) (lf 884750) (lf 22542605918217) (lf 22542605918217)) (lf 14027448521) (lf 9445854497302812360888) (lf 9371765736944066543656)) (node (node (lf 16174686383) (lf 9076680879959936892964) (lf 16174686383) (lf 16174686383)) (lf 138003407790235) (lf 3326221) (lf 9371873831031705026614)) (node (node (lf 8389107771) (lf 16375513158) (lf 8389107771) (lf 8389107771)) (lf 16443580645) (lf 3260747) (lf 765702099425329185)))) (node (node (node (node (lf 42333143965709) (lf 93469293772842) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228309039) (lf 9076897070334237114436) (lf 4228309039) (lf 4228309039)) (lf 136905372803241) (lf 3342691)) (node (node (lf 1286173) (lf 127550328717320) (lf 1286173) (lf 1286173)) (lf 1486246156383649867) (lf 68727597867093) (lf 9371846792941266337816)) (node (node (lf 1342130966965370923) (lf 1098971777902477354) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 1744981) (lf 114852675792889672658288700) (lf 7600842279266732589100)) (node (node (lf 65424767508519) (lf 93463186325542) (lf 65424767508519) (lf 65424767508519)) (lf 14832803997) (lf 3162407) (lf 9372081008709192351820))) (node (node (node (lf 43433863553039) (lf 16778535034) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564861) (lf 1126010965705195594) (lf 1564861) (lf 1564861)) (lf 2056427) (lf 3178869)) (node (node (lf 270367) (lf 9395552268) (lf 270367) (lf 270367)) (lf 59928551710733) (lf 9298276040562678857908) (lf 7600869292068403839004)) (node (node (lf 95119232770189) (lf 765702099425345572) (lf 95119232770189) (lf 95119232770189)) (lf 7986667591) (lf 17114783967) (lf 7896134299634698403884)) (node (node (lf 12416639145) (lf 127554758180906) (lf 12416639145) (lf 12416639145)) (lf 17114587295) (lf 3359031) (lf 17247551496))) (node (node (node (lf 12147990681) (lf 93461307047944) (lf 12147990681) (lf 12147990681)) (lf 1613893) (lf 16175161551) (lf 3359103)) (node (node (lf 125906229502117) (lf 107762474844174) (lf 125906229502117) (lf 125906229502117)) (lf 52232104534031) (lf 9372063017957162926262) (lf 9372026940224896368670)) (node (node (lf 3288719405) (lf 9224137738959569895460) (lf 3288719405) (lf 3288719405)) (lf 16711884953) (lf 3416479) (lf 7600977391653600460852)) (node (node (lf 105015911211163) (lf 1125993373519151146) (lf 105015911211163) (lf 105015911211163)) (lf 2105553) (lf 3342661) (lf 1056782))) (node (node (node (lf 1761439) (lf 1107975676205760520) (lf 1761439) (lf 1761439)) (lf 179226167328839) (lf 16174948529) (lf 8043591143241168617488)) (node (node (lf 57727112224777) (lf 107756837699598) (lf 57727112224777) (lf 57727112224777)) (lf 16174948557) (lf 2056315) (lf 7896107275837910876200)) (node (node (lf 11879653521) (lf 90167201808420) (lf 11879653521) (lf 11879653521)) (lf 1126020867820175514) (lf 3293455) (lf 9372026953419035902006)) (node (node (lf 4094009373) (lf 13556875338) (lf 4094009373) (lf 4094009373)) (lf 16443547813) (lf 3195219) (lf 90164651393057)))) (node (node (node (node (lf 1207006484530069517) (lf 2105414) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12819325111) (lf 1126010965704917062) (lf 12819325111) (lf 12819325111)) (lf 9150666052579048063144) (lf 3342697)) (node (node (lf 12684861595) (lf 1108013059601661960) (lf 12684861595) (lf 12684861595)) (lf 129207314784459) (lf 139104933028083) (lf 7600770212876601507868)) (node (node (lf 128655344107691) (lf 13557252170) (lf 128655344107691) (lf 128655344107691)) (lf 12544308438262711230532) (lf 1153060609606975676) (lf 7600869300864496861228)) (node (node (lf 16577405111) (lf 13556596774) (lf 16577405111) (lf 16577405111)) (lf 8523604059) (lf 3326247) (lf 9150666042126304673878))) (node (node (node (lf 1187857) (lf 111061479538758) (lf 1187857) (lf 1187857)) (node (lf 2105535) (lf 1126034055449444460) (lf 2105535) (lf 2105535)) (lf 16846250155) (lf 3408249)) (node (node (lf 1319071) (lf 107761535320076) (lf 1319071) (lf 1319071)) (lf 121509793849541) (lf 69826975031351) (lf 7600896313666168111132)) (node (node (lf 846773498580123812) (lf 90167201546276) (lf 846773498580123812) (lf 846773498580123812)) (lf 8120901719) (lf 1056893) (lf 9371927868729675431980)) (node (node (lf 16711622837) (lf 137450362978346) (lf 16711622837) (lf 16711622837)) (lf 1827037) (lf 3506491) (lf 141303619682312))) (node (node (node (lf 12080873624) (lf 134148203331592) (lf 12080873624) (lf 12080873624)) (lf 178126521434181) (lf 1144046262452797646) (lf 3473791)) (node (node (lf 125356406538405) (lf 882795691481792526) (lf 125356406538405) (lf 125356406538405)) (lf 5436465229) (lf 113643749955258445950943288) (lf 8043555127638289121320)) (node (node (lf 3288702993) (lf 127554355527716) (lf 3288702993) (lf 3288702993)) (lf 8255135819) (lf 3178761) (lf 9371873829932193398836)) (node (node (lf 855787295844155546) (lf 127556503011396) (lf 855787295844155546) (lf 855787295844155546)) (lf 23757471850) (lf 3260743) (lf 10805788710))) (node (node (node (lf 10330573028833030774792) (lf 11408850952) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 57729259986953) (lf 8255348851) (lf 8043618164838932889616)) (node (node (lf 128105521160357) (lf 127550597431310) (lf 128105521160357) (lf 128105521160357)) (lf 16174948497) (lf 114248065300118170422165562) (lf 9371864816135868874792)) (node (node (lf 64325255864357) (lf 909817291930681380) (lf 64325255864357) (lf 64325255864357)) (lf 6241869853) (lf 3408153) (lf 9371864826031473524794)) (node (node (lf 12685107373) (lf 15570141288) (lf 12685107373) (lf 12685107373)) (lf 2023655) (lf 3391829) (lf 93469293232166))))) (node (node (node (node (node (lf 40133852274697) (lf 10805100582) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992669) (lf 16509747308) (lf 12684992669) (lf 12684992669)) (lf 66527500509225) (lf 3514795)) (node (node (lf 120407194837147) (lf 13556596744) (lf 120407194837147) (lf 120407194837147)) (lf 118761216090308) (lf 16577896691) (lf 9372062961325334003728)) (node (node (lf 1044936280432255140) (lf 882795697253416996) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 745557) (lf 9372081034555501134042) (lf 9150548923247225389096)) (node (node (lf 12416622757) (lf 1107975676206350372) (lf 12416622757) (lf 12416622757)) (lf 8389369885) (lf 3408159) (lf 9372026963314640552008))) (node (node (node (lf 94568470151309) (lf 17248878696) (lf 94568470151309) (lf 94568470151309)) (node (lf 12819226783) (lf 1108019656671526982) (lf 12819226783) (lf 12819226783)) (lf 1925227) (lf 3285391)) (node (node (lf 1288081172622204942) (lf 10335911948) (lf 1288081172622204942) (lf 1288081172622204942)) (lf 128657491853515) (lf 136905641074869) (lf 6862963500321660567580)) (node (node (lf 59926403964965) (lf 16778477690) (lf 59926403964965) (lf 59926403964965)) (lf 14832804037) (lf 14093889002893577273406) (lf 7600896322462261133356)) (node (node (lf 8120639543) (lf 16778215462) (lf 8120639543) (lf 8120639543)) (lf 14967070927) (lf 3244331) (lf 141303619682337))) (node (node (node (lf 44531361898505) (lf 1157560359734657128) (lf 44531361898505) (lf 44531361898505)) (lf 1515697) (lf 62129722466349) (lf 3195259)) (node (node (lf 29140078370853) (lf 134149814779916) (lf 29140078370853) (lf 29140078370853)) (lf 990906280989769924) (lf 136905775538359) (lf 8043699236229295472668)) (node (node (lf 34637770743847) (lf 7231889378995314442276) (lf 34637770743847) (lf 34637770743847)) (lf 16711885015) (lf 2105593) (lf 9371765740242601426990)) (node (node (lf 67624059232299) (lf 909820588183830570) (lf 67624059232299) (lf 67624059232299)) (lf 1810649) (lf 3473729) (lf 76973061971980))) (node (node (node (lf 1302681) (lf 107762474844168) (lf 1302681) (lf 1302681)) (lf 125358554284229) (lf 1144042963649282222) (lf 6641530507245635469328)) (node (node (lf 161631833538599) (lf 573454) (lf 161631833538599) (lf 161631833538599)) (lf 5436416017) (lf 136905775554777) (lf 7379517376979811090472)) (node (node (lf 11879702701) (lf 882795691616272420) (lf 11879702701) (lf 11879702701)) (lf 138003676356811) (lf 3195149) (lf 9150485880549023481910)) (node (node (lf 4094124085) (lf 13556596806) (lf 4094124085) (lf 4094124085)) (lf 1990887) (lf 3162443) (lf 10805788742)))) (node (node (node (node (lf 1188989886728962057) (lf 11409825834) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 4228341807) (lf 137455463252086) (lf 4228341807) (lf 4228341807)) (lf 136905372803301) (lf 3228003)) (node (node (lf 981886983952629915) (lf 16509747208) (lf 981886983952629915) (lf 981886983952629915)) (lf 50033081294923) (lf 2007157) (lf 9371702677753190219800)) (node (node (lf 1342104577880981547) (lf 93468823699498) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 942167) (lf 9372076526007534436538) (lf 9372062974519473537064)) (node (node (lf 16443154597) (lf 9224480012531250675748) (lf 16443154597) (lf 16443154597)) (lf 14832853149) (lf 3227941) (lf 9371900864724097204300))) (node (node (node (lf 918828892453732493) (lf 17248977012) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 516153) (lf 9076843030437243453514) (lf 516153) (lf 516153)) (lf 8255266891) (lf 3482023)) (node (node (lf 14966579355) (lf 7453223273088327909388) (lf 14966579355) (lf 14966579355)) (lf 59928551710789) (lf 9298276040563618382004) (lf 7600842270470639566876)) (node (node (lf 97318390292645) (lf 134150754304108) (lf 97318390292645) (lf 97318390292645)) (lf 5973401671) (lf 17114816735) (lf 7600977387255553949740)) (node (node (lf 8120639529) (lf 107763548586026) (lf 8120639529) (lf 8120639529)) (lf 17114587351) (lf 3391797) (lf 93469293232136))) (node (node (node (lf 936845490254913676) (lf 9395339272) (lf 936845490254913676) (lf 936845490254913676)) (lf 2105521) (lf 13429734148749316948012) (lf 3391869)) (node (node (lf 160532187676709) (lf 1044912086343794700) (lf 160532187676709) (lf 160532187676709)) (lf 44535523139599) (lf 9372063017957968363702) (lf 8043735265026314502172)) (node (node (lf 12819226795) (lf 765702103854563364) (lf 12819226795) (lf 12819226795)) (lf 14564368537) (lf 3252619) (lf 7527109350565335220276)) (node (node (lf 103916399583387) (lf 909820590465564714) (lf 103916399583387) (lf 103916399583387)) (lf 1777873) (lf 3195205) (lf 93469293232142))) (node (node (node (lf 1761433) (lf 134150754304008) (lf 1761433) (lf 1761433)) (lf 1468220762757857351) (lf 111225898279994892218925104) (lf 6862963493724590800912)) (node (node (lf 57727112241189) (lf 16375513102) (lf 57727112241189) (lf 57727112241189)) (lf 16174948559) (lf 9445854497302812229816) (lf 7527109343968265453608)) (node (node (lf 11879686313) (lf 9224254832549881741348) (lf 11879686313) (lf 11879686313)) (lf 1126021967399051466) (lf 3162383) (lf 9371900852629469298742)) (node (node (lf 4094074925) (lf 16509747270) (lf 4094074925) (lf 4094074925)) (lf 15638241477) (lf 3293515) (lf 11006148641)))) (node (node (node (node (lf 42334217707533) (lf 13154656324) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228309023) (lf 9224480030123436720196) (lf 4228309023) (lf 4228309023)) (lf 132506789159081) (lf 3178857)) (node (node (lf 1279072875734892573) (lf 134148203790344) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 1486246157188956235) (lf 68727597867061) (lf 9371864807339775852568)) (node (node (lf 102816082665643) (lf 1107978977157234730) (lf 102816082665643) (lf 102816082665643)) (lf 5973385285) (lf 114852675792886373586534460) (lf 9371729710346070769708)) (node (node (lf 65425170161703) (lf 93465736462374) (lf 65425170161703) (lf 65425170161703)) (lf 16980353229) (lf 3211559) (lf 9372026966613175435342))) (node (node (node (lf 1215997190170869775) (lf 17249026170) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1564857) (lf 9076897073632771997770) (lf 1564857) (lf 1564857)) (lf 1925323) (lf 3277173)) (node (node (lf 270365) (lf 909804095509151756) (lf 270365) (lf 270365)) (lf 59928551661581) (lf 2023543) (lf 8043591149838238384156)) (node (node (lf 103915460059277) (lf 11006165028) (lf 103915460059277) (lf 103915460059277)) (lf 16577667287) (lf 9445881521099733975230) (lf 8043708252224643252268)) (node (node (lf 16711622839) (lf 11409391658) (lf 16711622839) (lf 16711622839)) (lf 778329) (lf 3424567) (lf 111061479538696))) (node (node (node (lf 14295474329) (lf 114696) (lf 14295474329) (lf 14295474329)) (lf 46734412161093) (lf 16174932143) (lf 3383707)) (node (node (lf 98967590600869) (lf 10335649806) (lf 98967590600869) (lf 98967590600869)) (lf 14027448523) (lf 9372058511608756486326) (lf 6862963506918730334248)) (node (node (lf 3288719401) (lf 107763145932836) (lf 3288719401) (lf 3288719401)) (lf 1794139) (lf 3449251) (lf 8043699249423435006004)) (node (node (lf 138001528610987) (lf 9076897056040585953322) (lf 138001528610987) (lf 138001528610987)) (lf 1712289) (lf 3162439) (lf 111061479538702))) (node (node (node (lf 117659959279768) (lf 93461307244552) (lf 117659959279768) (lf 117659959279768)) (lf 1646665) (lf 1153054011328954544) (lf 9371765723749927010320)) (node (node (lf 89464347826477860678582280) (lf 7248330766) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14027432081) (lf 68727732068411) (lf 9371846801737359360040)) (node (node (lf 16174686377) (lf 1098968476817080356) (lf 16174686377) (lf 16174686377)) (lf 1126021967331803290) (lf 3440913) (lf 9372062982216054931510)) (node (node (lf 8389107757) (lf 134153975529546) (lf 8389107757) (lf 8389107757)) (lf 15369543845) (lf 3227987) (lf 90168611094564)))) (node (node (node (node (lf 1207006484530167821) (lf 13557309514) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12819325103) (lf 127550597431366) (lf 12819325103) (lf 12819325103)) (lf 8855486620552901755048) (lf 3178861)) (node (node (lf 121506572230797) (lf 1126027458379579400) (lf 121506572230797) (lf 121506572230797)) (lf 129207314800843) (lf 139104933028069) (lf 7527028272577902870556)) (node (node (lf 128655344124075) (lf 15570518120) (lf 128655344124075) (lf 128655344124075)) (lf 134704738771141) (lf 9445872513900345000124) (lf 8043591158634331406380)) (node (node (lf 16577454263) (lf 15570108454) (lf 16577454263) (lf 16577454263)) (lf 6376087583) (lf 3457321) (lf 9372026971011221946454))) (node (node (node (lf 9346855575561) (lf 141302814277702) (lf 9346855575561) (lf 9346855575561)) (lf 1548473) (lf 15772246187) (lf 3424633)) (node (node (lf 1319069) (lf 9395814412) (lf 1319069) (lf 1319069)) (lf 112713566560397) (lf 13798732086666477846614) (lf 8043618171436002656284)) (node (node (lf 846773498580123788) (lf 1098968476816818212) (lf 846773498580123788) (lf 846773498580123788)) (lf 8120901717) (lf 1056889) (lf 9372026947921477763116)) (node (node (lf 12416524441) (lf 882798990151155754) (lf 12416524441) (lf 12416524441)) (lf 1827033) (lf 3350935) (lf 141303753916424))) (node (node (node (lf 14228357272) (lf 137447140868104) (lf 14228357272) (lf 14228357272)) (lf 178126521466949) (lf 1144046262452797614) (lf 3539327)) (node (node (lf 125356406571173) (lf 90164651393038) (lf 125356406571173) (lf 125356406571173)) (lf 5436465169) (lf 113643749955258445950812216) (lf 9371720700947792756776)) (node (node (lf 7583703085) (lf 11006738468) (lf 7583703085) (lf 7583703085)) (lf 12765696389844770185290) (lf 3211529) (lf 9371927873127721943092)) (node (node (lf 1126004373065261226) (lf 13154222148) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1892581) (lf 3293511) (lf 1261601))) (node (node (node (lf 1515673) (lf 93463186325512) (lf 1515673) (lf 1515673)) (lf 57729259970569) (lf 958579) (lf 8043699229632225706000)) (node (node (lf 101166882300068) (lf 1108013059601661966) (lf 101166882300068) (lf 101166882300068)) (lf 6107619413) (lf 140204713140467) (lf 8043708250025619996712)) (node (node (lf 64325524299813) (lf 9076707901557701165092) (lf 64325524299813) (lf 64325524299813)) (lf 6241820749) (lf 3424537) (lf 9371864833728054919240)) (node (node (lf 16980091067) (lf 134155988795496) (lf 16980091067) (lf 16980091067)) (lf 1908841) (lf 3391835) (lf 141298653020198))))) (node (node (node (node (node (lf 40134926016521) (lf 111061479538726) (lf 40134926016521) (lf 40134926016521)) (node (lf 16980091053) (lf 16778215532) (lf 16980091053) (lf 16980091053)) (lf 1621357445551554600) (lf 3539297)) (node (node (lf 120409073901723) (lf 15570108424) (lf 120409073901723) (lf 120409073901723)) (lf 127557846040777) (lf 16846332147) (lf 9372080975723843518480)) (node (node (lf 1400875) (lf 1261606) (lf 1400875) (lf 1400875)) (lf 942165) (lf 9372081034555501134010) (lf 9150566937645734903848)) (node (node (lf 16443187381) (lf 1125990074984267812) (lf 16443187381) (lf 16443187381)) (lf 14832853205) (lf 3490079) (lf 9372062992111659581512))) (node (node (node (lf 112160656195725) (lf 1319020) (lf 112160656195725) (lf 112160656195725)) (node (lf 17114325167) (lf 1126034055449444422) (lf 17114325167) (lf 17114325167)) (lf 8255283307) (lf 3408241)) (node (node (lf 1288081174635479071) (lf 738667307253137420) (lf 1288081174635479071) (lf 1288081174635479071)) (lf 128657491869899) (lf 134705544077493) (lf 7527046286976412385308)) (node (node (lf 59927477723179) (lf 107762475171908) (lf 59927477723179) (lf 59927477723179)) (lf 16443416773) (lf 14093889002893308837950) (lf 7822257251347178405932)) (node (node (lf 3825639465) (lf 107756837699622) (lf 3825639465) (lf 3825639465)) (lf 17114587355) (lf 3309867) (lf 88520081375240))) (node (node (node (lf 44533509398537) (lf 141303619682412) (lf 44533509398537) (lf 44533509398537)) (lf 1515681) (lf 68726792233005) (lf 3219847)) (node (node (lf 1315079681447624741) (lf 135249326424076) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 990906280989769868) (lf 136905775308983) (lf 9371864809538799108124)) (node (node (lf 25841409253391) (lf 765702101304426532) (lf 25841409253391) (lf 25841409253391)) (lf 14564384921) (lf 2105585) (lf 8043618181331607306286)) (node (node (lf 67624193450027) (lf 1098971775351963690) (lf 67624193450027) (lf 67624193450027)) (lf 1810641) (lf 3522881) (lf 141296640294924))) (node (node (node (lf 12282224793) (lf 10335338504) (lf 12282224793) (lf 12282224793)) (lf 125358554316997) (lf 1974385) (lf 6862891436130552741904)) (node (node (lf 1384489) (lf 13556596750) (lf 1384489) (lf 1384489)) (lf 7583965201) (lf 136905775456473) (lf 8855256902879259574312)) (node (node (lf 11879702697) (lf 7453367401470543560740) (lf 11879702697) (lf 11879702697)) (lf 122610245001371) (lf 3244301) (lf 9371846809433940754486)) (node (node (lf 4094124077) (lf 15570108486) (lf 4094124077) (lf 4094124077)) (lf 1990891) (lf 3195211) (lf 111061480194122)))) (node (node (node (node (lf 1155085) (lf 93469293461546) (lf 1155085) (lf 1155085)) (node (lf 4228341791) (lf 9224416979728653418564) (lf 4228341791) (lf 4228341791)) (lf 128108474212521) (lf 3260771)) (node (node (lf 119859250954395) (lf 16778215432) (lf 119859250954395) (lf 119859250954395)) (lf 58829979623499) (lf 68727329415253) (lf 7600842268271616311320)) (node (node (lf 1342130966160048171) (lf 1044928582373933098) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 942171) (lf 2072701) (lf 6862972516317008347180)) (node (node (lf 1098981675520925860) (lf 11408850982) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14832804045) (lf 3309861) (lf 9372026965513663807564))) (node (node (node (lf 25840603766799) (lf 16510099574) (lf 25840603766799) (lf 25840603766799)) (node (lf 516145) (lf 9224416983027188301898) (lf 516145) (lf 516145)) (lf 8255266859) (lf 3506545)) (node (node (lf 122608365592731) (lf 9002749775282748817420) (lf 122608365592731) (lf 122608365592731)) (lf 42336231399437) (lf 9150688575524852891828) (lf 9371729701549977747484)) (node (node (lf 97318390292621) (lf 137449289236588) (lf 97318390292621) (lf 97318390292621)) (lf 7986683991) (lf 17114816703) (lf 9371864818334892130348)) (node (node (lf 8120639513) (lf 11409080362) (lf 8120639513) (lf 8120639513)) (lf 17114587343) (lf 3424565) (lf 1318920))) (node (node (node (lf 114361021759633) (lf 10334879752) (lf 114361021759633) (lf 114361021759633)) (lf 2105505) (lf 13429788191944845393964) (lf 3416479)) (node (node (lf 99517413531813) (lf 909804097791148044) (lf 99517413531813) (lf 99517413531813)) (lf 52232104534087) (lf 9372063017957968232630) (lf 9371927859933582409756)) (node (node (lf 104465417232554) (lf 9002776810074652622884) (lf 104465417232554) (lf 104465417232554)) (lf 16711885001) (lf 3318163) (lf 7600896326860307644468)) (node (node (lf 138001394393259) (lf 9224281857446180896810) (lf 138001394393259) (lf 138001394393259)) (lf 2105561) (lf 3227973) (lf 270350))) (node (node (node (lf 14429905049) (lf 11006148616) (lf 14429905049) (lf 14429905049)) (lf 179225630408775) (lf 16175145169) (lf 9371720687753653223440)) (node (node (lf 57727112241161) (lf 16509747214) (lf 57727112241161) (lf 57727112241161)) (lf 14027448465) (lf 9445854497302006923448) (lf 7600896320263237877800)) (node (node (lf 11879686289) (lf 909817289648947236) (lf 11879686289) (lf 11879686289)) (lf 999920078253801626) (lf 3211535) (lf 9371927874227233570870)) (node (node (lf 4094074909) (lf 16778215494) (lf 4094074909) (lf 4094074909)) (lf 15638241445) (lf 3342667) (lf 11007172644)))) (node (node (node (node (lf 42334217805837) (lf 17248583748) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341879) (lf 111057922768966) (lf 8523341879) (lf 8523341879)) (lf 136904835670185) (lf 3211625)) (node (node (lf 10478164998020239958028) (lf 1044946171204288520) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1486246157188972619) (lf 13724918087124272185396) (lf 9372026936926361485336)) (node (node (lf 102266259734699) (lf 13154598980) (lf 102266259734699) (lf 102266259734699)) (lf 6241820741) (lf 139105067245789) (lf 6862999537914772619308)) (node (node (lf 11437512784544570728486) (lf 13153894438) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 14832738461) (lf 3227943) (lf 9372026969911710318676))) (node (node (node (lf 1216014783430656015) (lf 1157552660737228868) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1564849) (lf 1126027458379612264) (lf 1564849) (lf 1564849)) (lf 1925291) (lf 3211639)) (node (node (lf 270361) (lf 93467883945996) (lf 270361) (lf 270361)) (lf 114912724082885) (lf 69827109511223) (lf 9371765730346996776988)) (node (node (lf 97318390243469) (lf 882795691481808932) (lf 97318390243469) (lf 97318390243469)) (lf 135254830153943) (lf 2105473) (lf 9371900847131911159852)) (node (node (lf 12416622761) (lf 134151828045866) (lf 12416622761) (lf 12416622761)) (lf 761945) (lf 3359035) (lf 141302814277640))) (node (node (node (lf 14295670937) (lf 111055640576008) (lf 14295670937) (lf 14295670937)) (lf 1459212463857270853) (lf 17114652847) (lf 3408255)) (node (node (lf 1026919682631073957) (lf 137449289236494) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14966972619) (lf 2039929) (lf 7527046293573482151976)) (node (node (lf 7583703087) (lf 11006427172) (lf 7583703087) (lf 7583703087)) (lf 6241869899) (lf 3482023) (lf 9371864822732938641460)) (node (node (lf 138001528610971) (lf 13153910852) (lf 138001528610971) (lf 138001528610971)) (lf 9445732885817342951584) (lf 3211591) (lf 17247862798))) (node (node (node (lf 1253401) (lf 311304) (lf 1253401) (lf 1253401)) (lf 57729259987013) (lf 1990771) (lf 7527109330774125920272)) (node (node (lf 89464347826477860678565896) (lf 111057922768910) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 16174948553) (lf 69827243499579) (lf 7600977385056530694184)) (node (node (lf 16174686353) (lf 1125990074983956516) (lf 16174686353) (lf 16174686353)) (lf 6241869909) (lf 3457297) (lf 9372080996614564446262)) (node (node (lf 8389107741) (lf 135253487173706) (lf 8389107741) (lf 8389107741)) (lf 1908967) (lf 3277139) (lf 1157552658589745188)))) (node (node (node (node (lf 95118293082253) (lf 15570108449) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819325087) (lf 1099005860212703302) (lf 12819325087) (lf 12819325087)) (lf 9150634525732254580904) (lf 3195245)) (node (node (lf 12684861581) (lf 137447141638152) (lf 12684861581) (lf 12684861581)) (lf 1053962173398221003) (lf 139104933028053) (lf 7600815248872875294748)) (node (node (lf 1417261) (lf 1261676) (lf 1417261) (lf 1417261)) (lf 14564368581) (lf 1153060609606779068) (lf 6863008545114027376684)) (node (node (lf 135252682408119) (lf 884774) (lf 135252682408119) (lf 135252682408119)) (lf 6376054815) (lf 3522857) (lf 9372063014101892137072))) (node (node (node (lf 26939175854093) (lf 141303619682374) (lf 26939175854093) (lf 26939175854093)) (lf 1548465) (lf 68727060930667) (lf 3449251)) (node (node (lf 1319065) (lf 111060070252556) (lf 1319065) (lf 1319065)) (lf 121509793849485) (lf 13798705064518622036022) (lf 9371846795140289593372)) (node (node (lf 846773498580074636) (lf 1107975676205776932) (lf 846773498580074636) (lf 846773498580074636)) (lf 8120901705) (lf 1056881) (lf 9372080991117006307372)) (node (node (lf 16711622825) (lf 882798992701292586) (lf 16711622825) (lf 16711622825)) (lf 1827025) (lf 3375425) (lf 738667307118895116))) (node (node (node (lf 116560313417880) (lf 10335076360) (lf 116560313417880) (lf 116560313417880)) (lf 117111747322053) (lf 1080992568866095278) (lf 6420151563962208682000)) (node (node (lf 30239724216359) (lf 311310) (lf 30239724216359) (lf 30239724216359)) (lf 7583965261) (lf 113643749955258445145505848) (lf 8043564134837543878696)) (node (node (lf 3288670225) (lf 134151425392676) (lf 3288670225) (lf 3288670225)) (lf 138003542139083) (lf 3293449) (lf 9372026952319524274228)) (node (node (lf 1126004373065261210) (lf 134153572876356) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1925349) (lf 3342663) (lf 1319066))) (node (node (node (lf 1777817) (lf 909820588183601160) (lf 1777817) (lf 1777817)) (lf 99135754527527676485861384) (lf 8255365235) (lf 9371864802941729341456)) (node (node (lf 127555161366692) (lf 137447141638158) (lf 127555161366692) (lf 127555161366692)) (lf 7718232149) (lf 140204578857179) (lf 9371873823335123632168)) (node (node (lf 11363716799950966136868) (lf 9224281854147646013476) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 8389369941) (lf 3473689) (lf 8855401035659521736776)) (node (node (lf 12685058221) (lf 135255500439656) (lf 12685058221) (lf 12685058221)) (lf 66528037642313) (lf 3318163) (lf 311329))))) (node (node (node (node (node (lf 40134926082057) (lf 141302814277670) (lf 40134926082057) (lf 40134926082057)) (node (lf 16980091037) (lf 135256305746036) (lf 16980091037) (lf 16980091037)) (lf 1621361843598065704) (lf 3162467)) (node (node (lf 102265185861787) (lf 884744) (lf 102265185861787) (lf 102265185861787)) (lf 1044953874766045380) (lf 16846348531) (lf 6420178589958019465240)) (node (node (lf 32438747504683) (lf 10335649830) (lf 32438747504683) (lf 32438747504683)) (lf 7718264919) (lf 9372081034554964132026) (lf 9371927866530652176424)) (node (node (lf 12685058213) (lf 9076897052742051069988) (lf 12685058213) (lf 12685058213)) (lf 14832853197) (lf 3178789) (lf 9372081006510169096264))) (node (node (node (lf 112161729937549) (lf 2105452) (lf 112161729937549) (lf 112161729937549)) (node (lf 17114325151) (lf 1044946171472969802) (lf 17114325151) (lf 17114325151)) (lf 7315742795) (lf 3441009)) (node (node (lf 10551960982613844549646) (lf 90169349013516) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1679437) (lf 9298276040563618513108) (lf 8043555121041219354652)) (node (node (lf 59926403964941) (lf 127553684471912) (lf 59926403964941) (lf 59926403964941)) (lf 1098999269854716100) (lf 17114816759) (lf 7896044227642150830124)) (node (node (lf 3825639449) (lf 107759387836454) (lf 3825639449) (lf 3825639449)) (lf 14967070879) (lf 3326251) (lf 141296639508488))) (node (node (node (lf 82209907429036952849072140) (lf 1157560360539963508) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 2105529) (lf 13429788193594314408012) (lf 3244411)) (node (node (lf 160531650773029) (lf 137448349712396) (lf 160531650773029) (lf 160531650773029)) (lf 990906280989720716) (lf 140204310421687) (lf 8043708243428550230044)) (node (node (lf 11142112670088899641358) (lf 7453250307880231714852) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14564368585) (lf 3187075) (lf 9371864819434403758126)) (node (node (lf 1414197357364871227) (lf 1125993373518839850) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 2105565) (lf 3547567) (lf 1157559254048997388))) (node (node (node (lf 14429708441) (lf 127553684439048) (lf 14429708441) (lf 14429708441)) (lf 47834058006599) (lf 13577380161132188794928) (lf 9371648630159615164432)) (node (node (lf 31338833174565) (lf 15570108430) (lf 31338833174565) (lf 31338833174565)) (lf 14027448525) (lf 9445854497302812360920) (lf 9150404808059149271080)) (node (node (lf 11879702673) (lf 882795694166409252) (lf 11879702673) (lf 11879702673)) (lf 138003676356763) (lf 3293453) (lf 9371864823832450269238)) (node (node (lf 4094124061) (lf 884806) (lf 4094124061) (lf 4094124061)) (lf 133056612319460) (lf 3244363) (lf 141303619993716)))) (node (node (node (node (lf 24740957921293) (lf 909820594022334506) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341883) (lf 1126007667170312260) (lf 8523341883) (lf 8523341883)) (lf 136905372803273) (lf 3309923)) (node (node (lf 119859250970779) (lf 1107993268392067080) (lf 119859250970779) (lf 119859250970779)) (lf 1486237360290627659) (lf 64329148440629) (lf 9371765728147973521432)) (node (node (lf 1342130966965354539) (lf 93468824010794) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 1522279352254513236) (lf 68727732084845) (lf 7527055302971760164908)) (node (node (lf 1499191) (lf 882798990016725030) (lf 1499191) (lf 1499191)) (lf 16980353237) (lf 3326245) (lf 9372062994310682837068))) (node (node (node (lf 43432789811215) (lf 17248993398) (lf 43432789811215) (lf 43432789811215)) (node (lf 96718788214909369626001440) (lf 1107996566927278154) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 7181262891) (lf 3539313)) (node (node (lf 999903581619609754) (lf 9076536751577721241612) (lf 999903581619609754) (lf 999903581619609754)) (lf 59929625469003) (lf 9298262528114529304756) (lf 7527082315773431414812)) (node (node (lf 103915460059301) (lf 1126034057596977268) (lf 103915460059301) (lf 103915460059301)) (lf 7986733143) (lf 140204578693311) (lf 7822347323339725979692)) (node (node (lf 12416639157) (lf 111062083518506) (lf 12416639157) (lf 12416639157)) (lf 14966972575) (lf 3522869) (lf 141300398063624))) (node (node (node (lf 936845490254913676) (lf 90162369511432) (lf 936845490254913676) (lf 936845490254913676)) (lf 9445588753034933305504) (lf 17114734827) (lf 3441021)) (node (node (lf 125905692598437) (lf 1261582) (lf 125905692598437) (lf 125905692598437)) (lf 43435743043599) (lf 9150697582724241866934) (lf 9372026939125384740892)) (node (node (lf 1450033) (lf 9076563786369625047076) (lf 1450033) (lf 1450033)) (lf 14564270233) (lf 3350935) (lf 9371783757939645825076)) (node (node (lf 138001394393243) (lf 9076843012845057409066) (lf 138001394393243) (lf 138001394393243)) (lf 1777825) (lf 3293509) (lf 1318926))) (node (node (node (lf 1499295) (lf 1098968476816801800) (lf 1499295) (lf 1499295)) (lf 179226167279687) (lf 16175145137) (lf 7600842263873569800208)) (node (node (lf 57727649128485) (lf 16778215438) (lf 57727649128485) (lf 57727649128485)) (lf 14027432137) (lf 9445854496202495295672) (lf 9371783751342576058408)) (node (node (lf 16174686381) (lf 1044925280483328036) (lf 16174686381) (lf 16174686381)) (lf 1126021967399051418) (lf 3244303) (lf 9150666024534118629430)) (node (node (lf 8389107765) (lf 127556905664586) (lf 8389107765) (lf 8389107765)) (lf 16443547845) (lf 3162451) (lf 11006910500)))) (node (node (node (node (lf 1206988891270283277) (lf 1318982) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8523341871) (lf 1098989367538040902) (lf 8523341871) (lf 8523341871)) (lf 9150666052579048063176) (lf 3309929)) (node (node (lf 10537361549) (lf 1099005860212703240) (lf 10537361549) (lf 10537361549)) (lf 120410416455883) (lf 13724936101522781667380) (lf 9372062965723380514840)) (node (node (lf 128654538801323) (lf 1261638) (lf 128654538801323) (lf 128654538801323)) (lf 7852433477) (lf 139105067245757) (lf 7527082324569524437036)) (node (node (lf 1396180759832100919) (lf 573478) (lf 1396180759832100919) (lf 1396180759832100919)) (lf 16980353181) (lf 3309863) (lf 9372062998708729348180))) (node (node (node (lf 1216014783430770703) (lf 141300398391364) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564833) (lf 9224480049914646020200) (lf 1564833) (lf 1564833)) (lf 16846250187) (lf 3252619)) (node (node (lf 270353) (lf 7453250294686092181516) (lf 270353) (lf 270353)) (lf 114912724082829) (lf 66528440148023) (lf 7527109337371195686940)) (node (node (lf 103915460010125) (lf 909817289648685092) (lf 103915460010125) (lf 103915460010125)) (lf 5973401685) (lf 1056895) (lf 9371909854331165917228)) (node (node (lf 12416622745) (lf 135251339690026) (lf 12416622745) (lf 12416622745)) (lf 106390194915959185433296928) (lf 3391803) (lf 17247862792))) (node (node (node (lf 14295670941) (lf 7247872008) (lf 14295670941) (lf 14295670941)) (lf 178125984563269) (lf 17114456239) (lf 3441023)) (node (node (lf 125355869667493) (lf 11006148622) (lf 125355869667493) (lf 125355869667493)) (lf 122059751022794) (lf 66528440393833) (lf 7600833269868454576168)) (node (node (lf 3288703017) (lf 111061680865316) (lf 3288703017) (lf 3288703017)) (lf 6376087627) (lf 3547567) (lf 8043708256622689763380)) (node (node (lf 138001260044443) (lf 111063828348996) (lf 138001260044443) (lf 138001260044443)) (lf 942187) (lf 3227975) (lf 141303619682318))) (node (node (node (lf 1261056277933719577) (lf 7248068616) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 40136939708425) (lf 7986913395) (lf 7600896307069098344464)) (node (node (lf 128104984289445) (lf 1126010965704917006) (lf 128104984289445) (lf 128104984289445)) (lf 14027399313) (lf 114248139091603013227069530) (lf 8043699242826365239336)) (node (node (lf 1482805) (lf 8560199067492894195748) (lf 1482805) (lf 1482805)) (lf 6241869901) (lf 3490065) (lf 7600977394952135344186)) (node (node (lf 12685107381) (lf 137452510462026) (lf 12685107381) (lf 12685107381)) (lf 16577798375) (lf 3293523) (lf 90167201529889)))) (node (node (node (node (lf 112711552868493) (lf 15570575464) (lf 112711552868493) (lf 112711552868493)) (node (lf 17114325179) (lf 134148204101702) (lf 17114325179) (lf 17114325179)) (lf 9150666052579047833768) (lf 3244397)) (node (node (lf 8117414157133615939724) (lf 9395355660) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 119860593524939) (lf 139104933028021) (lf 8043537106642709839900)) (node (node (lf 59926672416811) (lf 16375824500) (lf 59926672416811) (lf 59926672416811)) (lf 16443449557) (lf 1153060609204125884) (lf 7600878308063751618604)) (node (node (lf 3825655861) (lf 16375513126) (lf 3825655861) (lf 3825655861)) (lf 8523604047) (lf 3162411) (lf 9372081028500401651824))) (node (node (node (lf 44531361898509) (lf 141302814310504) (lf 44531361898509) (lf 44531361898509)) (lf 1548449) (lf 68727060930637) (lf 3473785)) (node (node (lf 1319057) (lf 127552744914956) (lf 1319057) (lf 1319057)) (lf 114912724033677) (lf 13798732086116386258998) (lf 7600977378459460927516)) (node (node (lf 1433647) (lf 1125990074983694372) (lf 1433647) (lf 1433647)) (lf 8120901657) (lf 2105599) (lf 8043591159733843034158)) (node (node (lf 16711622809) (lf 9076680883258471776298) (lf 16711622809) (lf 16711622809)) (lf 2105567) (lf 3408193) (lf 88520081588236))) (node (node (node (lf 14228553880) (lf 93468823470088) (lf 14228553880) (lf 14228553880)) (lf 1026937276964864197) (lf 1144046262452601006) (lf 7600743184681767469072)) (node (node (lf 161631296618535) (lf 11408850958) (lf 161631296618535) (lf 161631296618535)) (lf 5436448785) (lf 113643749955257345633878072) (lf 9371729708147047514152)) (node (node (lf 7583703081) (lf 135250937036836) (lf 7583703081) (lf 7583703081)) (lf 121510733373595) (lf 3326217) (lf 9371783759039157452854)) (node (node (lf 1126003273486385306) (lf 135253084520516) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1990885) (lf 3457353) (lf 1261697))) (node (node (node (lf 14564139161) (lf 13153894408) (lf 14564139161) (lf 14564139161)) (lf 128107132035269) (lf 974963) (lf 8043708236831480463376)) (node (node (lf 127555698237604) (lf 1108019656671526926) (lf 127555698237604) (lf 127555698237604)) (lf 712789) (lf 140204578857147) (lf 8043744278822639026216)) (node (node (lf 1387172460931514421) (lf 9076843009546522525732) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 6241820701) (lf 3391773) (lf 9150548940839411433544)) (node (node (lf 12685058205) (lf 137454523727976) (lf 12685058205) (lf 12685058205)) (lf 66528037642281) (lf 3375457) (lf 1318950))))))
set_option maxRecDepth 524288 in
private def p18235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f629f85430ee607cc34781ad016a2bf43b2833d0a8a1dc4289827d003e19cc0b08b0115e909f6289853f0a861dcc2a08775003a124c3a481f30d1e06b42a2877115fa1d941fe833d05c20f441e3824b04820b1c09e82510182033413e86e90bc2057c07a80c58aae167200ec53f0a861dcc0f9868f035a03142a2877115fa1d941fe833d05c215043ba853507a20f1c42284df087e18fc3b385550bbe144c13e801d04a20b1a289c53f03e61a3c57e876500062bb433941f38ed614fc2a287710a861dcc57e876507fa0cf42a087750a6a092c120851303e6015402987490d6a07bc0d484df15f618e409e855101822b6a0f9c76b0a7e150c3b9854103e61dd2289c0c50ed614fc2a287710a861dcc2a087750e42110442281f3892601543a440c58ed614fc2a287710a861dcc57e876507fa0b842a087750a6a122c06283e9082e0f8c25485c10e42056c22081f308d618942a8864b0a260e0c02b86b48b8303141f485430a82151457e841707c612a421082470b810076006853f0a8a1dc42a1877315fa1d941fe833d05c214d40d684df0c76154c57d80b50ae61ad400e867302c2012257dc00d0a7e15143b885430ee62bf43b283fd067a15043ba853515e22bfc21f8673003e1d9a062c48b0ed60c4429f85450ee2150c3b98afd0eca0ff419e85410eea0f441e3883f088210fc390876715f60b1c006801f004219cc35a8aff035606a43748749019a031257dc3250ed714fc2a287710a861dcc57e876507fa15043ba876b09222bec1318abf07de210257dc5410a7e1dd42a187730ed612442a2877115fa1d941fe83d1078e091c41b8767058e00345878b0d108a1104390801f004219cc35a8afb16092c3e1e383d10a7e15043ba85450ee22bf43b288370ece0b1c00685430ee60ff41258247107e1104390801f004219cc35a8b05035606a43748acd0e912c362a285430a820fa42538b0b87c6105a41bc43f04a620da57ec53f0a8a1dc42a0877515fa1d9c21f882696130fbc1324b0787a20934125804c95fb209c1e883cd15fa0a0a57fc5410a7e1dd40fa8383016e150c3b9853515fd2c162a0853f0eea07d41c180b70a861dcc29a849106762bfe26f8aff0c712bf629f85410eea2bf42a187730a6a094412e876b09220cec1be8b0307f6137c31c85510bf20c62581c3d1079a0a12580c5730aa601e62bd807895ff15442bf809495fb14fc2a287710a821dd422087210a861dcc1238afb835606a437485c10e912bd6006801f0ce602dc57a4af984de096457bca5b0ba52bd6172804895e715e403b4af183ea0e0c26f85130c722bbe326864a948b29140874aed87a20934125801f009d2a4e549825a95d70fd420c4ae98a8e161c0654a938ba22a0c06545cf8b1a163e2fe85ce818b1fd441a80c50b1e2a4c12d4ae787060252572c25715c70f642e484618c82181a22fc46107c2117a570c4310a0d2b7e1fc845894bb0ab452e4a89801216442acc6410ab116662cc8a8904dd2b2e1258239029917060b580cd01f5137619c853b0346084425b822f09ba2b2c2e04ad585de2b52564cac901292b0e08080ff02d62b0a268c3bf0a7e134256ec3eb04c917fe1db8aa70ca217fa56dc5ab03012b6656085248d0f0fb406c402f806200bc3434ad782c604ea56ac25d05052b3e17483a30d1a2b3c1ea8297068e0992239c54505ea11ca569c54508e51a361c2838704c91a26344802d0d192b462df822e94870f64521810c959f0ba416b4ac1958208ba566c0cd0205134616b843308b5133626683e309a118162ab86049597154c31d4ac9876e15fc3268600958f02ec1ca8021013d2b161dd82d695870fc406d4ac18b7a19463298650957f0fac1314abd812a06042c0863d0b592aee24383e6957310e41f34ab783fa063255ac3f305851fee1c9851e8ff31fe43fd824e956708640ec4ab1852229a6534810e94ef0f6453b80de954b07d45524aaf886a2ab61fc83e68adf00dc2ca86370add2aae21d82a49553149c1fc84d28b6b194c2da45258a6e0e7c2924aa78a6e1492552c539070608bc04a85bf154719342bf44698a7a11a411786290c56170a550c5390a7a112254fc6370c8d2a761f883e69537167c30dc6410c352a660c580da950f0fe42674a4f950e09b22edc5fd0bb5152e2a58a4e952f05140884a95880609ba3ccca6f0b21169e2a285430f31153e2a785a69527153c2e84a9194d20442547ca6304d92a362a78598951716641388a898a9e17722b6c6450ad92a161678a84950f176c2fe85968edf15142a1840108061dba3ccc40108061e62542c42714d729ac1ec45e78c6e179a541c54f0b1d2a0615d826494ff29bc2cf4a7d94b617ba53dc31704b517de2fe85f68beb188c2fa4a7987b229de2c986450c1129d607580c894e70ac45364a7187a20f34141842094df19042c345618c821582536c4270a9b15341494a419482179a535c60f0bd60a5252ec29314ba095a534c5a50bd717f42f5454d8bd60f642a6860e94cf0a54532c27114c729442f24a618556297e149825b14bb178c52dc6410b9129662d085490b26037a52bc2ab04b529561ec827114a71824528c6450ba9293e2d1810e949b0f645218110949718dc2d14a498a96291e30583d8948b0f64521c5a3148318dc3054a3f8b4228f6322859294770b840af840108d1) (ReplayFast.packedGroup 6 0xa1c12e806080f30fec29f85430a8a1e740d485410f3e124c0fa8383001a092c12384d901821e9c08180f10e1101ae0d480b3067e01da029c62b0b3501262a0853f0a8a1e7c1c1837d0d9e015c3ca400d960e0032013c5450a7e0f44268845e801b00341258247004e04042a285430496091c1fa841707da03ea013c545001a0f341e88283087a10241df824b048e08e402482d709a20aec0a68027026203ea024c53f0a8a117c022c5450a7e092c11c814d086a1162006c53f0a8a1a040228695016a0034384800102ba01ac2a9857300a60122035c0010a7e150c2a2879d035a0cfc05a807880d31e5402b875c80a714fc2a283d1049609340268681079a0efc16d82e305be1e4c3c1817d05ae0aec1414045801a150429f85450f3e150c3ce853507a20934125806300d201ac02986d1003a13343cd804d0d9e02c40d1821306720e7425b8681070607d45528ac9008a1eea26ec5410a7e15143cf85430f3a1244249879500aa1d72252c6530b61014e2a0853f0a8a1e7c2a1879d00a6110c3ca84910a7e150c2a2879d00d201ac00e84cd0f3612dc423433d8a8a14fc25283fd067912962a2853f094a1e0a258c24b048e2b3221fc31100b5107e2aa85748807191431a433d88061c22120c3f101b107ce2ce833d03e6110c120817d0496091c08083d1079a0a1c29f8557083e10fc289883f094b0ffc37944438a861504029805102b50cf62ce81f307a20f3414184b08483150429f85430f4215143cf83d1079a0a0c25885130f0d07ce0f9859d0a8a150c2a083d1079a092c123824103160fc425480d907c604041418416848305f458380250a8214fc2a2879f07a209341258241009e04f4342873d0026110c3e241f38b3a122c0be85450a8614fc1e883cd049a092c12381f300b601840c580fb00d601a4141804d003a2c34252879d0f0a20dc3cb41f38b3a05f419e80590a8a150c2a083d1079a0934125806b00d20a0c026801d03e60fa426e41f3879a0f44141848b0a8614fc1238ac3094a1e143858683000a07ca252c3cd07a20a0c2a2853f034612940f985130e12001434044a58a8a14fc29a87830de61af43c0843f07fe0ce4578433d8b3a122c0be818b094a015419e451387fa07cc41a82771075107e2a28543079a0f44141827d0a7e1e1434b870b000e07ca19ec5450a860f441e6824b048e03ec19e8a71050d0cf6123824b01f615142a1853f04fa155c21f833d0f0a1a5c38584010a250cf6123824b01f6155c2a2854304fa14fc29a833d0de61af434881ab07fe107a19ec247049603ec29f8535067a0ff43fa88070f6a03a4350868b035a2bc22abc5450a8609f429f879d0d2a1c243c184030a27001c3da417d8a8a150c0be85130aae0fa42ce857b14e112c61f485450a861504586841700ae12c22cec325161115ee125824701f5155e2a1853f0f1e15043c8817d048e09040c68755092620aa2a4c25b0883173c06442e182fa151429f878d0a821e44120824b027a1cb422082e10cfa1f143db803b0fa9144e2a1853f0f1e15143c685130df20ffc0be87f5100e03a43da451382fa092c123810282fb14fc2a1878f0a821e442a2878d02fa1be41ff85130e5a035c22083ed107d151e52983d88a27150c29f878f0a8a1e340be86f907fe208c2a1851301a215140be8aea8a27150c29f878f0a8a1e340be86f907fe15043c8875501b2124c1f883ed1081137620b84b187c612a20bec17d0a7e150c3c785410f2212c424984910eaa1e2c0668057005112c629f83d1049a092c258804d0cf913660598abc896314fc2a087910a8a1e3425880cd0e5a11040c58844896314fc05b817d001a03042a1878f0a821e443aa81ef035212c434981810b5a154c2c084d915ce1b1226cc5430a82025c029815b0fcd12c62a1853f0f1e0cfc0d485410f2207bc05b80c1030216ac2a88af282fb05f42a1853f0f1e15143c683fd0ef60fec581443d8496091c08043b587e22a62170c3d1049a092c027417d8a8614fc3c785410f2215143c6817d0eaa0ed421e80cd05c21cb43628441108a015c248878a887b208c29f83ed0a8615043c885450496090420c83e107c610f406b813b0a8214fc413850f106614140eb87e0887b20ac1dac53f02fa062c3aa42e18a7e05f43aa85410f2215143c683d1049a092c066872d009e0b8433e417d904e150c29f85410f2205dc41183ed0a8a1e3421e817d09520f8c23a841707b209cc0bb85410a86056c18886070a8e172412a8325102905f629f85450f1a15043c8843d0a861e3c0d481ef092605dc41183ed018214d40be85ab0b5a15442a986390c9e137c26c83b5067a14443bd847d07b2036420486090a9217542c985430a7e1e3c2a0879109261e8c0f7882307da15143c683d1049a092c20c841701ca09cc02788090cfa037c070816109ba09bc41e44ab87b22904148446b8b9e031a210c5550c51107e19f8af085c3024408e8441001e00ac3e2427d88420f6c20f41f38f621ebc13a87b482b712c41ef84aa803b14fc2a2877115fa1d9417085430ee60ff42a08775003a1c84220853502b611ac31385530af607cc34781ad016a0cf403b401d8a7e1dac2a287710a861dcc57e876507fa15043ba83d1049a092c120801d09261d2413e8767087e20fc289813d00ae013401245138a8a150c06880cd0841)) (q (ReplayFast.packedGroup 6 0xe74108819f03c6071c2da84dd01de031a25ec12303ea10f4528840314de266c2ba84bd018e2a544cb425d88c60d4c12e45758662265a29ec2cf04e114e604b80608a4702cc56444d983da1362017c02f0d1101160068044816b14dc2914047816e011a03bc0b500ed144629c851088cf14f423345738b8e16ba2b8c5c70b5115be30185848ad316ec2b4455f8b76157a2b3c5fd0acd15762fe855c8acb18f42d9455b8c9a17ea2abc64d0b6d155631186328aa718dc30f45518c6e15922a1c6450c291506322855a8a6b190431843d98c82184a117c60f07b102c62e1822e814b02c405241038a82040a025c0bf009503d60fc80f4804f00340134533868e2b5228fc5410ff5013605f804c813f02ec04f451d885e0a4a28dc53d147514662a0851e89df150c27744ed8a8613b2275c54309d513a62a184e889cf150c27340af817202ba289c53f0a65141e2a0851c89bf150428d43b78a8214620acc0bf02b108b61018ac682871194164845c822308bc1db86050b89039e07389f912b603ac53b814511d1039e07381110246290a088c7eb0fde0f6430586370b460434088811f024a08b40c981910a0d039e26f812307b2182430586070c8a18dc32085930b46161c08780e70283037406340e78246050c0a084d101c2207441080e70196078c283c22f038e16d42de44df828a235a26ec5bd045d136e21885070a1614341f1844908ca116a268c0eb01c112c6215842d084a272a249c47f0902282a248c42b06620d64533446b84da11a6528858888c30e0c063443d8c0e0f62204caf704dd0f3653182948083174c3208040848f2bdc12b41ab9002206421a83d10a7e00342a28459077e0b5c3f08247106614fc0068545086a1164164845b027e06ac1e686450c1210f423a8408888709d403643cd8a8614fc2ea859304e20f3407141ab903210d41e8853f001a151422c83bf05ae1f840d582478a8214fc0eb82470a0d06ae0d58331105d10f600685430a7e132c264824d831e0ca412641ab801a14fc2a2843508b20b2413885d5106619140d5860908130f64212882687ff15bc07143fd8bfa15c21e6c329031e13321d9c0ed01c10b6e09882c68497188c324424786d21f82006c3f9001908e60728a76801b0fd412583b30472091c0ce8b03087a003416d84b9105d092e1fa8b03087a092a1d9c83b0662210a125c3cd077e0cd4411854304960eca1e3c27114a21682141c2ab14d9092e2a182830b4e092a1d9c2830efe0ffc378439d81960e0e1ec84610b0d0df61988a54867f28f42e5433d95c6096a19dc6450baa09c218cca490c8d0a0e2a28282801b003441142e38bb609c2141c7010b4e1df2006c5430a7e003419e828308021e12170c60d07b10b6e2a2854305b61dbc3b083ff0ec50b6e2a285430dca1b9c1fe86e2850f29e407042838a8614fc19e870a84bb0b2414a424d9516038a125c3fd0e0508b653c80e2845718441ec41f58c120f620f9c32904e106ae23e882e83530f6c1304181885e2ac20bec27504ad05761ec8a5304d9012e0b6804a82b30be40ba804c8207081c28e40f582262b5a053c3b9077a0b1204ac0b303e2003c04a40a3828611a2049c59901c101e6235825880db0c5c12c406b835603d2034c2bb0049019e31686030aed019624183e900ab0fdc1f3404f88120f9a024c48307cd010e1f783e6803b007433380150cd9007600880130d510036021800d003a013c3e3401d80ca00341e385410a860f4400e815b064a0b1a00ec5450a7e00341e3801d0d9e015c3ca80490a861e742218695035a0cfc03280430a6a0f441e682c704a20fbc18c82630bf20a142a883fb0c72137a027c53f0a8a0f44125824d001a013c340804300a90196006824d0a7e15140f980430f8e0f44125804f0d0201563dc803b0fad010e29f8545003a1b3c2a0879f0a861e74248849300d101062e4825a807f0fcc131401d803a15442bf853f0a8a15043cf81f5070602cc049403d8166025200ec53f0a8a02cc2a1879d0af2007434a833f035a01da00ec00d0a7e15141e8824d0496040c29f85430a8a1e7401e879b067218042c185410f3e0e0c059800d0a6a010411581a3003a0194368839d076e029c021803f0f4d010631c853f0a8a150c3ce803d0f360ce430085830a821e7c1c180b3001a14d426e84db096e007403286d1073a0edc0be80a300861e9a01ec53f0a8a00f43ae86390b7e15043cf81f5016600342a1879d0a6a0f44126824b00ce01b4368801d0346084c11784dd00aa013c3ca8681067605740ac84df0e121cec1fd84b0807b16fc2c185790a8214fc2a2879f03ea02cc00685430f3a14d41e8824d049606a4035869500f20ecc19c879b00ce01b4368801d042608bc02586810082151429f822d007a029c03386d0808314fc2a285430f3a01e419c879b076615e40358695035216fc2c185410f3e07d4059800d0a6a019c03686d1003a084c11780a700821e9a0bec6010b06150429f85450f3e0e0c059800d0a861e7429a83d1049a092c25b801d00ca1b441ce83b7014600fc081c04b0d0101e629f85430a8a1e740d485410f3e124c29a863909be01e41fd853f0a8615143ce81a90a821e7c249817703ea0e0c0598091001a0f44126824b048e013c340801105c205f419e8103018206042d685530b02024a0bec3d1079a) (ReplayFast.packedGroup 6 0x7dc38141fb881a141c0fd81188ec710ec3b0c6f305411d7622c873d88c605a456946f387e616141518261068e0e8c1c282e903c11ba61568256808b04c402286e90de6036a39dc13f022d1c0608c811701ae036c37881f70e011bce0fb86f28e1710d408b470983ae0232381c43b0d6a045c380c21b0de705940ef46f181b606d406b46e9826201140da80da8dcf279413b89d8813b061c04e46e581ae07f406c46e38996134c1a184ee8da309dc12b46cf8d2e101a0e6c1cd02311af608d86a9022d1ad621d81188d5305ac0fc81de838f071c2c846a1817202ec24087dd101620c40eb80868d2f176c30b469587520782349c3f90a4e13222b1c019001215042b144b7947a294413784b701c11a4621883f501cd1a3e214810c881b0814283404f881a013a04ec09d00b116a609384bf0b520432345c35109dd1a2621885068d0b121c556460f822e086c08c45bf805200940b6804c801b0034307411f801a047a1eac00d0b7d093e0068ace83c300341ea41df801a093a0d5c1df04620782006c00d07ca06aa29fc2a705920a82013c43b07cd0036013853f001a10cc1f3444188820962341c2c904d91a062438ab88ce710e40eb811887a30d642a643bf81da037a013c3d1077e009a336c47d045d18d621c86348ccf109c2554545812e00a2109c213089914fe1ee81ab8a7e00342a281ab1596116a020c04104e1194e1fe858c8c9f0aec150462d859e18b2022c13101ad009e01382d70089193629a843c8c970c94131464995220a42323ca8d0c8b03ac06f464188ee08ba05bc42f016d18fe07580c70c7b1e6406f40b7816e0a4231dc27502b912ee26b84ba8c7311ec18b830e8b47168c087463795c6096231ac1d7023518ce14b836a8c631944553462d951e0a42315c12108c10d5e1ab80de848f09d4123462995ee09b2123c24704d9189e04f81ff00bd1896101813a8c470cc4138454b8a96175a2f6c5690bd9187e5778ad08bbf05142ef4615882a12b2309c127148911161f9811d01b605dc15384450b0a0c4424b4611859209c2307c1fd02c6093a306c50b0a0a0e24171460b89ae101a11cc11d0472035a304c317092d177e11c85de8c0f0bc456945df81ae047452145cf85620aac45c45b9817a0f2405d83cf064e016a2cdca47045e179c2ed82d08b07238413b88528aeb09e4136456f88ca10122b6c2cf052104961a981248a770cc413740b5958202d226dc5e70525006e048801a80970bcc02544bf824e0062197c1270b6902de05b85ec865b142c28181fb0a310b8e100851885a30b3c2c1826c85970a9c28e42138c3610f20e3ca6f0149068e523822f0bce163c2ef41938606096a0c8c22f059e0b8a0a1c5db04dd05062188042824b07042bb411f811202ec04d83d481cf12141f483e6816f153c08640a581d2031a01bc4f101ce0fd405b80a5028207d41178143147a047c092819103ea294401b88db11b216bc4274037948e292c0a28037152d06462f58331065a0cbc4b187f30fe20aac30188db05260b2c0a2835509b6038a0a1c141086208bc52385eb1496154c0868143028a0aac46c41418862048c0fa822f148e10f42f58a4b0aa629bc0868143027e0514155819111e205041094191866223c205bc0e7014a02dc2cd833112a902de09184bf148e0cc4525810d028a238a052c0e7126615d40d1403783ea100c51e856d006e038c16881930322071c2dc85570ade195405280b5006612ec05b853b15a116b613985ac8b37166c4aa45ad86222afa2cdc1f514a209c416788d686af28fc086421394a2100c2d68270806f07d4117856d147a17ac01b80e3052a084c1ab857f838e02942b785b88a43051407144db8326064408844bf88620fd4091822f0bd6291c525855302860a9c1f58261024607d4201822f148e154c525810f021a04fc21885eb087a29bc26d813f07ea118c2908141097d136e13f81c102460a24164829506a6136c29582d684bf151c13741a387ea10c4091825f03ea291c21e8a510806292c2a98a6f021e0434550813f0afe0b240d184628aff180c13889a484bf181c09183f508620fac1178a470bee292c2a9857f0592166c153828b0b9e097a303c1f514a209cc13789968c0b0c441324603855612aa0d1c521097e12ec0d1820b09e2032c06381e302a6071c3fe86028aff17ac2bf82908c07155c56846018382021a077c3eb07cd039e27880e701dd17f60768a768bf7291c0a28a4b021917e613a826e8bc30aac2efc25b06060a4a2eac1450219173e188830e8b9309e413745c789ae12522e2c2cf14ca0a422dfc1cf0b7d170e1f980da8b830bcc02645bf83aa093a2dec35100bd16ee0c380da8b6f0ac42dac03b003116ce09185aa8b6305dc25645af84ee09ba2d6c2c9097e148423145ab81e2031a2d4c5670b49050e0868291089604fc0a145a7840a14622d1ca7f018d166e086844b0b3304fc232845c84d317342a9844c8087121402140ef933a09a4077459383f204ea2c3c50d08ca111a134c575045e17ac4cb82690b0e0a42134c997045e17ac0fa8a51055626541f982690b0f0b3c46e458587e60992077c0ef126509a6134858385221606139857f854e09822bdca7d04b515e62428a9c8aef025c04644bd85620a42077c99d09e2048c25e8a47087a292c2a98a6f021a043c550899b0ffa))) (q (q (ReplayFast.packedGroup 6 0x59e0b3845e95fb10d408c411582620452312c16b0c4920be0d7882e95332a6408640758aba163c005825900ea0c4402f409f80b2017c1c8809e88370fac13f841a95f710e42854a1d8296287257bc43b022d1e561fc879486df0dbc1b842038406021a32dc2db0f210dbe1b783870f211376231845f07ea2b4a0f1c1e3034a13722b8c5710cb52bd601282ed0b7d0246048808683671a2c342869303660fac27745038862140a579c5bd09592bc61c2836e95df0ab414944f786b210ac27b421d83b608740444aed8336132a575c2bb04c10ba61748a448483062c12043958de60e5416347e7812e00a2174c4390fcd0a7e174829e865b11dc19645a9885216a225dc47709751e0e1f48782959f0fa45674ac788522b1a400c43310012b9e04b808688a7114c22d4a1d8292077a2f8c16b040a04ea2f7c2a7053909ae2f885ef14a2296c1358a1d04ad1e0e241878295b710e44194ad784ea272e39d85db0b1e272a53fc43714fd291621b8a4495770fdc55d4ad58682133a568c43300930fe40244acf8906138425344f9884a13e2566c483155d1cee2c685970e752b2e546873a8fcf1f9c31a417182e201322bcc4370af12b261a484ec93a32b1c25889d0958f10b42178a308f6b08dc1e4823f03ba1ed241bc837018d290e08e813f0c7d0c560bb8a428627186c2244111862a0c4c08845b189aa16c254dc35315352b0e27084ca8b7704bc2dd429f878a0ef4177836f053d2af62418abc958310dc55d4abd89c212b255cc13f14ed0d5e0c583570769026e04d85be86af036408e80e506ad2ac609880da899313842644aad89c2036c554c4ad05cb0b942544045886a0112552c393058d20ce022813110652a86490847d1245287616482a70f2125be4b783f107da2872530c42714c12a7623f89f495370a9c2514a999536112a54ac12302192a4609180a4831306240ad4a8f846a04e253fc36905451cee075873a8fcf115c1b487e694fb12044f64a79840a1412538c429135d25be4b783e912e50f3616783cd0a7929b60e9811a94d311943c34a678ace16320f9c2c903e529964ad83f313b52926524843c8407080c08c484787e20f7c1ee83690ce6075c151812f108d0c6618c84f881e705bc56940c58a3603cc062862e94ab0acc0be4a538202034a524ca5b02f9139627288f6948b0da4152462984ee18a2521c50d10792906214842d130928ee13a85dd0ba2272e136853f02f91cee063873b0c89269609f863492c711ec4fd41618a1e058247bc3330d1518a631486d091eb2564076893291e311fc4ef48db84ee09b241bc8370895236624088ee909f11ec4ae48478a3e142239ec3dd07b6149c39e8786908b04b408c406780ce1012421c09700b517061e2838d0b7d0e8615282a107420e1c1b740298046170401441ff831a07fc02d4841837213ba419c0bb017e008a0fec1ff03fa20cc11e81ff03fa0134011483f83fa07dc35a44f98a1e13e241ec0cb1077113441bc5530b1520561ef83db102920d61e582c30b7d20ce01482f3004520be10c81de8f6f0adc3db4695854a1bcc34a45038a4e140a415c0bd01760162413c1670099208e08e81c10d692066472842f11bd205629384ca8f63149c3d84809870a0e341514807885e0a52400c2d3056e0a823fec25915ee14ea3fdc27715f11fd607480a501be1cee08e873a8fe708ac0c78a8d01c11fc626a868a8fcf075c285454d860615323f0c2ff04b11f5e21382ab06791f5615385448f8f09d431b47c58f8a10ac21288f48f8b23dc21388fc89b7136c2e647bb89aa133a3d8c3df07ba1ec4151444184ee03a422047b991de109447441cd826607323dbc2bd03c11ed61b7806a8f630af414d47a7825a052408b4609885e177a301c4270c05058623d8608806f109c01b406782c2019a342c4310d09192e24f87a684270fdc10940ff87de192a07ec0ff048603f23c3c4310f0d1a4e2438aa88d17121c34944a388760a8a1d8c3490945089e11383b0837f06fc345440d872610323d7c43b023512de1f9826082070e5c0814467896e101a1b9c27b04b10b96102838f0a0d073621c81cc80cf0b94023806708cd0dc61b983b906e11e9e10081b909be0f0c27747a582c605323d1c2e508cd1e86293850a8f3f115c57040ef87ea03ba233c16108cd084e1f484e1082d022e212821280d702e405d808b0fb9014e029806a894b10e4284419789ba12940cb479d88222b4a3cdc16302791e6609080c68f2f09d412f4795886a1172041c0830f270e2c04f479188760a82251c1b9094613ba190c34b064d0c6e18d832103c11bce15182e70549171e1c382c487630ec4289432d862e171a14dc43706590a5e14d82970de51e3e21982a48f1b0fdc077478b817e02ec01247878a4e2b7a19ac33500e51e1613980e5083918f6074863d01491e0e27084a88427143c23c82128c2f14742178a68800300043d244d784f6135c12c8617080d1e060d8816502011dfe15d81a88efb0e2c1b7477b826a04dc0ef46178b1e185a273c34309cd1dd61f980d88ee704c408c47718726141a3b7c3890a0d0116098804488a70bac229811702562b4a340c3ed07ee1a02022c1170232183c02241fb872607ea3b5c43b044b089410f811a844310ec110821902351d96570850b090a1462381c3f308761bc406d80d70232) (ReplayFast.packedGroup 6 0x2b4c11e86888fa7090c56947cf89360ddc12184e8853b10dc14e47cb856a07823e4c481087912b60c583b504822c0c25647c1862e2be23dfc09700b11ede1ed83e309591ed615a84bc8f6717fc15044d78856135a3d6c38d03c11eae21582cf09ad1e8e1c88326833b11e40ce453f884e14fa3d0c2750a751e7607b80d68f170f2c562443f83ee10fa3c4c3a305ce07823bdc85f121609e44864225825608940ef43c982ca090c11a843907911d8e1a48ad489930fdc264414d846208f40a6457187f215c23b0c2b3024e113238ac2cf04d90c66212847906311b4615986d08e1716ec06c80db02d6077a238c52708621e1c3ae84710c0d1c2600086348e0706ec08046f18de20004385446b84f211ac2d547018ce6290c31a41ff80be06bc0ff46e785660cf20ffc1ff00bd199e15981291079184e21486128c5b01d41174589859e091a2bec23d048606322a0c4270556292229fc2ab0c5910862ed858f04da14fc12b433986d21c220d6c0f104f203242c48a510a82150c137800b001210142038339035a01de03b87a3084215f2326c2cf0ccd189e15f8544892b193424a405b8c4e016a365c22f04f2050a204c275081229521a2c34500b51b0606f8031001117fe04b8af483cf02ac04440b5873214dc05981e7016905ce0b9879c8ae3149c218845a83bb0bdc02640b589ea02d20a3caa70ae2051a0d5c1dd0356086c08b45238902248a289c3a506d5102e23d8888870306f40ef437f83f2077c0e9813a86f714dc16e85fe82cf05d40b3428185022afa1bccad10a250046008852286ef102c56940fb847603ea1bac37906ee1b041ba86c286ef0ddc1bd86ca86f30dfc1c083790f1103ee11e8201040a036c07d46bd83ee086c0ef43d189020f4226bc48109ad1aae522863506d2075c3cf46a988661a8615d828e8d3311fc2a3853a8d2b038c51f806a8d0723d407480f1133519be43f82751101197e13a88848cbb1b9c324c27904f627520f8c1e703e207b438a46438186136230bc3ab08c51806155847b067917ce09088c08bc703a444341c993b60ab44f8403d807a07240938121130916e608388b48b4324ac09189108ac30d2402e42038396080a2a5c48708621e8227cc23b036a027a26bc35914d512c656384b113a2109c4e6428d88f614f42e985d914a2296c2fa81f504b60a3431c44c79516037a1aec80106ba0782261c0ed09ad00060008a1c897b0004583444180021a5221fc001105d0f5600086a8808b000402243d380021eda18dc00106350f3e000877a852f000414b43c980021af21e0c0010e010ece0008702852300043b1428f80021d82006c001001909ae00083d4849f000412741e1800207820efc00103bd092653385b4833b1094117410b88f213e205fc42f0c9102f608e854a8177109c25e40b9886a03ba016c0e9019100060168353102e1eb400080bf020a02e405d80bd0fba1a841b4808710620704085832906620bfc039882d105605dc3ff819d10260f3c22087ec833b02f405d805b064a20a40ce82490c8609aa124c817031e1eb400080bf08760f4c1248a51147a0ecc07180e1103e04fc07283f70f1a130c263841d09ba09cc341410b817202ec00087dd010e070408286a1017a042c409805b06220c9418788290be62a7c135c4f91049042e00080bf020a1a843d68817017602f413b826b087e0c3a05fc00107921f72016c28f0fb90006000802c8007000c54b40018fba042c40d8001101602fc05d80230f820f04412812705210f06158882485230d4c28e85e30ac21f3c2da87ac82170da4085428f817202ec0444245859e14f4531828e847f037c01d8a88846f1574004419d848a08fc41585b907e606320c0c19d00e5042e08580b9017608fc11b81db010d042e1e087b480d710bc086402f854e185a003c5d5000728fc290400180021f9400087d3000620140a2811d017202ec00386010215001e00087d3000620140a28839046e1e9405f80b9017a16845288a3d0a42037c0c787b300e60ca41378007000a1972000c23f04921eac11b87a507820f4c16b80030002047401683530c2e07043e480b90176021a016c0b901760224035823f046e0762000c42f023a000416788030baa16942f5802f005a1472017c23f04921eaa016c353017202ec04487e2800310bc08e80b90176197c0008181016e07040a28290800300b405e80b9005e0474153878b00221efc2ea81450b4228f4000402d817202ec355802d0d31197e08e80bf047e092433781450cbe1eae153878b0275197e05c80bb03020704148c0870fb1000e1e083d305ae08dc3d28245017e02e405d823f049202f440787f9101a1f2c16780030cbe2c3c0128811054e109c31685c505220ca42f28a3d00e6063c07080070f55000e05c823f049202f4017813b017e02ec0128811054e109c31680030f55000600080de8c7f051431f43c9878202e405d83c90112021c0eb836a8a9305dc18885488a07121c2814b0f847e092409d4b0d828a037a1e7c3cf01760f2405e882b00b6062c1934b0980fa0c7c02d4b07863a0c8c0f04b0580fe017a581c1bd160305ac08045bd869216f2354c3ed0d512a1e13a8af890830d2c03946a98d0e1aa406d47f786862102067c0cd019e12ba3e1ca870a251ef63de87f702421f0a3dec123024e1ef257fc3f301ad)) (q (ReplayFast.packedGroup 6 0x161e155856c89a31344433457f8856109c496457b82ee01d22a6c47708fa24ba0a9c2ab084e054c182854c8ac7248448c8563122a245c48e8427066211fc3cb891a8ac7246448a86910ac51596213891c8ac311fc2b0456388fe247c18b87d71239158648480371239156e19885ae892f022c28782a70c0a125a0f6c3f30906062c19281ed0959113e227853a89b70cc413c85c9089f1a5c30543838706053206ec33101b9107e13b844c80ab0fb402a43bf883e16c4227437394a228f4137878501c10cfe1b9833f077d12a613a853e860f0b2425442fd885217ea12ac3d70ab609bc17e830709b609522adc5d30bae296c2f38255060214722abc2a30de62a9229bc2e70f591496079845a8a2f08d411e81da8a2b07dc0ed4513825222d2239c1230be5103e20784728a2309e452783be892b0c5c24a4375840a04ec3b784a285a70b4c1ba45078f22093c25144f787c60f9422e44ed87c61edc27684a689eb0bcc4134201881a141c10085c289db080428343798ed60de2274c16b0b250ffe091804687370ae43e5420d854e0a2a001c42f028a1a54290800307fe07942cb820d0bd6201c1cd857e89bf0d7c15244d9911a109444344a9877e166425444cf824e04844c044c9862e15ec31c44c5935623840a28994895303b420244a188fe248224fc68f024e048c454449d828a0efa18ac1ed062a2b3a00cc5a50b3e159c2c78a6f0032095c00280c689370fac130449986822102248c4850a2e12a2245c03b0ac50e060b5838088e30cc429e446790120d1c0f04461885e1146075814514ed113e06484690b91113618b87fc883f03c413c86cf0b91100623c842d0879016e1e1805a84d3109c52b82ab04d10f4621481f4876f0b3c24842d985b21e421d5c123085211820dac58d0b2e1fd2025c1b50d79007e00f804a873f08143cd439991fa28841678a30805f008c012811d005d0e5e4b883ed14350e3e1f783eb0e7a0f2c0d9438b864a017a19bc5270d261a1419b84ca86ef0e2c289437585aa07821aec47b090228221adc2bb14fd0d5e5418aca8357090c11d813d023306ac08c40b38556295c12b831104e602ca1aac19d04f703b413d8074868b09e4076854308cd032607880c8866f12843fb428d862e0a3217dc42915310b7e18f8af285b30fe42384225825e0892145c42b07a10856324866e842710a454a420f88521d82105c36306b9081e0c18b0483d3120427b4013802607a20f8c483099107b61f48abc83d30e1c3c441e3886a1e9a0cac3f106ad05ce270848307d2129c1008abc82d3133c1d584ca82a70aac0918a5f14ae0d542e685d11496154c541810f0d1e113406380cb0416054c0f48511034a187a0a7c43b0c9d053609480a4828f0ea430b414385d6118a083c5270dc5040e1a0834481bb0c5c54340d584622a3a062ca611355030e10d814d03b102d628483a50a09003610d800c81672b3c2c38212812b050c336405d88020312008c3bd08660042023c14514b2175201ec097004500c628a82c48057046457083930b4d007609485b6802b048c035401387760f0c319401185aa1d72007c00f15a60fe400882430b7a13b2008c1b9093e13a2007c011047a090c00784ef07861462007c00f0932126c3424011801e12641bb8684801f1264325800f090606fc008823b040e15842774011837e192c26f838f072e0172007c00f15a608f41db400f8c961264259848b09361274569817307ce08d40a7823d02de05a40ba877101aa040c3b7844f155e2b44228802b003a14dc008800f0e1e1c5c35286d50e56085c05981ed034a2b62007c3750966003c0ed80130061003e1ba86c30ea61bdc007867a8027005400940318e961bac35b800f0ce9005629b820f09ea149432a86511546155c00a869b01ba1aba009c6f50d7e1d443bb81a5041e02d2008c02b06ea035425981db002200c4009828b007a19dc3a686b9008e1bb201ec28b073214dc10784f5154e19543288aa30aae005408380dd0d6100560f2803c802719f400a80130cca198c33084f5018625f2018c1470062083c10b8744806314dc292865500622a8c35d80950cf1051e33f86c70eae1bec023c0130c8500c632c841f0ca20b6402380dd0d3e19a401886dc808f0b6435986710e7e00c600a8031008d037606181e30f7a1fa2008c5370966004435387290e361b6439980b3041e0e7c31881e2802312cc1cc8011098a065433587230e3a1b4c3868031042a03740a341958732083c27a8aa70caa195c2ad856506b60a2c38c86d70e221c7c0d280dd032900461cc85370022083c27a8aa70caa156c1ad828b0e620bec39740118e4e19ac3518725066e0b7c0f88010820f1a7c145869c803b00ac1ba85b9098a041c0ed801c820f1be436284d90ea9007600e86db020e19f4364828b0d9a190c383467d8d1222da083c74f0eb61d043ac81070d59136633e872d001f0694061800f09b11b6e39c873705f61cd2364c6c90dfa190e0d286428d13233409188aa8b73076c344802b0b721d7c3b3876d0e421da43a18107003a1ab614588b68b7300ac35686f90db61bbc36f801d0b711ab601583750d5a1de43968747020e030c4a046ad833e007435680dd11611ab638986430d591a2601586e10eaa1d6c3a487410eb2007406e828b116512663e787d309da13a41e1849907ce) (q (ReplayFast.packedGroup 6 0x1240d9878b071d11860008a6d03bd110629384870862152c1c4c505071214621a8c47f08f6281a1a4c47b13d10d0e4f284611359038e23d87f30dc500de23f8036801f063c071813f0ae2118c175800f05ae0e8c2814339886203ba124c4270b0d08360a285970b4a129a0a6c47b118503f623f88ec808301643d1805e806b04a4124814c8033010400c803514fe0aec4a9803501fa010453f82a7148a0b2422040fd92aa010600c803501fa008453f82bb008226ac47081ff90fe276c074820c808329fc1538a45059218a443c8a45059229fc153862910a6221c21481230bf60c2c182804081fb006401a802114fe0aec153836901fa071e44080e911c608344f340fd937621ec07480970112018c3df85491085008653f8339004219ca01ac901086e006401a81f3122e05cc021864f059203f408281ff01d2071c23d83ab11a6249c0a28510838f24a42d0846a81fb10dc00c803503e6245c32782c910c203a40e381b501fa246a0e3c437003200d448b8173008624443bd890d089e071a0ffc84d10d621a4433847b085211420e3c43705760a8c10581730086244c47b834306920d440ff4035803200d40e388d1028a218c0748b0d0b2a292c1098924838f245c21b88cf028a071c48d86471475071e48b88610d22128413b891f089a248201ac917086e00d448a40198032229c00c81c711ad0ffe243878c838f071c53f82a707fe00640a2895b0b5200ec43644418c5221b21ffc019038e0e7c4a041c780322402088c429045500d62208908803310dc00c803502220e7c1ff88b4806b006401a8111148a29fc16482a7117218a442541119146006601a84370032126c522839f059211a4243878d0aae048408888e708d6214a088c111038e22122abc9b3136204a4235887888d311a42ab88ed11d211fc214838310a5155e0a281c71116188c2eb8a4b0426221a234c9b3136e04a4311887908d2029224dc019006a10dc2ab88cf10c22474074803b025206d42ae8567001216d41398279054e126c48d45579212233c43081c7824203a40e38b0c803300d421b8019073e2454220c37110c1006601a84410032291453f82c9054e1564088855713b218a4442455991c218a442945578aae291416481450ab2277c43f833101d2131a2abc369086e155c2814559948a0b2453f82a70c52222c31186910ba6222452d8a7a8033110409088cf122a051448e8213056600644304441806a24245228a7f05920a9c4d5862910f10ffe44f8473118210a41ff85fb01d611d423f88bf0f1a231201ac441122e2914164888111c622ec074803b028a1e6432980348883245c4d6839f8c6a19cc1cf86aa868710dc3428693102a0d0c10582a3057a1102250c685086e0194250454d84ee108211fc0ed047d148e21484e5824e17ea268c7f1080d12ee23d89dc894f191410989f889431ec4272820a866f0fe419b42fd82460bf21b8c277084206d218dc429110d0aa607488db04ee1b020cfc3f9033d099e0a28212842303ac106c42907fd07ce15d864f05460fac127826083d711fc4f5417387b61dfc15d864f049e0a8a088c1210c7d03c605980f107f2128207ec5db0ae903c648280f1123202cc48083f9124203f4484856507c2158c43040fd885e114446740f18192246a033c42f045e176c21e83d914de156407882790b660024315871500cd03261fa80b381662412024c3ef009102ce08880fd096624640598173120215fc48d84d1087a29bc0fa8a3d01d6038406f82110fbe1f6c48f8861019208342d54173816603f448c81731202159407584d103ea245c0cfca3d14a2149c21880e101be063c09f869303e6118a0b9c111123502ce05980fd07de2b3407e80b30906050429183ef07ce108c0b9890082fb0c6c2534111816603f448c81110a460fac4918917085607d41178a510bd60b444674173921210f4537891d152221820a8c371064a05cc3b88ace82230fac34240b3922a05f429180b312322404491891b08561f245378a7501d6031c0f581f5147a1914143828b09ae1f7c3ed8917042205440cf82a9059a04443e340b3922a05f407e89190a4602cc491891906b210ac48f8267122d02ce491842b0165100e1ac826681671f2452d861b01662472133c22f0b1e17dc0368a6b04ce18e21b9c1291076031a0bec91501fa240448c8373123603ac48e82ab02fa245a1b9c0fd120224641b98403097312ec48c44038872039a1b9c4bb090e1384293868b09960ca40c78373097224721b9c3e909c2242c48783730805134623d891e8977247c25a891c8973048c18a44b5884e0c5c300417d84ea05f412385cb0592150c2b787868807109c2e5861d01650c561558427062a0c441348a930a1a05dc3c140fd920a03f44904371864a2b72106c17b02f205440cb40fd8ac212e448c890106e208342bf84b51246153423f81f5147a0d6420180fc896b24642bf847f12460d6417085f50b32245a106c91912460fbc192820d04c903f607e886510d61344433833101d612d425d459988fe0cc404a85ad061d15362a68923085607d448d8345122d164e07682868ac3248448089190ac210e4430891d084e158e23f84e783ea08ac51e8a830fe912e648a89210ac62a8448c8923122e094e21582e10bea0d641988699061e094c14544b5896a12e438284e70dfd) (ReplayFast.packedGroup 6 0x59c267863906a617bc0c94167851a128411785db0c460b24115854f126a259c4a181450bf6127c4818a4d023a0704573803d0fce089c0b344c983e6025426484e588660a344b4898b130610942db44c98662254c26784e505922aac3c88353054e1322272c31704e2174c2ec8a5b0bea096c54d8638899f16f434c827710dd11561648aab0f220d4c1dbc2a709c507ce04a828d088208bc2f581f312d225ec124898283e711042f640958b7207cc498893f127624f421683b70baa24dc1f58561114a24e4093809483e716e41468455051210cc16081f30942133c4c1894f09ca22ba267c4a10662133c32086990bb617dc139862305922afc2f0c311061e0d4c3c742a18f1e0d941508281856a0ae425e828103c1133e4a688ad099e17ea22ac5b90bc211542f6c3c712ad17864bd87ab131517561e382c08b7316e414482c10ba3122405c45bd931210944c045b992ae25841db895e88c310e423045b7884221c22d9c9530c06256a146c28d131611e44c342c7877a0b1a2c0c47b08fe284204ac3310116160404a45b1884e256a220c44112fa10944bc44a194822544212894a88ab1154250842d12f90a9615285af885a10a450742a5937a10944e0420b886e082c15182a505aa0f4a2d6c5d10bba09d43f0826e81770b3c05d45ab93e610ac50443ff8b56109c1ff45ab94e227c22d4c2b10c99169618b89b48b4727fc21689b08b4312044f045658afe15944dc459f941610945014595890222322c3c2cf041915fe2168429140915d64f0869113b115be4fb819d13e1159621289b282e70f840b94563913609dc5064561886607ca00ec0bb0bda0072181caf507461df217dc2c914d20bea165c31106060b2c13243958a720d2c3df408d886e0da453f83950119156623f847b144509a623f82688133077c13580990119155e24089b889bf137c16382a088af09d413b88948057115c015454990da108613b84208a8f0c5c373402b8056121457d44e38632208c045417d87de120c271817c873f00841cf45138f222aac1b2839a8a1b120423f898a8a0f291453f82c9054e18a2200c54711b50c4e200850f0625141623d8481131101a615d80970bfe01a42df864f05ee0f7413042c18582255a26dc0ed09b50b0649982c1003213e64b0842512b50b064aa895712b224cc00c8961090208ac546822f0bb61f241ec84330582257c1fc886d060f09e418342c192b224cc00c896109020b0443644ed84f203b4360826c860f0c1c136415d84f20572210c421045d0b061a281f481370b0404d44c7814200ca0d1c2ad034512b60c58476894f0ac4145410f8242043a23ec425145902fe1558145017d0a3623e828c8253049c0948930894311544a3449b8306077a24ac0d91602036a23bc06108d7036431280da88d3060c3434455885e10ac4a84441884e10ac4c2440d884e10ac50243ff885e26ca1f3c3e708f211dc50543e7940e11f4504425388fe094a18ac48306290dd62068374872711ec24a437b8a0e098219bc3db09d9057e243833680bb057c02e4343837613e2100c2b504c905961c982008097059402540038182000a015c4390055085e10b837a862b0fb455642eb87e212b2146c477131109a623d898684cf0d14441425d88fe27f2102c3d7040909360eb80f084270fd41f342118d0a277a106c1f514d629441848270840b068c182830d14bd05d61a9801b8ace006c0464163947a29bc3fa415388fe26da09ec27f0b7d038e13580c581522b9a003c45515f5000e00c80f10006001c47380c50e02237a062c0190006001c47288e9084e239c0758123018e168c2c6858b14de07042f58a4b087a1a3c09f80fd08620fe4293825d0a95001e001801901e2001c380813d01d603140a2842f0c7e083453b811d08e617ac18687d50a39031638080eb1366109c0a9848708620fe429380c5027e15c4231846505d603cc569824302ea058c4d5804901c626d20b1c427055620dc01e8512818b109c0758a7708f626d4182830d009203120a9c427136e11fc1e38342827b27c410889ae800f000c4fc801913de03c400389b10872075c31a8673027e04740b18153090e0fe42938037028214144ec850d040a09a409e87090622061429c415384262792003c9f904ce048c2cf8a6f014a2212001c01901e2001c00181d70c6a19cc09f811d02a6093431e8852849b0474167824d0427084c213863d078e222a126c4870a4e093401b4213859e280c19885e3098d054e3398635027e075c4f38153023a10c4243878d006e0c544ea4153884e07ac53b80e9110100de21884870a4e29e422040038862001c234800311be23a43e887cd09e200dc47684870f1a054c4704003859e10c40018427078e0a3410989b707fe26aa146c427059e0aac301830b0b89000e167843109e226cc0a28003031e11ac50184870a4e09343c686931402276c194828c88d710bc1e3446991c610c400389e7135a11a42138267090e1e342d289d50b1e17ac2f0446993ce26b401b89ea82a712d40a943c788e211fc2a340078032239400c80f1000e18d4339813f023a18f4441424d87ee0932003c9af13e20fd417e8123085211d423f847b000e27d44f9818f0a4e2b0a109c14505fa084c18583c6871f1a1447641438862149c1fc81430ae1093627081f1049a132a0d9c4310d0a))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c153813d04c1019e50a84251431005600a80c1002201aa00ac0671366019c2ab8007002a02cc2b288b5070621e2059c0691211019e0338217000e02cc03389f911d215942284067800e0054033835d092605461f78ad0816702cc05180070aca23a41158a8d0bc62c32059c00700ce028e1ae81510925019e09182fd02222a0c051401580ce26cc00a80670aae12c44d6817907b60f744dc89af13620d64542885103ea29441158a8d087a0f641834067802a019c19280ff0b3a0bbc14283c3069a0d3c1628337108602ca033c0150962001c1ae815502f6019c4f8415589620552033c1f303da135c167885700ce23e20f6ca3500ce22720bdca1b08a223ca00ac0150aae0fac0bcc4b1135a012646f859b135d005600384b1002a054407f82730b3a0a9c249817913ce07d452880490a7628ba0bcc49302ab10f4537812305fa028e0528852802b12c4003835d07d600544f389f1045e17ac0fa8a5105a223a2024c22f0bd607b41cc84aa802b08ac2a7843d0a6a29bc1f583fb02460bf4052885910b61ea442a83130116012400a82dd02aa05ec0bc80a2842f120450241f388f6120451c41e98bbe238a035c9b303d20d742b2806a83e30a0425b858504fe12f20f6c3590a3904561f9811480d70fcc2ef88e88023004400381e900d607b41d9811d05220a9c477808b11d5045608a877483db07a403588ef11d6237c3548433113e049c04582a7051d07a60f880be822b0d0c24a406b80d60d740f487c511de23941ac88e711d6214c25383190bfa227c0e0813f022907a60f4835d00d6233c1f981f311ca0d64539889e83d301ac1f988d503870254077c5bb061101ae258806b06ba239c47188eb10a607d426d859314a228f42a188ed031e0fe407682790b920c1c126840680d723bc25888df11ca120417085f5087a14d45238a9f0aa6179c52583f306b20a2c26b82af05961f3447588e3061e143c2228599059a0cac22481e9042e01aa008c00701de00440f681c3017e089c144829107660a9c08e8245084a09a64f6888d0b3e27fc26d8a08848b124c122808b03ea099e4f489fb140e0d14444424589260912113c0bf0926070c113842503ea0a3411cc9e313ea099c4f74227844e27da0f6c00701de00440e180bf032726c44db8879136a136c4d640bf876a090405f816b0e0500460778007032608e40f6835d04d20fe4008842503ea150c51e8a51086a278c441830713dd09a61fc81ed06ba064c21281c303ea150c51e8a51047209a42198879135a0c1c4d8426987f207d42a18a3d14a227244e1887d01da164c13c85c9060e101c0c7824d86520f943dd4193847209a41264011886a0fe41f985bb05220ecc00882b503260e6c23380f3069e017c0c18001044a116a134c3f313fe27dc14883b3054e0aec08e8011118e064c139888d01da122a126c1c3137108e60f6835d03860a54113c427044d03be00381f1049a17440e181f1047226bc244843301dd08e60f883e703860fcc213826d0471093600381f1038609a41be824c87170d940e8808e849b0e2c1f985bb012a09341848918871710944da89af0a1e1f2430d8433051e0a9c14084470a620b542328ade86fb09a40f8835d03860a52184c001086a1bc408d82c182560a860e881de852b1094146c3f304db166c1f989ad06b229cc02288ba84d3070c11c89b913ee093604a83f30b76000421a829107660a0415a812b044a0b5426e424587e626e44fb888d08760a441d98833148e0a9c08e88c70aa216d211cc42703e2089e1ae83f30b3627b20f9c13102f907c619280ff048216740c58165882a05940ad41c38386124c21481c587e6177a0e1c3f303da0d740d9c145085208e42fd417d81ae03dc3f3416787e61822023c11d01ca011a021c42b0085049623d854681370f1404d40f9877605f2078c09507a902fe0c5838a812b03e4234404988f2125a003c00711ad010e2408402801f0a0c0928a4c800f255449980950366059c007800712be070c1e34007859e001c4af847f0b65001e24284310086001c4af8331048a0a9c2ce400785120d4c07881d7000e18d2007c0950366059c16781c50092070c0074049886201241a9854b038225044a980bf12b5071604a81b302ce0b3c14481f3001e0f5c21880490b65003e29383f908620b3c1448295079a17941948a3d0d161a4c0f8800e836707140d9824d12ae14342198226849b025416083e915a2255a0d9c0950366093416089570a1a10cc4b0894112be10b4480837d05920a82126c09503661434160895712be13e41be82c915561e444808365050106ce0a882c0812b24cc0d98095059e213c2d941f386a609342a54095812a071600c8956836724cc04a801912ae256c21381b304d2161a0e1c42f128106ce04a801912ae06cc194853d0bb616c4427822e832f0eec16a851283270dec3da826280230fe42988010812b025425981930a0a24cc3f787eb12c225040a2842d045629dc52685fb151a070c0e281570a4206840cb419383e6064c2828435044f254c27c8548832714140c98441045e17ac4ad824912ad07ce28281f305120b041f5895d12c2256c22a819d0bb609c4136827306120edc13041f38882161c4ab419392d61eac4b241678f56258204ac09503e61324272828d094208bc2fb858f0bb610cc19886230592) (ReplayFast.packedGroup 6 0x3ec17d80b6812709d41fc85270126063c34984cb0652135436785f881270384049859106520f6426840fb827e03c62b8814301e502d61cb896f024a232a059ca17142a049446440a383361b8a04cc3890a1500fe12080f70316121404a83ed07ee1384248852715da077a01bc3f508621174231846f0a5a026200dc527090e10c4306803701b5003604a83ed043603c4025800d01ad00460088003000e02d401f801b0022000c4aa403f8166004407d8049003604544d680a3007d045600d83f303d2033e21489e68167004407d8049086e0fcc00d8abb0166033c48b40fb81f6045409e801b002227944408149084e279a0a4c5fd134a245a09ec01b13c504561f980fb0b76006c04a8309122d03ee1f9801b135a278c071c60911c5030e0e9843907ea14b40a5845b019211b416b83b907461d9205ac01107e6029c0274049886e1a8200dc0110006001c1f980a7009e006a018c47b13e5006e0088003000e00c41f9801b15b6038c1ad80c3009207d405a88e70d0a23b41a2885281c70fcc04a817d017704d407183ce8037004400180070062006c0eb86730146047405d889f11d223942138a73056205d411740bb8022000c00383f30062029c00d8685014602ec07d859b084e280c4fc8a0109b6221a07dc0110006001c1f981c3006102ee2dd89f513e61c2404a888309b627ba00dc0110006001c01883f30176227c46f801b148a23a416483d114a209c4198838e8037237c40c88e5006223a40938a730c260ac411783530382006a05dc0110006001c053803107e604f405d8a45019e0b240c981b3028a27e42888886817700440018007027a03ec0b388b5136e11c42eb85e7017626ca07dc0110006001c1f983ff0bbe26ba053c485014e03ea067c09507e60da40f88a4507520ebc047808903aa11ac028818080630044001800707e600c423a80cf009e03ee19282ea819f00c423a83390021029e1f980a680630044001800707e600c456d88cf01860fcc2ef890881871aa41ff40b58022000c0e28006814f0c9407f824103161852027c68506a100fe1d9812b07e616ec2308183022900c60088003000e0fcc3428031017e246c490886109b6247a018c0110006001c027803f04fe04f4053847506a20c941da82410b3a00c406740a7809e029c05a842f123102d605380110006001c0e288ce814f02d4484403f8022000c003803f06460c7425b80ff009e02541f980a7058a0db417880c3027a13ac13e841707c20f8c28480fb0a3104f60088003000e0fcc34240f988f626d2061c0110006001c25b803f0646013c16282f1063a029c29b80b5018602e40ec821f08bd02e6118818701e1013e0088003000e02d405c81f106c60ee421b804f07e603e406d877508ee169c274853315c20eb414e40f98022000c00380b5017210dc027809507e62aec0f883bb09d60d8c1dc818705c603e411a852f02761d9414d80d701860f8c209845a817310dc027809507e62aec0f883bb09d60d8c25b80b90a3e0d8c1dc843701f214bc3b2829b01860f8c16a846281f307640ef850901ee035c0b783e3083102e611881870dca03ec078852b15c102d60088003000e02541f984390b7602cc02780f904fe02e42c28323097a000c00383f3015a077c29781d3087214643b280b5049e0f8c06440b9802210e4027827f07e602e207cc0110006001c1f985bb012a10e402780ad03be074c34080b3007e12dc18e832309d6029c162851f06da0bc458584a4809f121407f804f048103260008462817316ec04a80ad03be074c2e3851f0a5a2b82059c3f30b7610e404a829105720ecc05c812b044a0d8c1bf876480cf15bc4f9403580ce109c2158a20802b11f45134011802a00d4060801113cd005601a80150182004447489f10f562812056c12b0f39005600a80350182004448e80a385220ad41f985bb032e0c241cd84bd040d01ae056838a806b005401a843b00d602cc1f7832501fe167410081fb0926028c07c828481670d74035c035002a01ac21d859d03f60ae407f83ef064a0804059828507760d341bc833702b620fc0c2843b0002149457b40b3817210ec2ce81fb07de0c9454080ff05aa065c1fa8aab03560e94231845902920004207818880d7005401a80b30876001c0358015006a02cc00380c907d602e41bd82d5054e2aac1a98923123e138c48e40c98876065c05c806b827a053c035842509b21ee44fc80c9118101ae21d822b00d60d5c442414f887604f40aa814f0455055621289e6829f01ac1ab8890827b27b44ff88ef111a231c064c0eb0e7600ec13c823681730fac140837a816710ec15d814f054601a41814035800e02e400a80c9006a10d42408357016608aa01ac035017227ba064c9f7017300d405c859d054e0a2c07f859d05de0a141e1834f058a0c944218922817302e401a8015000e0d740648435085604f42158357045504f610682cf11cd03264ff8435111a09e403585dd0e2a23ba05cc0b90b3a0a9c14589ec81732204003835d002a10d4035840d045501ae5418a8d0fe900d600a8007006a02e423a843513ee01ac059c42513e101ae2738882806b00540038035081a02e423a843507d6139c2cd8852806b27b42158007002a27b444080e9019201ac47189e711760ac401a406b86b20fac0f180970fce0474063858d0bd6)) (q (ReplayFast.packedGroup 6 0x1b203ac22f0b1e024a036c91708760324164840110c1013e1fb822100d602a40e8808f010e0d7c0288073066613040f0841d05ea1062023c00d008e0d74249800d0061011e036804f00ea062c1f8800d00222784216804711c101d6027807500d901fe03f888a80eb0904072818b07e20034008857f008e08bc42988e30b0601d203fc2770c5900c60c58241076a0fc424183150061013e00889ab001a1594036824101ca062c43c822f009e01d2036c00d002201fc03685af002201b403f88e102f2177a036c00d0aca01fc006801105c208ac1178555151a163c04981450bbe17ec53b83ed023a03940698177013201b44468161110d01b632e806c8133222424e89fa8127214c475806d04ee238a03fc0111356169400889ab001a159443c8637009f09dc4d6403f847a08ec0c3813714a500c624a82eb037a0b9200dc097043a15da007c187026e036a006c00f001a0fc400d400f801a003c018804f07e2102c01f8350809f0fb41f88962807f03b40834031801a0fc40078011097500360078475001a00c456d85bb009e0ed4120812b05d20d0c2304031801e0f5c027818b0d0a054c02380fc801b003c23a800d00620ed4120807f0b7607ac01f83f90a4e03c40a58001070206c4265407f801a003c0f5807f00620ed408e800d002227544d6803f016e279a03fc00d13c500c6006801b8692003a006c00f07ae00c456d800d076a0904072801b00fe024c0578195027e03c412e827508fe09541558a0281272a7408389ee80ff02641da401b8d220036018800f00220d4425d800d12c6041c07280d901ae060c09a801b087e0382006c00f00622b6c07c835108ea0f5c04a83f70862149c00d81c1017200342b8846308de0b240ef82190996134c208832901ae02f41384031801e004403f80310482039404980ad0186038c23f81071189038e13a83d7061a2972061c47f018627f2056c0c31539024e47884b3042100c6049843900fe003c0088351097600c44b18275029a1ba42e58a51147a150c1fc83070815024e03f800f08ea024c1da8241031603940b580ad018604ec2f8823b09222b2425740c387ae041c0cf89ef117e172c2f282ad04b60c0457740af9362041c0a940ad81260ed403f8099801e0f5c00888f1135603ec0ca409380fe003c008835101f212ec0188963020e039406c80d703060474070818f01f61a5203fc00f012a01fc2dd80930316030c385409386a202b404c81de80ff1a44007835107ee025400784750a4e006c05c800d0ae211bc135813b1566035c20884ca80a7228437388f2806f00dc474400f801e024c02980e3108e245c42383ed022a04c457b84390c1e07341058001077601fc1038183015e0d04069878100e50456451891d0566246c204824706620b2416c892081c7003c04984390782038c09585bb0022118456d818302920362071c0e3001d024e029800f02aa0fb4049811502ae238a08ac3ed01ce04c43398917087204c408b813f0ce60b3c301811513f1039e0a780e713ce16244fc409387da0fc41ef89e313de27cc13a87c1066227d404980ed11050556029800f15b600440af8485076a090409580e502aa05f44f189ef13e222f42048093066227d20aac5bb012a05520afcadb0022057c0ba817d81ce279c4fc88e9118207242c440e7884e05ec07388e282f7161c0d188ba82eb2b6c4f189ef13e222f42048331123227d40eb801a82bf16ec04a80ad02ab030c0ef40538022014c4eb8011001e27540aa88471229055600884f115b60554120814907f615d20aac01113ba038c4ec821109b621fa071c5bb012a02b423040538022003c4708053026219cc48a405393aa0b3c4ed84270b9e12aa01bc8eb096a2392007c05302aa0a241ff803701c626b44f388e30a46051448b800f1175038e14483ff01c60b3c0abc8e901cf150447340e38c76180c4fc403787da00dc07189ac806f02541f6828907fe08bc2f580e70c12068c47488cf113e0a0c301800f06a60b2409f803681cf237c12489b2816309d405888c3047e2222058c275062e1f0419f83311115014e0aa80e707e20fb40ba8053085227e44748a01028a0c5c19f888680a710f452d805311ce238c22188ea80a70b842aa81f514a208ac2a78a8d018205142fd8521152e29dc08e81e502ae063c10480e50342034c0bb815f00a6127405889e9065a27aa058c7a11115014e4f28821103a27ec4fe80b10726156c0294175936226b42d2827515f20cc44db810701da21e2073c15501ce05d40bd842913f2279c13a868514060cc43e08af914020c4424282ea82f7177c0fa88e711c6294413a853b071d05d64d789b3136226b413a8685136e0cc43e08409136a22d4242818b05be082a073c15502ea05ec211842907fe0fd44f380e715822804501841f110d05ee00885df11c6239421b8abb11da160c34c417582aa26bc4d68437157626dc34889b5083e21e2023c0d9008e036a0aac0c1002205540ba815502f30fb4008817882ab00444d589db085205520bcc4c510fe17f44ec4175935610a4532416793aa238443f84ed13b1055600889ab0bbe23820a7c2ab055a23020a4c3c902020d0c046c1d70119050e1a18100827b28ac22b844d1451045616784a90a2221a204cc4870872074c2948098820f121c04940e1890e0fe408340b78556) (ReplayFast.packedGroup 6 0x251400189c680db11fc4d0406180120fe41fa83e307b626544cb899b134209d4198887515f20c441df82eb000d010e1f182e9120900260048043132a0fe41fa899f134203744cd4043932e002602189d500862774021800900170fd44ec4009801a001c02183f90b0201841fc83e10006284c02f89bf01d6223c13c81b506ae176c2ae8619045609bc0058009080a10940d6832b034e01da030c0eb042a113a021c043001a01841fc855912e6000c512805f138a0f840368425143d01b60068973087a08ac5378a8d0fea224a030c00d07f20fd4030800700062822030c9fb04ea01b4030869880db00344c3805f13a601fc51987ab11fd010e1fa83f900da11ec18b8059000603ac04082750f8e110c22780790b96047451e8645141604fc084804304722bdc4db408187f227ac18b84c3110101fe13a83e1139501b61fa89e507ea0fe41f0806d113200344bf8003146e010c515847b00cd01b61fa841f1109019e0018a370a9a10840da842d139d017e216802c802f2bdc22f816f002d01563d7879f155500b602f8055005a238c17e89e680bf00b4028805b800629f202ac02d00a300344aa402d80a2016402a822f087a29bc016805f00b6214a02fc1f5147a08bc2ae85db01d20aa4315889e80ab016400188d900aa0514001863d0b2901560918216805b00b4429805510c1016e23985fa80b300340034055812e291c525822f07fa05142fd8a97023a07040118ae70072131a016c0e904ee15ec01640518022238400681ff000d013e0068952808f09dc29f402b94fe29141b481d7005618d2020c68d06d500ee21a8212806f11b420d403195c61b42000c05b0001005e3c884dd05e2117a006c01707da003400880310b4200d4115822f0abe2a342ed8166802f011c02280110062245400680110062005c01ac9e1084a276a00bc00d002200c42d08047002e275c4f088e10f56275200bc22f0bb608ac54685690abe00442dd843b07820474095816710fe22e447080950076077c00b81d101520242018c00d006a124c018835c806b011c006804107ba0fb401a8037026200fc08c4037806a01041f6800d006e245c02c87c501ce246201bc051006b01041ee8047006a04c401e854509ea045a01ac04107da0034060805500be00dc01a822f016a09ec440403780be0154020804f07da0fc4006803701ce019c09e827b1105017e02a805f00820fb41f8800d110227944f389ed06aa27a202fc04107da0fc4027800d07ba017c26c859f04d2107c030c4251401017e0fa80a3062e099a02dc12f03962bf202ac04700820f740c18187000300040364053881a27c421289f68083011c2dd800d002201040298ab101b6015448b8059081a246202cc05b119d015604f807d00aa128c555822d05aa14dc030405588761e4c030880915e20ef41d1865a80a701040278053122e062c006803700b6167c26c841f0b55014e0208051922e011c21d800d00a210844304041808e16ec027800d00aa036406d80e50082014c03f803514ee0a1c043813f031e1c2c1c081bb1552017c02c83e307ca0c7c08d808100e6051c19a407f81b603640b58ab1001a004421d837501de02540de81bb1552056c02c83e3063e0e44169879109be181c1de807586f21162029c04100aa03640238ab1001a026403a81bb006a017c059831102f6014a020c05501b2039402385bb009e00340088093008202b418480950376017c188807f0b3e020c3fe407f802200340fa863700fe08e413a82530ac502b606d80d902d62ac42dd800d06ea0c2404a81bd02b60c44051859f09b20cc43fd40a38c6e108432f40418126015406d80d902d603940238ab1009e00340088489013208cc04a81bd037606c402f804107960eec1a087c300ea1e2c26e813f006e29dc0588015881a005203ac05500e902660778046812710d4023408f93ce10944f6406d82360b0408b404f808e0044027806d07b60f741ef83f107da0264047823d0256024a04cc19900f6017c3b18040811f0404069812f044a028c0ef406d809e00340368051001a011c06d803101b203942dd801100ea0c2401a8095037606c41fc805f00821d8c18883cb0f1603cc27b813f01be165c2c782590107115c13a842b0ac501d602385bb01b60364558801101de06ec0d8805f00b201041c883cb09320b6c04184a280db0034023804f0062023c03a80d91562036c0b5814307ee2ac406c83430e161dac2dd806c811f0034023804f01b600c406c80e50022026404780950376010453b83cb0f1604fc0798794811f026402380d901ca0034385808783a229dc143813f031e02a4047808706ee08a204cc04701b203940088099037606c402f8059008229dc24c813f01021eba04cc0d901ca1c2c0e88ab90f5d013e0238183030e013c1ee80d10127000408b404f809e011c0c181870612062c25c4075922e01d402dc587123101560c381830612011a027c1870306011c02780d100022bda027c047009e003402a80519246109448e404f808e060c0c3843b078204ac0ef82251066062c006804f00a2245c02ac18703060c22028c22f0bee07d45288221087615340288055099a06fc27783b100b5015619486110741014605481d1011e021c1a9805100e60ca43cb8639112d013e0c1818708760f0409581df019a08941fb8055009e))) (q (q (ReplayFast.packedGroup 6 0x35400c801f03fa009200fc013000200840098027003200043d28097031a077c58480d302de02ac1e9800100460b5c0f08387003e006a011c3c505ce007c0008022804f0064012c0630f7d008e1b5801a803300043d2809715ce02240e081f903b60d4c1b4850106c20d9c00a899900320e540f080df1319006657381f90002004c00c8021848604e200cc01315ce07e400081db002a237404b808906d226641b3836109e20d4c0e0818d03be2c24069816d03c200bc15f8993003221cc023898e803f10c4004845c8027000404b80330026008c01281370036007c1c383bd056e0daa00fc097002600940008033004604dc00d8387026a0084161836507a6040c03e80a90f7e2b9c21f80728027004c01f80330002009c1c382f300420b0a009c03f000200cc00f83b5004200ac0c3801b0532004c17984f502b205c406b83db08b900fe01980010a8a034c09b801b009a0f141de880106d500ce04b8033079616fc15383c30042003403e803f1612210c04e80bb062200f40b880d7156a14641b4850306a2027c4ca40338066025c01f80bb0a8a03840f0838d070e0364421403f80f6060c3df4033812e00fa010c0970042026c019803f86ce079a019c097006612f40f0803980fa210a019c2bf004a0bdc25b402180d20fcc0078001007e076c11a8097003601041de804d03820d4c0068999005e2632000c05f010a0c940108ae703ae025c0448353038200440008999133e00cc15380830bd2092c4ce810b134500ce04b80210112000402f808506462b9c0eb836b077a16fa010c05f010a004404b80a100c602ac46e87bf097a05dc31382bf023a04c401280070072008431a813f00662ba42b5402180be021419280630f7e02ac25e862702622adc0dc806f00e20afc04b8025025a07740d4826107be0f7417c8001004200fc3e1811308b502164218063108614e40db8ae703960744042405f818a0084000809710861efc02f812d0266077c0c285c1106a0c9a02fc84300021514070805e818b008403d8029039602160f181de8053018c573402183a20312000c0970876008400085770112128c55586f303960aec15e83af03c22c241ae80dd02ee078c01480a9023a036a000c0210876000404286b5023621143b9811d0266088c0ef800701c61efc0bb818506ba01e2000c36506be10ec04b82030f6601a41e98b09020601f406e8073035e00040c640a980c602a424d87be81c701ec0318ae703f2038c09682a081c707e454781da81c300f4179854481bf00bc0ac82ed08bd037629c83210f7d036e03c800681b3018c04440d3812e00940b68544807f15dc57383a706d60e14016c0631085009e013801b07da00fa005c00b005900c6005803081a3002c2c340cf80160492066c00b0b35032600584208187002c0c840bd8016057205cc00b021d02de00581a2816b002c1b940b380161b9a058c00b0c6d02be0058382815b002c2b640a780162bba052c00b0ccd028e0058698813f002c19e409980161712049c00b04550246005843c811f002c52340878016112a041c00b05250206005810c806b0fb4053803480770fa401d407980160e7203bc00b04bd017e1c682c280b3002c117405580162b92029c00b03e9012e0048140806b09040c5832504ca059407f402b8a721efc1a5832707720f141af8063023d009e007801a802b003400a401980ee264200bc3b3025e0fcc013805502820a3c28f82b50eba005c14b804b0f3d002e00c800b00a601e401589048033017c005c00b00a6003400c808e8017002c0298079084601640da854d001a014c00c8011006901e6029800b084601e404080870122003400c808301d20a942a6858d0b2e029408480de812301e42148081001610b44d48053010e269c2838906810f01e421480111339020e029800d00321282040c0cf00f3159402980611319014e03c8053001a000c2d8895680bf268c212899c8017136402f800b00c200ac42e401788a6005a02ac4ff09fa13ec02a4061801a0062005c061001a002c03fc00d133101e64ce84271331018600380030016000c4cc405f863621e2004c0090022265c03c899d0012017c1ed847f0662018411786990bb617dc139827104c60b242f0406180be10942148061134501e61fc89a080cf0b541b2878e809703d457f804b0b85017e02f899880c3010c4c6405f932e0fe403683f51336268443a83310d96002e213899c80130024030800b00ce01e2005c0610012002c02f89aa801700241fc800b13bd019e00189e0801700241f080610016003400389d506ae177410a853a8017002c004c00900c200341fc895f001201841fc8067136e000c02f8a0a80cf0184001808100120fe41fa83e100ce01fc1ab85ac80ff28dc51587ab11f5019e0308003010200241fc83f507c201fc51b848100ce2262040c00907f227aa004c061001a002400ac003000d00260308009002a0034003847f07ea0f844f28357011e08aa00ac9ad038e00344a2802d001a10bc216896d003225d2004c06100120cc400a82750f422be42e9831114de0f6403c8a7501d605dc20384d50f6d01e602c8060802b018400683f5002a000c4ac401580c2003400383e107ea018403c8081002a0dc444240818b4600340018019129210bc4bb407987ea0cc423f869904ee1e5c4424077801a) (ReplayFast.packedGroup 5 0xc2ab89090002001445a8879015e26ca002c99d0046006400280288047008c00cc015131900164828019002a263401582b30182005409480051496154c04080b9041e021c09f84f308ca268c2b8806c800b00ac15980c1002a04a42e6825b005a00c43108567056603042e680150252162c12b80c7097e001443a40318b16032c06381a50566173412b820f010e07bc28d862f0ae605fa015c0c1002a04a400982b30062023c049807900aa154c5418087018e069402e40238056266446e8875007226740198121018204441d5856901ca1a0c48285b500460fac03382a7097a099201cc06d02a2006a015c033002600ac06888dc8057008423d8481133e265402589a280430ab410280b68027004c00a80110056275445d80150072018421d803d14fa008201ec051002900e600a800d12aa0054001803d011e179c4f1803913d900f602d801480730d640534037801a21b4001888c806b0fc4256403380322412017c4bd07361612016c48d091e0292015c001122d00a600589948027004c4d64021802e220200fc0110029005e00b8014803b005403080211555005e048816300a5005643a8015000e265c00b899911ba0b3c4828019003a267200ac02b00520fc44cb80171332011446e88b1132a005400f84811345007e01483f1008a237400f88b08057009c014c905133e11ec00c88dd003f265c00b89990b52267200bc01f002e10ec482839f10ea268c24080c9132d007e4ca8997003e006c4cf899d002e001c482839f0002268c45888750a1e019c014879106f60b241f580bd133500a615382810d0602d200fc3ef01fe09cc4cb80a3159a268200bc43b002e20cc00f8028802f005c0148481134602344824029802e26544cb843b019221d200bc43b07e60a3c1d98833054e0474013899f0052267404589a30086005a014c3b3025604bc0f8809503be01ac4824027806a02fa00ac015055a02b42f28a51059e026446d887705fe0c2c059402580c22672011c3f5006d00863c8836f070e0b1a00fc00d07e2006e23d899e8033000445840138016265a000c013003200f401280e10002007c57385170099004e009801f003203842a2803d0002006c1c381e1074e2b9c28a82350099004e00c8013072a0084421831f0afa1f9a010c029003e00641ca80010a2a08d43f3401b803e00042bb81f70035007e00c80e10a8a007c1c3836703c2008425e8038804300642a2801f06d203841c382c2803f025c0448025003e00b400c80e1015612f200fc097011200b42bb81cf012e022400c80e10a8a004c1c6801f031a0c7c0f082c3075e291200fc01904861f9a00cc0130002)) (q (ReplayFast.packedGroup 4 0xaec14783e507e62bac5408347009205cc0088001001e0a7c2df8285005e015c34380f7082a02540ef819b02d1004600980110012001c0068905001a23744d0800d0662005403f8017134626740018001001a009c4cf819d0146159c13984b7054e22c41978874802f000c0128a4507a20b2419d40158662030a008c0030022002c23f893c802300340364009800600a4003800d0032268c00a807f0022003423d899f001215e2008c011001a005c03f800d1346027c1538a7f120900560038015001a000401088b0802b00540034019800e0034240801300322414003800d000202c413b8849016621da00cc011000e003400bc311062e267c00a800100690056006890480230414001c01f0022007400c8015000616844ed802313ae10ec00b887e8047007c00c80150022000c00e89e1122a16841ac800114e622e2008c019002a004400e8019009e005200fc01f0031007600c8023002a0034003802b11060054009843515ae221400e802d109622240678886803b0054009800304a200ec23a80590bb60074016c00110c1007621a80651116188c16483e9086a0024555801d09be0d9423680748057004c00a80370f56214a011c01304ee008c058802304ee0c2c57c4023860a09dc17f80768033008c00c8940804700344c64019800a) (q (ReplayFast.packedGroup 1 0x33400940018006002400383f3001a0044000800f133e1a1421989a3002a0a3c153808b024e22c200ac007001a2672007c007004e0022000c0070012) (ReplayFast.packedGroup 0 0x10016000a000c005000e0024000807f07e6003446e80270036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18235 : (runProg 6 (evenMask 217) (s18235,get4 s18235 0) p18235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h89 h105 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s18235 := ⟨⟨⟨⟨⟨⟨Z158,(R (R (R Z6408 u25 25) u83 83) u89 89),Z158,Z158⟩,⟨(R u96 Z1558 96),(R (R (R Z7724 u25 25) u89 89) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2647,Z3759⟩,⟨⟨Z647,(R (R (R (R Z6830 u25 25) u68 68) u89 89) u99 99),Z647,Z647⟩,Z1858,(R u49 (R u41 Z2910 41) 49),Z4900⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R (R (R Z7400 u13 13) u25 25) u89 89),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,(R u41 Z2089 41),Z3147,Z5404⟩,⟨⟨(R Z1333 u10 10),(R Z7558 u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2363 48),Z3454,Z5778⟩⟩,⟨⟨⟨Z293,(R (R Z6511 u25 25) u89 89),Z293,Z293⟩,⟨(R u96 Z1603 96),(R (R Z7790 u99 99) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2680,Z3816⟩,⟨⟨Z724,(R (R Z6892 u71 71) u99 99),Z724,Z724⟩,(R (R Z1920 u69 69) u97 97),Z2987,Z5087⟩,⟨⟨Z1101,(R (R (R Z7442 u13 13) u25 25) u89 89),Z1101,Z1101⟩,Z2179,Z3211,Z5453⟩,⟨⟨(R u32 Z1418 32),(R (R (R Z7586 u25 25) u83 83) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2428 112),Z3519,Z5872⟩⟩,⟨⟨⟨Z359,Z6664,Z359,Z359⟩,(R u96 Z1651 96),Z2749,Z3866⟩,⟨⟨Z883,(R (R (R Z6987 u25 25) u89 89) u118 118),Z883,Z883⟩,Z1968,Z3028,Z5158⟩,⟨⟨Z1149,(R (R Z7501 u25 25) u89 89),Z1149,Z1149⟩,(R u112 Z2269 112),(R u112 (R u96 Z3306 96) 112),Z5520⟩,⟨⟨Z1466,Z7651,Z1466,Z1466⟩,(R u112 Z2476 112),Z3616,(R (R Z6058 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R (R (R Z6782 u13 13) u25 25) u68 68) u89 89),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R (R Z1761 u66 66) u97 97),(R u119 Z2838 119),Z4752⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z7118 u25 25) u71 71) u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u48 Z2047 48),Z3080,Z5351⟩,⟨⟨(R u32 Z1221 32),(R (R Z7521 u25 25) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2331,Z3372,Z5668⟩,⟨⟨(R Z1518 u89 89),(R (R Z7696 u25 25) u89 89),(R Z1518 u89 89),(R Z1518 u89 89)⟩,(R u113 Z2511 113),Z3660,(R (R (R Z6308 u13 13) u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6440 u83 83),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1573 32),(R (R Z7731 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2664,Z3767⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R Z6836 u25 25) u68 68) u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1871,(R (R Z2942 u89 89) u105 105),Z4929⟩,⟨⟨Z1046,(R (R (R Z7423 u13 13) u25 25) u89 89),Z1046,Z1046⟩,(R u41 (R u9 Z2096 9) 41),Z3156,Z5414⟩,⟨⟨(R u74 Z1352 74),Z7565,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2377 112),Z3489,Z5797⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6522 u25 25) u89 89),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1624,Z7805,Z1624,Z1624⟩,(R u49 Z2688 49),Z3829⟩,⟨⟨(R u75 Z762 75),Z6949,(R u75 Z762 75),(R u75 Z762 75)⟩,Z1925,Z2994,Z5101⟩,⟨⟨Z1114,(R Z7476 u13 13),Z1114,Z1114⟩,Z2189,Z3250,Z5459⟩,⟨⟨(R u32 Z1426 32),(R (R Z7626 u83 83) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2432 112),Z3543,(R (R Z5957 u68 68) u71 71)⟩⟩,⟨⟨⟨Z379,(R (R Z6718 u68 68) u83 83),Z379,Z379⟩,(R u96 Z1655 96),(R Z2756 u50 50),Z3870⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7001 u99 99),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1977,Z3046,Z5171⟩,⟨⟨(R u119 Z1178 119),Z7506,(R u119 Z1178 119),(R u119 Z1178 119)⟩,(R u112 Z2280 112),Z3320,Z5597⟩,⟨⟨(R Z1490 u13 13),Z7661,(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u112 Z2480 112),Z3632,(R (R Z6110 u13 13) u71 71)⟩⟩,⟨⟨⟨(R u75 (R u67 Z546 67) 75),(R (R (R Z6788 u13 13) u68 68) u118 118),(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,(R (R Z1786 u33 33) u51 51),(R Z2865 u55 55),Z4794⟩,⟨⟨Z992,(R (R (R (R Z7123 u25 25) u71 71) u89 89) u118 118),Z992,Z992⟩,(R u112 Z2061 112),Z3100,Z5362⟩,⟨⟨(R u96 Z1236 96),Z7529,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2341,Z3380,Z5686⟩,⟨⟨(R u32 Z1523 32),(R (R (R Z7702 u25 25) u89 89) u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2550 113),Z3666,Z6353⟩⟩⟩,⟨⟨⟨⟨Z262,(R Z6474 u118 118),Z262,Z262⟩,⟨(R u32 Z1577 32),Z7766,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2672,Z3774⟩,⟨⟨Z671,(R (R Z6850 u68 68) u99 99),Z671,Z671⟩,(R (R Z1894 u5 5) u33 33),Z2958,Z5020⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z7431 u13 13),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z2136,Z3181,Z5423⟩,⟨⟨Z1369,(R (R Z7569 u83 83) u99 99),Z1369,Z1369⟩,(R u112 Z2387 112),Z3498,Z5816⟩⟩,⟨⟨⟨Z310,(R (R Z6530 u25 25) u89 89),Z310,Z310⟩,⟨(R u96 Z1643 96),(R Z7811 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u119 (R u113 Z2718 113) 119),Z3842⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6960 u25 25) u83 83) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1934,Z2998,Z5119⟩,⟨⟨Z1127,(R Z7489 u83 83),Z1127,Z1127⟩,(R u41 Z2203 41),(R u119 Z3254 119),Z5482⟩,⟨⟨(R u96 Z1444 96),(R (R Z7637 u25 25) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2437 112),Z3572,(R (R Z5996 u68 68) u99 99)⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R Z6736 u68 68) u71 71),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1712,(R u119 Z2816 119),Z3880⟩,⟨⟨Z927,(R (R Z7072 u13 13) u71 71),Z927,Z927⟩,Z1992,Z3050,Z5309⟩,⟨⟨(R u32 Z1203 32),Z7511,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2287 112),Z3331,Z5617⟩,⟨⟨Z1506,(R Z7681 u118 118),Z1506,Z1506⟩,(R u112 Z2484 112),Z3641,(R (R (R Z6127 u25 25) u71 71) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u67 Z556 67) 75),(R Z6804 u68 68),(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u119 Z2876 119),Z4833⟩,⟨⟨Z1005,(R (R Z7128 u71 71) u99 99),Z1005,Z1005⟩,(R u112 Z2070 112),Z3105,Z5376⟩,⟨⟨(R u96 Z1244 96),(R (R Z7534 u99 99) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2346 u105 105),Z3388,Z5704⟩,⟨⟨(R u32 Z1533 32),(R (R (R Z7707 u25 25) u89 89) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2557 113),Z3699,(R Z6365 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R (R Z6500 u25 25) u89 89) u99 99),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1599 96),(R Z7775 u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2676,Z3800⟩,⟨⟨(R u74 Z703 74),(R Z6872 u68 68),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1905,Z2973,Z5065⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R (R (R Z7436 u13 13) u25 25) u89 89),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,(R Z2162 u10 10),(R Z3206 u118 118),Z5435⟩,⟨⟨(R u75 Z1396 75),(R (R (R Z7580 u25 25) u83 83) u89 89),(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u48 Z2404 48),Z3506,Z5857⟩⟩,⟨⟨⟨Z353,(R Z6570 u99 99),Z353,Z353⟩,⟨(R u96 Z1647 96),(R Z7847 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2725 113),Z3859⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6982 u25 25) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1955,Z3018,Z5140⟩,⟨⟨(R Z1143 u118 118),(R (R Z7496 u83 83) u118 118),(R Z1143 u118 118),(R Z1143 u118 118)⟩,(R u48 Z2248 48),(R u48 (R u32 Z3280 32) 48),Z5502⟩,⟨⟨(R u96 Z1452 96),(R (R Z7642 u25 25) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2472 112),Z3595,(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z6745 u68 68) u71 71),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u119 Z2834 119),Z3884⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z7085 u71 71),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R u48 Z2032 48),Z3074,Z5322⟩,⟨⟨(R u32 Z1215 32),(R (R Z7516 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u41 Z2312 41),Z3351,Z5631⟩,⟨⟨(R Z1513 u89 89),(R (R Z7691 u25 25) u89 89),(R Z1513 u89 89),(R Z1513 u89 89)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3647,(R (R Z6298 u13 13) u83 83)⟩⟩,⟨⟨⟨(R Z590 u11 11),(R (R (R Z6818 u25 25) u68 68) u89 89),(R Z590 u11 11),(R Z590 u11 11)⟩,Z1828,(R u49 Z2898 49),Z4854⟩,⟨⟨Z1030,(R (R Z7158 u71 71) u118 118),Z1030,Z1030⟩,(R u112 Z2076 112),Z3130,Z5389⟩,⟨⟨Z1322,(R Z7541 u118 118),Z1322,Z1322⟩,(R u48 Z2352 48),Z3433,Z5724⟩,⟨⟨(R u96 Z1547 96),(R (R (R Z7718 u25 25) u89 89) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u119 (R u113 Z2612 113) 119),Z3708,(R Z6402 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,(R (R Z6414 u83 83) u99 99),Z159,Z159⟩,⟨(R u96 Z1559 96),(R (R (R Z7725 u25 25) u89 89) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2648,Z3763⟩,⟨⟨Z648,(R (R (R Z6831 u25 25) u68 68) u89 89),Z648,Z648⟩,(R (R Z1866 u68 68) u99 99),(R u113 Z2921 113),Z4902⟩,⟨⟨(R Z1041 u68 68),(R Z7401 u13 13),(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R u41 (R u9 Z2090 9) 41),Z3152,Z5405⟩,⟨⟨(R u74 Z1347 74),(R Z7559 u118 118),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2364 48),Z3462,Z5785⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6512 u25 25) u89 89),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1606 96),(R Z7794 u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2681,Z3823⟩,⟨⟨(R (R Z746 u11 11) u13 13),(R (R (R Z6935 u13 13) u25 25) u89 89),(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,(R (R Z1922 u69 69) u97 97),Z2988,Z5091⟩,⟨⟨Z1102,(R (R (R Z7443 u13 13) u25 25) u89 89),Z1102,Z1102⟩,(R u74 Z2180 74),(R Z3235 u55 55),Z5456⟩,⟨⟨(R u32 Z1420 32),(R (R (R Z7587 u25 25) u83 83) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2429 112),Z3521,Z5942⟩⟩,⟨⟨⟨Z360,Z6668,Z360,Z360⟩,(R u96 Z1652 96),Z2750,Z3867⟩,⟨⟨Z894,(R (R Z6989 u25 25) u89 89),Z894,Z894⟩,(R Z1971 u118 118),Z3029,Z5160⟩,⟨⟨Z1159,Z7502,Z1159,Z1159⟩,(R u112 Z2274 112),(R u112 (R u96 Z3309 96) 112),Z5531⟩,⟨⟨Z1475,(R Z7652 u99 99),Z1475,Z1475⟩,(R u112 Z2477 112),Z3617,(R Z6081 u118 118)⟩⟩,⟨⟨⟨(R u75 (R u67 Z543 67) 75),(R (R Z6783 u13 13) u68 68),(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,(R (R Z1762 u66 66) u97 97),(R u119 Z2839 119),Z4755⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R (R Z7119 u25 25) u71 71) u89 89) u99 99),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u48 Z2048 48),Z3081,Z5353⟩,⟨⟨(R u96 Z1229 96),(R Z7522 u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2335,Z3373,Z5669⟩,⟨⟨(R u32 Z1520 32),(R (R (R Z7697 u25 25) u89 89) u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2512 113),Z3661,(R (R Z6314 u13 13) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z6450 u25 25) u89 89),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1574 32),(R (R Z7732 u25 25) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2665,Z3769⟩,⟨⟨(R Z667 u73 73),(R (R (R Z6837 u25 25) u68 68) u89 89),(R Z667 u73 73),(R Z667 u73 73)⟩,Z1873,Z2946,Z4951⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z7425 u13 13) u99 99),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,(R u41 (R u9 Z2099 9) 41),Z3157,Z5416⟩,⟨⟨(R u74 Z1353 74),Z7566,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2378 112),Z3491,Z5801⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6524 u25 25) u89 89),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1628 32),Z7806,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u49 Z2698 49),Z3830⟩,⟨⟨(R u75 Z763 75),Z6951,(R u75 Z763 75),(R u75 Z763 75)⟩,Z1930,Z2995,Z5107⟩,⟨⟨Z1122,(R (R Z7480 u13 13) u118 118),Z1122,Z1122⟩,(R u41 Z2191 41),(R u119 Z3251 119),Z5473⟩,⟨⟨(R u32 Z1431 32),(R (R Z7633 u25 25) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2433 112),Z3564,(R Z5982 u68 68)⟩⟩,⟨⟨⟨(R Z403 u71 71),(R (R (R Z6720 u25 25) u68 68) u89 89),(R Z403 u71 71),(R Z403 u71 71)⟩,(R u96 Z1656 96),(R Z2757 u50 50),Z3874⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7003 u99 99),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1981,Z3047,Z5173⟩,⟨⟨(R u119 Z1189 119),(R Z7507 u118 118),(R u119 Z1189 119),(R u119 Z1189 119)⟩,(R u112 Z2281 112),Z3322,Z5599⟩,⟨⟨Z1500,(R Z7662 u118 118),Z1500,Z1500⟩,(R u112 Z2481 112),Z3633,(R Z6122 u71 71)⟩⟩,⟨⟨⟨(R u75 (R u67 Z547 67) 75),(R (R Z6790 u13 13) u68 68),(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,(R (R Z1787 u3 3) u33 33),Z2866,Z4802⟩,⟨⟨Z993,(R (R (R Z7125 u25 25) u71 71) u89 89),Z993,Z993⟩,(R u112 Z2064 112),Z3101,Z5364⟩,⟨⟨(R u96 Z1238 96),Z7530,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2342 u105 105),Z3382,Z5692⟩,⟨⟨(R u32 Z1530 32),(R (R (R Z7703 u25 25) u89 89) u99 99),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2551 113),Z3668,(R (R Z6357 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z263,(R (R Z6494 u25 25) u89 89),Z263,Z263⟩,⟨(R u32 Z1578 32),Z7768,(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2673,Z3793⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R (R Z6853 u68 68) u99 99),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,(R (R Z1896 u5 5) u33 33),Z2959,Z5028⟩,⟨⟨Z1070,(R Z7432 u13 13),Z1070,Z1070⟩,(R u41 Z2138 41),Z3184,Z5430⟩,⟨⟨Z1378,(R (R Z7573 u83 83) u118 118),Z1378,Z1378⟩,(R u112 Z2388 112),Z3500,Z5834⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z6532 u25 25) u89 89),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1644 96),Z7815,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u119 (R u113 Z2719 113) 119),Z3847⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6963 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1943,Z2999,Z5122⟩,⟨⟨Z1129,(R (R (R Z7490 u25 25) u83 83) u89 89),Z1129,Z1129⟩,(R u75 Z2225 75),Z3260,Z5483⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7638 u25 25) u89 89) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2457 48),Z3575,(R Z5998 u68 68)⟩⟩,⟨⟨⟨(R u74 Z498 74),(R (R (R (R Z6737 u25 25) u68 68) u71 71) u89 89),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1723,(R u119 Z2823 119),Z3881⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R Z7077 u13 13) u71 71) u118 118),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u119 Z2006 119),Z3051,Z5316⟩,⟨⟨(R u32 Z1206 32),(R (R Z7512 u25 25) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2295,Z3333,Z5620⟩,⟨⟨Z1507,Z7685,Z1507,Z1507⟩,(R u112 Z2485 112),Z3642,(R Z6138 u71 71)⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),(R (R Z6806 u68 68) u83 83),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,Z1818,(R Z2892 u118 118),Z4848⟩,⟨⟨Z1014,(R (R (R Z7140 u71 71) u99 99) u118 118),Z1014,Z1014⟩,(R u112 Z2071 112),Z3112,Z5381⟩,⟨⟨(R u96 Z1245 96),(R Z7536 u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2347 u105 105),Z3394,Z5706⟩,⟨⟨(R u32 Z1534 32),(R (R Z7709 u25 25) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2558 113),Z3701,(R Z6367 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z6502 u25 25) u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1600 96),(R (R Z7782 u99 99) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2677,Z3810⟩,⟨⟨Z706,(R Z6873 u68 68),Z706,Z706⟩,Z1911,Z2983,Z5079⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R (R Z7438 u13 13) u25 25) u89 89),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,Z2176,Z3207,Z5438⟩,⟨⟨(R u75 Z1405 75),(R (R (R Z7582 u25 25) u83 83) u89 89),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u48 Z2405 48),Z3512,Z5859⟩⟩,⟨⟨⟨Z354,(R Z6580 u99 99),Z354,Z354⟩,(R u96 Z1648 96),(R u113 Z2726 113),Z3860⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z6983 u25 25) u89 89) u99 99),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1957,(R Z3020 u51 51),Z5143⟩,⟨⟨(R Z1145 u118 118),(R Z7498 u83 83),(R Z1145 u118 118),(R Z1145 u118 118)⟩,(R u48 Z2254 48),(R u48 (R u32 Z3283 32) 48),Z5505⟩,⟨⟨(R u96 Z1456 96),(R Z7643 u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2473 112),Z3613,(R Z6024 u68 68)⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z6747 u68 68) u71 71),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u119 Z2835 119),Z3886⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z7086 u71 71) u99 99),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R u48 Z2039 48),Z3075,Z5326⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z7517 u25 25) u89 89) u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R Z2319 u13 13),Z3352,Z5646⟩,⟨⟨(R Z1514 u89 89),(R (R (R Z7692 u25 25) u89 89) u118 118),(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R u113 Z2506 113),Z3649,(R (R (R Z6305 u13 13) u25 25) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u74 Z594 74) 75),(R (R Z6820 u68 68) u99 99),(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,Z1834,(R u49 (R u41 Z2901 41) 49),Z4871⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R Z7161 u71 71),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,(R u41 Z2084 41),Z3132,Z5392⟩,⟨⟨Z1325,Z7544,Z1325,Z1325⟩,(R u48 Z2359 48),Z3434,Z5760⟩,⟨⟨(R u96 Z1549 96),(R (R Z7720 u25 25) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2628,Z3735,(R Z6404 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,(R Z6418 u83 83),Z160,Z160⟩,⟨(R u96 Z1560 96),(R (R (R Z7726 u25 25) u89 89) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2651 u50 50) u51 51),Z3764⟩,⟨⟨Z660,(R (R (R Z6833 u25 25) u68 68) u89 89),Z660,Z660⟩,(R (R Z1869 u68 68) u99 99),(R u113 Z2924 113),Z4903⟩,⟨⟨Z1042,(R (R (R (R Z7412 u13 13) u25 25) u83 83) u89 89),Z1042,Z1042⟩,(R u41 (R u9 Z2093 9) 41),Z3153,Z5409⟩,⟨⟨(R u74 Z1349 74),(R Z7560 u118 118),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2375 112),Z3465,Z5787⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z6514 u25 25) u89 89) u118 118),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1607 96),(R Z7795 u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u49 Z2686 49),Z3827⟩,⟨⟨(R (R Z747 u11 11) u13 13),(R Z6946 u83 83),(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,(R (R Z1923 u69 69) u97 97),Z2992,Z5093⟩,⟨⟨Z1104,(R (R Z7448 u13 13) u118 118),Z1104,Z1104⟩,(R u74 Z2182 74),(R Z3236 u55 55),Z5457⟩,⟨⟨(R u32 Z1424 32),(R (R Z7588 u83 83) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2430 112),Z3524,(R Z5954 u68 68)⟩⟩,⟨⟨⟨Z372,(R Z6680 u118 118),Z372,Z372⟩,(R u96 Z1653 96),Z2754,Z3868⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6990 u25 25) u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R Z1974 u118 118),Z3035,Z5164⟩,⟨⟨Z1160,(R Z7503 u99 99),Z1160,Z1160⟩,(R u112 Z2275 112),(R u112 (R u96 Z3310 96) 112),Z5537⟩,⟨⟨Z1481,(R Z7657 u99 99),Z1481,Z1481⟩,(R u112 Z2478 112),Z3619,(R Z6084 u118 118)⟩⟩,⟨⟨⟨(R u75 Z544 75),(R (R (R Z6784 u13 13) u68 68) u99 99),(R u75 Z544 75),(R u75 Z544 75)⟩,(R (R Z1763 u66 66) u97 97),Z2840,Z4757⟩,⟨⟨Z989,(R (R (R Z7120 u25 25) u71 71) u89 89),Z989,Z989⟩,(R u48 Z2050 48),Z3086,Z5359⟩,⟨⟨(R u96 Z1232 96),Z7523,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2336,Z3375,Z5671⟩,⟨⟨(R u32 Z1521 32),(R (R (R Z7699 u25 25) u89 89) u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2515 113),Z3663,(R Z6318 u13 13)⟩⟩⟩,⟨⟨⟨⟨Z247,(R Z6458 u99 99),Z247,Z247⟩,⟨(R u32 Z1575 32),Z7758,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2670,Z3771⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R Z6838 u25 25) u68 68) u89 89),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1879,Z2952,Z4971⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7428 u13 13),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R u41 (R u9 Z2102 9) 41),Z3158,Z5420⟩,⟨⟨(R Z1355 u89 89),(R (R (R Z7567 u25 25) u83 83) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2385 112),Z3495,Z5813⟩⟩,⟨⟨⟨Z308,(R (R Z6526 u25 25) u89 89),Z308,Z308⟩,⟨(R u32 Z1629 32),Z7807,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u49 Z2699 49),Z3831⟩,⟨⟨Z766,Z6956,Z766,Z766⟩,Z1931,Z2996,Z5114⟩,⟨⟨Z1124,(R (R Z7482 u13 13) u118 118),Z1124,Z1124⟩,(R u41 Z2192 41),(R u119 Z3252 119),Z5480⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7634 u25 25) u89 89) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2435 112),Z3566,(R (R (R Z5986 u25 25) u68 68) u89 89)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),(R (R (R Z6733 u13 13) u68 68) u71 71),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,(R u96 Z1657 96),(R Z2759 u50 50),Z3875⟩,⟨⟨Z920,(R Z7011 u118 118),Z920,Z920⟩,Z1988,Z3048,Z5186⟩,⟨⟨(R (R Z1195 u71 71) u83 83),Z7509,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,(R u112 Z2285 112),Z3326,Z5600⟩,⟨⟨Z1501,Z7666,Z1501,Z1501⟩,(R u112 Z2482 112),Z3635,(R (R (R Z6125 u25 25) u71 71) u89 89)⟩⟩,⟨⟨⟨(R u75 Z548 75),(R (R (R Z6795 u25 25) u68 68) u89 89),(R u75 Z548 75),(R u75 Z548 75)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u119 Z2872 119),Z4812⟩,⟨⟨Z999,(R (R (R Z7126 u25 25) u71 71) u89 89),Z999,Z999⟩,(R u112 Z2065 112),Z3103,Z5365⟩,⟨⟨(R u96 Z1241 96),(R Z7531 u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2343 u105 105),Z3384,Z5701⟩,⟨⟨(R u32 Z1531 32),(R (R (R Z7704 u25 25) u89 89) u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2552 113),Z3670,(R (R Z6358 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z267,(R (R Z6496 u25 25) u89 89),Z267,Z267⟩,⟨(R u32 Z1579 32),(R (R Z7771 u99 99) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2674,Z3794⟩,⟨⟨(R Z697 u10 10),(R Z6857 u68 68),(R Z697 u10 10),(R Z697 u10 10)⟩,(R (R Z1897 u5 5) u33 33),(R Z2970 u50 50),Z5053⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R (R Z7434 u13 13) u25 25) u89 89),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,(R u41 Z2141 41),Z3190,Z5432⟩,⟨⟨(R Z1382 u25 25),(R (R (R Z7578 u25 25) u83 83) u89 89),(R Z1382 u25 25),(R Z1382 u25 25)⟩,(R u112 Z2389 112),Z3501,Z5849⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6548,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1645 96),(R Z7836 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u119 (R u113 Z2720 113) 119),Z3852⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6971 u25 25) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1951,Z3006,Z5137⟩,⟨⟨Z1133,(R Z7491 u83 83),Z1133,Z1133⟩,(R (R Z2236 u99 99) u105 105),Z3264,Z5493⟩,⟨⟨(R u96 Z1450 96),(R (R Z7640 u25 25) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2461 48),Z3589,(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R Z6740 u68 68) u71 71),(R u74 Z501 74),(R u74 Z501 74)⟩,(R (R Z1733 u33 33) u50 50),(R u119 Z2831 119),Z3882⟩,⟨⟨(R Z931 u81 81),(R (R Z7081 u13 13) u71 71),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u119 Z2017 119),Z3052,Z5318⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z7513 u25 25) u89 89) u99 99),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u41 Z2300 41),Z3335,Z5624⟩,⟨⟨Z1508,(R (R (R Z7688 u25 25) u89 89) u99 99),Z1508,Z1508⟩,(R u112 Z2487 112),Z3644,(R (R Z6152 u71 71) u118 118)⟩⟩,⟨⟨⟨Z565,(R (R (R (R Z6807 u25 25) u68 68) u83 83) u89 89),Z565,Z565⟩,Z1821,Z2893,Z4850⟩,⟨⟨Z1015,(R (R Z7147 u71 71) u118 118),Z1015,Z1015⟩,(R u112 Z2073 112),Z3121,Z5382⟩,⟨⟨(R u96 Z1247 96),(R Z7538 u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2349 48),Z3395,Z5707⟩,⟨⟨(R u32 Z1535 32),(R (R Z7710 u25 25) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u119 (R u113 Z2602 113) 119),Z3703,Z6380⟩⟩⟩,⟨⟨⟨⟨Z287,(R (R Z6509 u25 25) u89 89),Z287,Z287⟩,⟨(R u96 Z1601 96),(R Z7784 u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2678,Z3811⟩,⟨⟨(R u74 Z714 74),(R (R Z6877 u68 68) u118 118),(R u74 Z714 74),(R u74 Z714 74)⟩,(R Z1918 u97 97),Z2984,Z5080⟩,⟨⟨Z1095,(R (R (R (R Z7439 u13 13) u25 25) u89 89) u118 118),Z1095,Z1095⟩,(R u74 Z2177 74),(R Z3208 u118 118),Z5443⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R (R (R Z7583 u25 25) u83 83) u89 89) u118 118),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2408 48),Z3515,Z5870⟩⟩,⟨⟨⟨Z356,(R Z6592 u99 99),Z356,Z356⟩,(R u96 Z1649 96),Z2736,Z3861⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6984 u25 25) u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1959,(R Z3023 u51 51),Z5156⟩,⟨⟨(R Z1147 u118 118),(R Z7499 u83 83),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u48 Z2259 48),(R u48 (R u32 Z3284 32) 48),Z5508⟩,⟨⟨(R u96 Z1457 96),(R Z7647 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2474 112),Z3614,Z6045⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R (R (R Z6780 u13 13) u68 68) u83 83),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,Z1749,(R u119 Z2836 119),Z4737⟩,⟨⟨Z941,(R (R (R (R Z7096 u25 25) u71 71) u83 83) u89 89),Z941,Z941⟩,(R u48 Z2044 48),Z3077,Z5335⟩,⟨⟨(R u32 Z1218 32),(R (R Z7519 u25 25) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2329,Z3357,Z5649⟩,⟨⟨(R Z1515 u89 89),(R (R Z7694 u25 25) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u113 Z2507 113),Z3651,(R (R (R Z6306 u13 13) u25 25) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u74 Z595 74) 75),(R Z6821 u68 68),(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,Z1844,(R u49 Z2904 49),Z4875⟩,⟨⟨(R (R Z1038 u68 68) u83 83),(R (R Z7166 u71 71) u118 118),(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,(R u41 Z2086 41),Z3143,Z5396⟩,⟨⟨(R Z1329 u25 25),Z7545,(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u48 Z2360 48),Z3436,Z5775⟩,⟨⟨(R u96 Z1556 96),(R (R Z7721 u25 25) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2645,Z3756,(R (R (R Z6405 u25 25) u83 83) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,(R Z6428 u83 83),Z161,Z161⟩,⟨(R u96 Z1561 96),(R (R Z7730 u25 25) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2652 u50 50) u51 51),Z3765⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R (R Z6834 u25 25) u68 68) u89 89) u118 118),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R Z1870 u68 68),(R u113 Z2930 113),Z4923⟩,⟨⟨Z1044,(R (R (R Z7418 u13 13) u83 83) u118 118),Z1044,Z1044⟩,(R u41 Z2095 41),Z3155,Z5411⟩,⟨⟨(R u74 Z1350 74),Z7564,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2376 112),Z3488,Z5788⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z6516 u25 25) u89 89) u118 118),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1608 96),(R Z7803 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u49 Z2687 49),Z3828⟩,⟨⟨(R Z749 u11 11),(R (R Z6948 u25 25) u89 89),(R Z749 u11 11),(R Z749 u11 11)⟩,Z1924,Z2993,Z5097⟩,⟨⟨Z1105,(R (R Z7474 u13 13) u118 118),Z1105,Z1105⟩,(R Z2183 u105 105),(R u119 Z3248 119),Z5458⟩,⟨⟨(R u32 Z1425 32),(R (R Z7592 u83 83) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2431 112),Z3525,(R Z5956 u68 68)⟩⟩,⟨⟨⟨Z377,Z6704,Z377,Z377⟩,(R u96 Z1654 96),(R Z2755 u50 50),Z3869⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6991 u25 25) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R Z1976 u118 118),Z3038,Z5167⟩,⟨⟨(R Z1173 u55 55),Z7504,(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u112 Z2279 112),Z3318,Z5558⟩,⟨⟨(R (R Z1489 u13 13) u25 25),(R Z7659 u99 99),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,(R u112 Z2479 112),Z3620,Z6092⟩⟩,⟨⟨⟨(R u75 Z545 75),(R (R Z6787 u13 13) u68 68),(R u75 Z545 75),(R u75 Z545 75)⟩,Z1770,(R Z2864 u55 55),Z4767⟩,⟨⟨Z991,(R (R (R Z7122 u25 25) u71 71) u89 89),Z991,Z991⟩,(R u112 Z2058 112),Z3099,Z5360⟩,⟨⟨(R u96 Z1235 96),(R Z7526 u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2337,Z3378,Z5679⟩,⟨⟨(R u32 Z1522 32),(R (R (R (R Z7700 u25 25) u89 89) u99 99) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3665,(R Z6340 u13 13)⟩⟩⟩,⟨⟨⟨⟨Z261,Z6462,Z261,Z261⟩,⟨(R u32 Z1576 32),(R Z7762 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2671,Z3773⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6846 u68 68),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R Z1893 u5 5) u33 33),Z2956,Z5001⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z7429 u13 13) u118 118),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,(R u41 (R Z2104 u33 33) 41),Z3163,Z5422⟩,⟨⟨Z1360,(R Z7568 u83 83),Z1360,Z1360⟩,(R u112 Z2386 112),Z3496,Z5815⟩⟩,⟨⟨⟨Z309,(R (R Z6528 u25 25) u89 89),Z309,Z309⟩,⟨(R u32 Z1642 32),(R Z7810 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u49 Z2700 49),Z3832⟩,⟨⟨(R Z774 u71 71),Z6957,(R Z774 u71 71),(R Z774 u71 71)⟩,Z1932,Z2997,Z5118⟩,⟨⟨Z1126,(R Z7487 u13 13),Z1126,Z1126⟩,(R u41 Z2201 41),Z3253,Z5481⟩,⟨⟨(R u96 Z1440 96),(R (R Z7635 u25 25) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2436 112),Z3570,(R Z5992 u68 68)⟩⟩,⟨⟨⟨(R Z405 u68 68),(R (R Z6734 u68 68) u71 71),(R Z405 u68 68),(R Z405 u68 68)⟩,(R u96 Z1658 96),(R u119 Z2815 119),Z3876⟩,⟨⟨Z922,(R (R (R (R Z7071 u13 13) u25 25) u71 71) u89 89),Z922,Z922⟩,Z1990,Z3049,Z5189⟩,⟨⟨Z1201,Z7510,Z1201,Z1201⟩,(R u112 Z2286 112),Z3328,Z5607⟩,⟨⟨Z1502,Z7676,Z1502,Z1502⟩,(R u112 Z2483 112),Z3639,(R (R (R Z6126 u25 25) u71 71) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u67 Z555 67) 75),(R Z6803 u68 68),(R u75 (R u67 Z555 67) 75),(R u75 (R u67 Z555 67) 75)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u119 Z2873 119),Z4818⟩,⟨⟨Z1002,(R (R (R Z7127 u25 25) u71 71) u89 89),Z1002,Z1002⟩,(R u112 Z2067 112),Z3104,Z5372⟩,⟨⟨(R u96 Z1242 96),(R Z7533 u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2344 u105 105),Z3385,Z5702⟩,⟨⟨(R u32 Z1532 32),(R (R Z7706 u25 25) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2556 113),Z3697,(R (R Z6359 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R (R Z6498 u25 25) u89 89) u99 99),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1581 32),(R Z7773 u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2675,Z3799⟩,⟨⟨(R u74 Z702 74),(R Z6871 u68 68),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1899,(R Z2971 u50 50),Z5055⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R (R (R Z7435 u13 13) u25 25) u89 89) u99 99),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,(R u41 Z2144 41),Z3191,Z5434⟩,⟨⟨(R (R Z1383 u11 11) u25 25),(R (R (R (R Z7579 u25 25) u83 83) u89 89) u99 99),(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,(R u112 Z2390 112),Z3505,Z5851⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6552 u118 118),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1646 96),Z7842,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2724 113),Z3854⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6974,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1954,Z3009,Z5139⟩,⟨⟨Z1138,(R Z7493 u83 83),Z1138,Z1138⟩,(R u48 Z2243 48),(R u48 (R u32 Z3274 32) 48),Z5498⟩,⟨⟨(R u96 Z1451 96),(R (R Z7641 u25 25) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2471 48),Z3591,(R (R Z6012 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R (R Z6743 u68 68) u71 71) u118 118),(R u74 Z504 74),(R u74 Z504 74)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u119 Z2833 119),Z3883⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R (R Z7084 u25 25) u71 71) u89 89),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R (R Z2025 u71 71) u99 99),Z3054,Z5319⟩,⟨⟨(R u32 Z1212 32),(R (R Z7514 u25 25) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u41 Z2306 41),Z3339,Z5627⟩,⟨⟨Z1512,(R (R Z7689 u25 25) u89 89),Z1512,Z1512⟩,(R u49 Z2499 49),Z3645,(R Z6160 u71 71)⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),(R (R (R Z6813 u68 68) u83 83) u118 118),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,Z1822,(R u49 Z2895 49),Z4851⟩,⟨⟨Z1028,(R Z7151 u71 71),Z1028,Z1028⟩,(R u112 Z2074 112),Z3126,Z5385⟩,⟨⟨Z1307,Z7540,Z1307,Z1307⟩,(R u48 Z2350 48),Z3397,Z5717⟩,⟨⟨(R u96 Z1546 96),(R (R Z7711 u25 25) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2603 113),Z3704,(R Z6381 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z289,(R (R Z6510 u25 25) u89 89),Z289,Z289⟩,⟨(R u96 Z1602 96),(R (R Z7788 u99 99) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2679,Z3813⟩,⟨⟨Z721,(R (R (R Z6890 u25 25) u71 71) u89 89),Z721,Z721⟩,(R (R Z1919 u69 69) u97 97),Z2985,Z5083⟩,⟨⟨Z1099,(R (R (R Z7441 u13 13) u25 25) u89 89),Z1099,Z1099⟩,(R u74 Z2178 74),(R Z3210 u118 118),Z5446⟩,⟨⟨(R u32 Z1414 32),(R (R (R Z7585 u25 25) u83 83) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2409 48),Z3517,Z5871⟩⟩,⟨⟨⟨Z357,(R Z6656 u118 118),Z357,Z357⟩,(R u96 Z1650 96),Z2748,Z3862⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6986 u25 25) u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1963,(R Z3025 u51 51),Z5157⟩,⟨⟨Z1148,(R Z7500 u83 83),Z1148,Z1148⟩,(R u48 Z2261 48),(R u112 (R u96 Z3300 96) 112),Z5516⟩,⟨⟨(R u96 Z1458 96),Z7650,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2475 112),Z3615,(R Z6050 u83 83)⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R Z6781 u13 13) u68 68),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R Z1759 u97 97),(R u119 Z2837 119),Z4743⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z7107 u25 25) u71 71) u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u48 Z2045 48),Z3078,Z5339⟩,⟨⟨(R u32 Z1219 32),(R (R Z7520 u25 25) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2330,Z3359,Z5662⟩,⟨⟨(R Z1517 u89 89),(R (R Z7695 u25 25) u89 89),(R Z1517 u89 89),(R Z1517 u89 89)⟩,(R u113 Z2508 113),Z3656,(R (R (R Z6307 u13 13) u25 25) u89 89)⟩⟩,⟨⟨⟨(R u74 Z607 74),(R (R (R Z6829 u25 25) u68 68) u89 89),(R u74 Z607 74),(R u74 Z607 74)⟩,Z1856,(R u49 (R u41 Z2907 41) 49),Z4878⟩,⟨⟨(R (R Z1039 u68 68) u83 83),(R Z7170 u71 71),(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,(R u41 (R u9 Z2087 9) 41),Z3144,Z5403⟩,⟨⟨(R (R Z1330 u10 10) u25 25),Z7555,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u48 Z2361 48),Z3452,Z5776⟩,⟨⟨(R u96 Z1557 96),(R (R Z7722 u25 25) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2646,Z3758,(R (R (R Z6406 u25 25) u83 83) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18235 ok18235)
