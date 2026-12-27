import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s34867 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3490073) (lf 6567788577942053109796) (lf 1138821)) (node (lf 15772115083) (lf 9298140883638609985564) (lf 15772115083) (lf 15772115083)) (node (lf 128107668906183) (lf 801729253753634828) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810649) (lf 13556596744) (lf 1810649) (lf 1810649))) (node (node (lf 7527046286980775231620) (lf 3359055) (lf 7748542329347709157414) (lf 7527046286980775231620)) (node (lf 133053390684339) (lf 9150566937645734903848) (lf 133053390684339) (lf 133053390684339)) (node (lf 122609439662223) (lf 882795697723179044) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826438324271) (lf 7231790287708884205582) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14362787992) (lf 3359103) (lf 130855037943876) (lf 14362787992)) (node (lf 12416524441) (lf 8043699252721969889338) (lf 12416524441) (lf 12416524441)) (node (lf 8117540287063797563540) (lf 1157552661676752978) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69827109511255) (lf 8560199055398266290190) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1318945) (lf 7379535382582227583000) (lf 1318945) (lf 1318945)) (node (lf 516153) (lf 9298140915524447191126) (lf 516153) (lf 516153)) (node (lf 122610245066907) (lf 1107966880112607240) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020102025499227619388) (lf 7748524305053594992660) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 581671) (lf 3326245) (lf 7453367401470543560740) (lf 581671)) (node (lf 846773498580074636) (lf 8043600158137004769310) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1486246157188972619) (lf 1157522970298957838) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1990851) (lf 15972810760) (lf 1990851) (lf 1990851))) (node (node (lf 927837191354310794) (lf 3490145) (lf 9224416963235979001894) (lf 927837191354310794)) (node (lf 99517816152213) (lf 9372080991117006307372) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448521) (lf 17248337958) (lf 14027448521) (lf 14027448521)) (node (lf 1144045712696787118) (lf 9002704740385986658318) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1270064576834273307) (lf 1144052856904466556) (lf 9224416980828165046342) (lf 1270064576834273307)) (node (lf 138001528610995) (lf 9372026955618059157562) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384967) (lf 16510099574) (lf 14564384967) (lf 14564384967)) (node (lf 1144050661371822294) (lf 9224416950041839468558) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 99517413531813) (lf 6715326497336932417564) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 9372081032898448162936) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 882795691481792520) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186097745982) (lf 9076870022348193775636) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13624254603) (lf 3391797) (lf 9224281854147646013476) (lf 13624254603)) (node (lf 131404458746023) (lf 8043708244528061857822) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 725164212334313492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621361843598065704) (lf 6124985642184786214924) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 936845490254913678) (lf 3408241) (lf 9224254840246463135794) (lf 936845490254913678)) (node (lf 65425170161715) (lf 9372080992216517935150) (lf 65425170161715) (lf 65425170161715)) (node (lf 133605361377491) (lf 1157555958064201778) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 7453232281387094294542) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944730714125) (lf 9371765723749927010320) (lf 130855977467986) (lf 15944730714125)) (node (lf 8389107757) (lf 9372026963314640552008) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 945832893064773640) (lf 8120901705) (lf 8120901705)) (node (lf 9445854496202495295672) (lf 9224065672569438814228) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100617059377319) (lf 8043555121041219354652) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 90170758299656) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 1071947978161569800) (lf 6376087639) (lf 6376087639)) (node (lf 2105593) (lf 91269800181786) (lf 2105593) (lf 2105593)))) (node (node (node (lf 95118293049483) (lf 3260741) (lf 7305793449980110340134) (lf 95118293049483)) (node (lf 16174686381) (lf 8855274917277769089064) (lf 16174686381) (lf 16174686381)) (node (lf 61028197556295) (lf 1157559254585868308) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960523) (lf 97865930522636) (lf 7449960523) (lf 7449960523))) (node (node (lf 117110136316053) (lf 3424633) (lf 9224317890641246437426) (lf 117110136316053)) (node (lf 16577388711) (lf 9371864823832450269238) (lf 16577388711) (lf 16577388711)) (node (lf 119311307530437) (lf 13288874054) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028053) (lf 7453367389375915655182) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414157133615890572) (lf 9372026932528314974224) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228309023) (lf 9150566958536455831630) (lf 4228309023) (lf 4228309023)) (node (lf 52232909905995) (lf 9529573384) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578857147) (lf 8781397857995132813332) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 128104984289445) (lf 8043618171436002656284) (lf 128104984289445) (lf 128104984289445)) (node (lf 1468220762757857351) (lf 2105352) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587343) (lf 1044942872669356040) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 108861986488346) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 10000375941) (lf 3326235) (lf 7748380198661611896868) (lf 10000375941)) (node (lf 128655344107658) (lf 9372080982320913285148) (lf 128655344107658) (lf 128655344107658)) (node (lf 972891882211819716) (lf 1157552656979132428) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1777873) (lf 1126010965704917000) (lf 1777873) (lf 1777873))) (node (node (lf 25840603766799) (lf 3227987) (lf 9002920926362240368678) (lf 25840603766799)) (node (lf 33538661834789) (lf 9372026945722454507560) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781587041621250719886) (lf 17248321572) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192090831) (lf 8781316789903305113614) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10330573028833030774804) (lf 878288799225069596) (lf 9224444001326417690692) (lf 10330573028833030774804)) (node (lf 1531963) (lf 9298086856935755857978) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834291348) (lf 1157559258746617938) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1684415537923154006) (lf 9076707889463073259534) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 270353) (lf 7822320290746845429784) (lf 270353) (lf 270353)) (node (lf 466993) (lf 9372026971011221946454) (lf 466993) (lf 466993)) (node (lf 138003407855819) (lf 801725399422943240) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 9076689878363098628116) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4899086345) (lf 3457321) (lf 9002893903664964468772) (lf 4899086345)) (node (lf 11879702695) (lf 7600896314765679738910) (lf 11879702695) (lf 11879702695)) (node (lf 120410282221707) (lf 1157536164438687758) (lf 120410282221707) (lf 120410282221707)) (node (lf 15638241445) (lf 1099009158747635720) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898509) (lf 3195235) (lf 137450094542886) (lf 44531361898509)) (node (lf 134702591025317) (lf 9297996778346138517550) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 1157559255793827878) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161132323012656) (lf 6567779558648170446862) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 120407194837147) (lf 6862891436130552741904) (lf 137452242026566) (lf 120407194837147)) (node (lf 16845856947) (lf 9371864833728054919240) (lf 16845856947) (lf 16845856947)) (node (lf 14430134471) (lf 1157559260625666158) (lf 14430134471) (lf 14430134471)) (node (lf 1144050111280234678) (lf 137448483930126) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 125905424130181) (lf 7822131141761518780444) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105505) (lf 141301337702433) (lf 2105505) (lf 2105505)) (node (lf 6241755165) (lf 11006148616) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106334) (lf 6567779565245240213530) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1269899) (lf 3522875) (lf 9224317882944665042980) (lf 1269899)) (node (lf 3288719377) (lf 8043744273325080887326) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 882794047583322132) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 7305604284502109274124) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46731190542357) (lf 3506545) (lf 108863597101106) (lf 46731190542357)) (node (lf 101717107957927) (lf 9371864822732938641460) (lf 101717107957927) (lf 101717107957927)) (node (lf 1089990970819895490) (lf 1157533969039278148) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16309182643) (lf 9002758783581515202574) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736280084) (lf 7822320286348798918672) (lf 134156391448686) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 9371900864724097204300) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 1098955282677071880) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979451) (lf 7748371182666264117268) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12215238823) (lf 7379481341585722294300) (lf 12215238823) (lf 12215238823)) (node (lf 117111747289221) (lf 97867339808776) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604055) (lf 882803388063301640) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 97866870046746) (lf 3318163) (lf 3318163)))) (node (node (node (lf 95117487743109) (lf 3293511) (lf 107763280150566) (lf 95117487743109)) (node (lf 1466419) (lf 7822320299542938452008) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 747686059164614682) (lf 61028197523471) (lf 61028197523471)) (node (lf 1958123) (lf 8781541968785162420236) (lf 1958123) (lf 1958123))) (node (node (lf 117110136283269) (lf 3539321) (lf 9224443991430813040690) (lf 117110136283269)) (node (lf 3825639449) (lf 9371900852629469298742) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 1157559257941311558) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641074869) (lf 8781532962685419290638) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 52231030431771) (lf 6862891440528599253016) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 9298239990318203011150) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694859) (lf 1125977980355592200) (lf 67626072694859) (lf 67626072694859)) (node (lf 138005018534075) (lf 7231925398996240449556) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1044931881915957412) (lf 9371783744745506291740) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 117661167575234) (lf 141303619682312) (lf 117661167575234) (lf 117661167575234)) (node (lf 778329) (lf 1107993268392067080) (lf 778329) (lf 778329)) (node (lf 3457297) (lf 111061009776666) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 13221666949) (lf 3473693) (lf 9224119724561060380708) (lf 13221666949)) (node (lf 11068316686594672459788) (lf 6862963501421172195358) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1044953874766045380) (lf 725160913396727822) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1712289) (lf 1098993765584617480) (lf 1712289) (lf 1712289))) (node (node (lf 96217938911371) (lf 3391829) (lf 115459861659686) (lf 96217938911371)) (node (lf 64324987297813) (lf 8043618180232095678508) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465169) (lf 891803996489564198) (lf 5436465169) (lf 5436465169)) (node (lf 132507191861423) (lf 6125012664882062114830) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14563877013) (lf 981891931754414110) (lf 9002920943954426413126) (lf 14563877013)) (node (lf 11585104751533025091610) (lf 9150548933142830039098) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65427317907539) (lf 1157555961688080488) (lf 65427317907539) (lf 65427317907539)) (node (lf 1684415537855774774) (lf 8781596013080202592270) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1319057) (lf 9371846792941266337816) (lf 1319057) (lf 1319057)) (node (lf 1564849) (lf 9150666044325327929434) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675210) (lf 1044919782924828680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 8781559987581718446100) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 22541666230281) (lf 3457325) (lf 108862657576996) (lf 22541666230281)) (node (lf 131403519221927) (lf 8855274911780210950174) (lf 131403519221927) (lf 131403519221927)) (node (lf 8634004080183119200394) (lf 10805690382) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1099005867796758692) (lf 1126034055449444360) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 82209907356971112272592904) (lf 3342691) (lf 9076897053841562697766) (lf 82209907356971112272592904)) (node (lf 134702322458773) (lf 7896134300734210031662) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948497) (lf 1157562554328760358) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731607728) (lf 7748371179367729233934) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 120407194820747) (lf 9371648630159615164432) (lf 9224317903835385970762) (lf 120407194820747)) (node (lf 4094124085) (lf 7896161336625625464904) (lf 4094124085) (lf 4094124085)) (node (lf 16577716439) (lf 1157562559697469558) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955258445145505848) (lf 9224480000436622770190) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 810742502202318980) (lf 9150296715071022415900) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663171) (lf 88520081375240) (lf 1663171) (lf 1663171)) (node (lf 16980353243) (lf 1125990074983677960) (lf 16980353243) (lf 16980353243)) (node (lf 9445881518900173848766) (lf 7748371185964799000602) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 24740957921293) (lf 3440961) (lf 9076870031144286797860) (lf 24740957921293)) (node (lf 3288670225) (lf 9371927861033094037534) (lf 3288670225) (lf 3288670225)) (node (lf 121509793800333) (lf 1157536164841340948) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664621449416) (lf 7305658327697637818380) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1243039678521868309) (lf 3309941) (lf 7748542335944778924082) (lf 1243039678521868309)) (node (lf 16577405111) (lf 9150566944242804670516) (lf 16577405111) (lf 16577405111)) (node (lf 51132995625029) (lf 13154656324) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867061) (lf 7305712371992677990414) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 103914386186389) (lf 9371846788543219826704) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091061) (lf 9372081008709192351820) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 738668406630367240) (lf 16711885013) (lf 16711885013)) (node (lf 13946306041455445885018) (lf 9224110708565712601108) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 57727112241161) (lf 7379508363183486566428) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 108862456250376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523603999) (lf 11945787400) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 9224173762259030786074) (lf 3482023) (lf 3482023)))) (node (node (node (lf 95118293049477) (lf 3195211) (lf 9224254833649393369126) (lf 95118293049477)) (node (lf 168229171806259) (lf 9371864816135868874792) (lf 168229171806259) (lf 168229171806259)) (node (lf 114912858267791) (lf 1157540563290570778) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 8781596011980690964492) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813060) (lf 3277179) (lf 9224263857341322543172) (lf 954862087250813060)) (node (lf 8120639513) (lf 9298140897932261146678) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319253) (lf 945866983227408458) (lf 134704470319253) (lf 134704470319253)) (node (lf 134705544077493) (lf 7453376396575170412558) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613844549646) (lf 7379409281792660979736) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325179) (lf 8855419056655101018196) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439179) (lf 882786895388639240) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372081034555501002938) (lf 8781451901190661357588) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 12550791341) (lf 7822338307344378200092) (lf 12550791341) (lf 12550791341)) (node (lf 40136939708425) (lf 141304022384648) (lf 40136939708425) (lf 40136939708425)) (node (lf 1056857) (lf 1044943972181000200) (lf 1056857) (lf 1056857)) (node (lf 3227925) (lf 9076743924857162055706) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 319497) (lf 3440927) (lf 7748434241857140441124) (lf 319497)) (node (lf 11611185293) (lf 6862999530218191224862) (lf 11611185293) (lf 11611185293)) (node (lf 12175328519692063703115) (lf 738678859104550926) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1990885) (lf 1071984262045827080) (lf 1990885) (lf 1990885))) (node (node (lf 783713206245908618) (lf 3375457) (lf 9224317884044176670758) (lf 783713206245908618)) (node (lf 134702591025331) (lf 9298140892434703007788) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965257) (lf 945847192018108454) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374734) (lf 7748326143371455447054) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 32437673631771) (lf 981897981551394894) (lf 115462009143366) (lf 32437673631771)) (node (lf 12685107355) (lf 9150566947541339553850) (lf 12685107355) (lf 12685107355)) (node (lf 12618104422856315822150) (lf 15973228654) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775308983) (lf 127552879132686) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1315079681447624741) (lf 6198817663272125448220) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548465) (lf 9372081016405773746266) (lf 1548465) (lf 1548465)) (node (lf 9224362949183415074970) (lf 1107970178647539720) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69827243663423) (lf 8781596016378737475604) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 9740205152083657228297) (lf 3195187) (lf 7748542328248197529636) (lf 9740205152083657228297)) (node (lf 12819226767) (lf 8043681222930297585694) (lf 12819226767) (lf 12819226767)) (node (lf 44535388921925) (lf 1157559254183215118) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 78074720927756) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316511015053) (lf 3211631) (lf 7748515314347014651954) (lf 97316511015053)) (node (lf 9002857885867424645268) (lf 9371873826633658515502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 185823237144659) (lf 1157540564901183538) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846332147) (lf 9224110705267177717774) (lf 16846332147) (lf 16846332147))) (node (node (lf 981886983952629915) (lf 7379454313390888255504) (lf 9076870052035007725642) (lf 981886983952629915)) (node (lf 4094074925) (lf 8855419050058031251528) (lf 4094074925) (lf 4094074925)) (node (lf 8120901719) (lf 747674506507681800) (lf 8120901719) (lf 8120901719)) (node (lf 136905641238713) (lf 84672327663636) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026919682631049348) (lf 8043537106642709839900) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1459212463857270853) (lf 141296773742600) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832803997) (lf 909818389160312840) (lf 14832803997) (lf 14832803997)) (node (lf 1056889) (lf 9224110711864247484442) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1207006483456327693) (lf 3547567) (lf 7453286337776762372134) (lf 1207006483456327693)) (node (lf 11879702673) (lf 7379508369780556333096) (lf 11879702673) (lf 11879702673)) (node (lf 990906280989769868) (lf 1157552657516003348) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1117024664621220008) (lf 9002758782482003574796) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 99516339658901) (lf 3277175) (lf 9224281861844227407922) (lf 99516339658901)) (node (lf 135801968418983) (lf 9372080995515052818484) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135158293) (lf 1157536168196784198) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675405039931916340) (lf 8781451897892126474254) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 6936696433977169445004) (lf 8043708236831480463376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228341815) (lf 9150548944137946316878) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 891790796242665480) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140459) (lf 7453232284685629177876) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 101716168335525) (lf 7379535384781250838556) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 141301337702408) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 1125997771565187080) (lf 14967070879) (lf 14967070879)) (node (lf 3383707) (lf 9224254827052323602458) (lf 3383707) (lf 3383707)))) (node (node (node (lf 6346382602072256233604) (lf 3342667) (lf 108862791794726) (lf 6346382602072256233604)) (node (lf 133603213631667) (lf 9150512894450206359592) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 1157555956453589018) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 5682263785514463297550) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14429905049) (lf 3441021) (lf 9002920942854914785348) (lf 14429905049)) (node (lf 16711622839) (lf 9372080996614564446262) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 17248632906) (lf 134705007206597) (lf 134705007206597)) (node (lf 9150688575524852891828) (lf 8781541969884674048014) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 122606218076303) (lf 7379481339386699038744) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 9372026969911710318676) (lf 12819226783) (lf 12819226783)) (node (lf 121510733373595) (lf 1044916484389896200) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 107762072190996) (lf 2072701) (lf 2072701))) (node (node (lf 15772115117) (lf 8043735265026314502172) (lf 15772115117) (lf 15772115117)) (node (lf 114912455614661) (lf 738678858970333196) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827033) (lf 1107994367903711240) (lf 1827033) (lf 1827033)) (node (lf 3375385) (lf 135250265948186) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 1597573) (lf 3522841) (lf 7231871364596804927524) (lf 1597573)) (node (lf 102266259734666) (lf 9371927859933582409756) (lf 102266259734666) (lf 102266259734666)) (node (lf 128107132035269) (lf 1157532865769537548) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810641) (lf 1071967769371164680) (lf 1810641) (lf 1810641))) (node (node (lf 7527046286980976582788) (lf 3539279) (lf 8560199068592405823526) (lf 7527046286980976582788)) (node (lf 133053390700723) (lf 9371927866530652176424) (lf 133053390700723) (lf 133053390700723)) (node (lf 131405532684431) (lf 891802896977936420) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503521126143666798638) (lf 7453151216593801478158) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117659959279768) (lf 3383707) (lf 134153572876356) (lf 117659959279768)) (node (lf 16711622825) (lf 9371864826031473524794) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834406036) (lf 14094180434) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69827109511223) (lf 111060204470286) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270367) (lf 8043618169236979400728) (lf 270367) (lf 270367)) (node (lf 516145) (lf 9371927891819419615318) (lf 516145) (lf 516145)) (node (lf 138003676356811) (lf 1125981278890524680) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658288700) (lf 8560181044298291658772) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1179981587828293640) (lf 3211559) (lf 7748515306650433257508) (lf 1179981587828293640)) (node (lf 1433647) (lf 9371765731446508404766) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 882794047180668942) (lf 120410416455883) (lf 120410416455883)) (node (lf 133056612303042) (lf 16375513096) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 1187857) (lf 3514795) (lf 130853024677926) (lf 1187857)) (node (lf 134702322573477) (lf 7379508373079091216430) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948559) (lf 1071947981584711718) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 9076491716680959082510) (lf 1974385) (lf 1974385))) (node (node (lf 1270064576834289691) (lf 6198790635077291409424) (lf 130855172161606) (lf 1270064576834289691)) (node (lf 12819325083) (lf 9372080998813587701818) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631495) (lf 17248993398) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822262) (lf 130851414065166) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 95119098552453) (lf 6862900449926877265948) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105529) (lf 10805583880) (lf 2105529) (lf 2105529)) (node (lf 8389369941) (lf 891802890870751240) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711701987074490430) (lf 9224443974938138624020) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 10403045515) (lf 3424565) (lf 115459727441956) (lf 10403045515)) (node (lf 131403384938639) (lf 9150512888952648220702) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052440094493458444) (lf 747686058761961492) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835899593) (lf 81373255860236) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 936845490254913676) (lf 3441009) (lf 7453376416366379712562) (lf 936845490254913676)) (node (lf 65424633258023) (lf 9150404814656219037748) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206034056162730178) (lf 1157559256599134258) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 7748380186566983991310) (lf 16577880243) (lf 16577880243))) (node (node (lf 51129237069845) (lf 7379535378184181071888) (lf 134154512400466) (lf 51129237069845)) (node (lf 8389107741) (lf 9372062992111659581512) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 1044912086343319560) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 6125057704176870785044) (lf 2056315) (lf 2056315))) (node (node (lf 100067236446375) (lf 9371720694350722990108) (lf 100067236446375) (lf 100067236446375)) (node (lf 125907840344261) (lf 91270269943816) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087631) (lf 1098969576328445960) (lf 6376087631) (lf 6376087631)) (node (lf 2105585) (lf 7231925402294775332890) (lf 2105585) (lf 2105585)))) (node (node (node (lf 112710479093899) (lf 3293509) (lf 7453367402570055188518) (lf 112710479093899)) (node (lf 11879653521) (lf 9150422822457658785832) (lf 11879653521) (lf 11879653521)) (node (lf 43435743043599) (lf 1157560354097512468) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266891) (lf 9224173754562449391628) (lf 8255266891) (lf 8255266891))) (node (node (lf 99516339626117) (lf 3449251) (lf 130853829984306) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 7896134305132256542774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771155) (lf 17248600134) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028021) (lf 7748515294555805351950) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1302559) (lf 9372062961325334003728) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 9298140911126400680014) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905947) (lf 1071934784021839880) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578791643) (lf 9002758786880050085908) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 128105521160357) (lf 8855274910680699322396) (lf 128105521160357) (lf 128105521160357)) (node (lf 118211393167559) (lf 130852689133576) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 13153894408) (lf 14966972575) (lf 14966972575)) (node (lf 3375377) (lf 8781541976481743814682) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 11074117765) (lf 3375389) (lf 91270471270436) (lf 11074117765)) (node (lf 128655344124042) (lf 6862945487022662680606) (lf 128655344124042) (lf 128655344124042)) (node (lf 1044949476249747652) (lf 17248124940) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2105561) (lf 1044950569250865160) (lf 2105561) (lf 2105561))) (node (node (lf 43432789811215) (lf 3277139) (lf 9076707902657212792870) (lf 43432789811215)) (node (lf 29140480991253) (lf 9372062974519473537064) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 1157555957124677668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090799) (lf 9002677718788222386190) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10330573028833030774792) (lf 878304192388087836) (lf 7748542346939895201862) (lf 10330573028833030774792)) (node (lf 67624059232283) (lf 9371873833230728282170) (lf 67624059232283) (lf 67624059232283)) (node (lf 1761367) (lf 1157560358258262098) (lf 1761367) (lf 1761367)) (node (lf 1684415537923153974) (lf 9224281842053018107918) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1319071) (lf 8043681219631762702360) (lf 1319071) (lf 1319071)) (node (lf 96718788214909369626001440) (lf 9298276023513268551766) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 120410684874907) (lf 882790193923571720) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067049149) (lf 9224263830953043476500) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2751668233) (lf 3506473) (lf 9076680879959936892964) (lf 2751668233)) (node (lf 11879702671) (lf 7822257243650597011486) (lf 11879702671) (lf 11879702671)) (node (lf 120410416439435) (lf 945844441963970574) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443547845) (lf 1108016358136594440) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854089) (lf 3228003) (lf 9003083055948826001446) (lf 26939175854089)) (node (lf 134702591025301) (lf 9371783754641110941742) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432081) (lf 1107976778603741222) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991730552880) (lf 7231862345302922264590) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120407060603019) (lf 7379400270195359711248) (lf 9224444002425929318470) (lf 120407060603019)) (node (lf 138001260109979) (lf 8855365006862502707272) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577650899) (lf 1157560360137310318) (lf 16577650899) (lf 16577650899)) (node (lf 2039929) (lf 9003083042754686468110) (lf 2039929) (lf 2039929))) (node (node (lf 99517413499013) (lf 7895918118056491204636) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445588753034933305504) (lf 2105377) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369885) (lf 1071946878649925640) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106302) (lf 7231862351899992031258) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13624369291) (lf 3350935) (lf 9224416962136467374116) (lf 13624369291)) (node (lf 3288703017) (lf 8855419026968287068190) (lf 3288703017) (lf 3288703017)) (node (lf 121509793849541) (lf 1157532866306408468) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803241) (lf 7748326142271943819276) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 46732801155093) (lf 3539313) (lf 8781541989675883348018) (lf 46732801155093)) (node (lf 12416639155) (lf 8043708256622689763380) (lf 12416639155) (lf 12416639155)) (node (lf 1089990970954113218) (lf 1157540566109143108) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 9076545759876487626766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280076) (lf 8043681215233716191248) (lf 137454926381166) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 9150666036628746534988) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 1107962482066030600) (lf 16711885015) (lf 16711885015)) (node (lf 68727732002875) (lf 8781388850795878055956) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1384489) (lf 8043564128240474112028) (lf 1384489) (lf 1384489)) (node (lf 125907840311429) (lf 141299189956616) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376054815) (lf 891810587452260360) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 8781451904489196240922) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112709673787525) (lf 3424585) (lf 8781532975879558823974) (lf 112709673787525)) (node (lf 32439284441139) (lf 8043681228427855724584) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 1157516374034399258) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250187) (lf 9224263826554996965388) (lf 16846250187) (lf 16846250187))) (node (node (lf 810733705035423876) (lf 3187075) (lf 108864805060676) (lf 810733705035423876)) (node (lf 8120639541) (lf 8855401025763917086774) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785941) (lf 1157560357452955718) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664461525) (lf 9002893891570336563214) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960966121102983182) (lf 7379400274593406222360) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12819325111) (lf 9372026966613175435342) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 738671705165299720) (lf 50033349713947) (lf 50033349713947)) (node (lf 138004481663163) (lf 7305712375291212873748) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1044936279962468516) (lf 7527172387765978988572) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 117661570228418) (lf 135250735710216) (lf 117661570228418) (lf 117661570228418)) (node (lf 778321) (lf 1126007667169984520) (lf 778321) (lf 778321)) (node (lf 3490065) (lf 9076707896060143026202) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 13221798021) (lf 3490077) (lf 7231925407792333471780) (lf 13221798021)) (node (lf 11879686309) (lf 8043555122140730982430) (lf 11879686309) (lf 11879686309)) (node (lf 1663051) (lf 1157506477624295438) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 1108000964973576200) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113810124955787) (lf 3424597) (lf 8781596026274342125606) (lf 113810124955787)) (node (lf 93091568025198314593222676) (lf 7527172396562072010796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448841) (lf 1157533967026012198) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485263) (lf 6567734522651896659982) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14564139161) (lf 1144021519950659638) (lf 9076707920249398837318) (lf 14564139161)) (node (lf 12685107379) (lf 9298122885732774887482) (lf 12685107379) (lf 12685107379)) (node (lf 65426781003847) (lf 1157559260223012968) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775538391) (lf 9002956941965119864846) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1351717) (lf 9371864807339775852568) (lf 1351717) (lf 1351717)) (node (lf 1564833) (lf 9298239996915272777818) (lf 1564833) (lf 1564833)) (node (lf 8191345281055680184474) (lf 10334978056) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204125884) (lf 9076707892761608142868) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 40133852274697) (lf 3506477) (lf 8781541981979301953572) (lf 40133852274697)) (node (lf 12819226791) (lf 9150422816960100646942) (lf 12819226791) (lf 12819226791)) (node (lf 8634058123378647646346) (lf 17248141326) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1908841) (lf 1126035154961088520) (lf 1908841) (lf 1908841))) (node (node (lf 82209907429036952849072140) (lf 3178857) (lf 9224471006431507546150) (lf 82209907429036952849072140)) (node (lf 6936804533563976614036) (lf 8855364992568851546158) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8855378520966094717072) (lf 1157532868319674418) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818464106941382832) (lf 90169483231246) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120409073901723) (lf 6862900443329807499280) (lf 130855440597066) (lf 120409073901723)) (node (lf 4094124077) (lf 8855392028460266979400) (lf 4094124077) (lf 4094124077)) (node (lf 16577650887) (lf 639588113840177160) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955257345633878072) (lf 6567734525950431543316) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1026919682631073957) (lf 9297870667660967264284) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1728707) (lf 76974471086088) (lf 1728707) (lf 1728707)) (node (lf 14832853149) (lf 801731996492808200) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 90170288537626) (lf 2105473) (lf 2105473)))) (node (node (node (lf 42333143965709) (lf 3473729) (lf 9224443983734231646244) (lf 42333143965709)) (node (lf 7583703057) (lf 9372026940224896368670) (lf 7583703057) (lf 7583703057)) (node (lf 990906280989769924) (lf 945844442366623764) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1117024664621449384) (lf 7748380185467472363532) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1243039680132481045) (lf 3342709) (lf 111062620389426) (lf 1243039680132481045)) (node (lf 105015642841255) (lf 9298140896832749518900) (lf 105015642841255) (lf 105015642841255)) (node (lf 51132995624981) (lf 17248583748) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305913909) (lf 7453286324582622838798) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 121506572230805) (lf 7600977371862391160848) (lf 121506572230805) (lf 121506572230805)) (node (lf 12684992669) (lf 9150539936938691559502) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 747675606019325960) (lf 14564368537) (lf 14564368537)) (node (lf 13946297033705294348346) (lf 6567788569145960087572) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 57727112224777) (lf 8043591149838238384156) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 141300532297736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070935) (lf 1071954575231434760) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 7453367395972985421850) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112710479093893) (lf 3244363) (lf 7453376409769309945894) (lf 112710479093893)) (node (lf 102816619602099) (lf 7896134297435675148328) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967695) (lf 1157552657918656538) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574827) (lf 9076743917160580661260) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087519248516) (lf 3309947) (lf 7748542345840383574084) (lf 954862087519248516)) (node (lf 12416639157) (lf 9150666024534118629430) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 1157540566511796298) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040563618513108) (lf 7748524301755060109326) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671579279) (lf 8043492068447412797464) (lf 10671579279) (lf 10671579279)) (node (lf 12819292335) (lf 9298140914424935563348) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139091) (lf 891794094777597960) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034554964132026) (lf 9002812830075578630164) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 11745468555) (lf 8043699236229295472668) (lf 11745468555) (lf 11745468555)) (node (lf 57729259986953) (lf 725157614727577612) (lf 57729259986953) (lf 57729259986953)) (node (lf 729121) (lf 13288128520) (lf 729121) (lf 729121)) (node (lf 3277077) (lf 127553684439066) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 581641) (lf 3178789) (lf 8560090981101837107236) (lf 581641)) (node (lf 12684992653) (lf 7379508364282998194206) (lf 12684992653) (lf 12684992653)) (node (lf 1486237360290627659) (lf 747686058359308302) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1876163) (lf 1099005860212703240) (lf 1876163) (lf 1876163))) (node (node (lf 927828394321764490) (lf 3408225) (lf 127554489745446) (lf 927828394321764490)) (node (lf 103915996995749) (lf 9371927868729675431980) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436416017) (lf 1157540564095877158) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788374702) (lf 8559982882616152113166) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 50029859676187) (lf 1135020368882270286) (lf 9002956972751445442630) (lf 50029859676187)) (node (lf 16845873339) (lf 9298140900131284402234) (lf 16845873339) (lf 16845873339)) (node (lf 119311441748167) (lf 17248927854) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310421719) (lf 8781695092272004923406) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 160531650773029) (lf 6346391615862070296604) (lf 160531650773029) (lf 160531650773029)) (node (lf 1548449) (lf 9298276037806919712880) (lf 1548449) (lf 1548449)) (node (lf 9224371956382669815962) (lf 1125984577425457160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69826975227999) (lf 9076743921558627172372) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 9597722763) (lf 3277107) (lf 8781559996377811468324) (lf 9597722763)) (node (lf 16040583343) (lf 9150485867354883948574) (lf 16040583343) (lf 16040583343)) (node (lf 51132458688581) (lf 1107963581577830414) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500509225) (lf 8781289767206029213708) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 792721505079378060) (lf 3244399) (lf 107764085456946) (lf 792721505079378060)) (node (lf 1499191) (lf 9371927869829187059758) (lf 1499191) (lf 1499191)) (node (lf 185823505580115) (lf 1157552659529269298) (lf 185823505580115) (lf 185823505580115)) (node (lf 16443662547) (lf 6567788565847425204238) (lf 16443662547) (lf 16443662547))) (node (node (lf 981886983818403978) (lf 7379472327789397770256) (lf 9076897073632771997770) (lf 981886983818403978)) (node (lf 4094074909) (lf 9150566955237920948296) (lf 4094074909) (lf 4094074909)) (node (lf 5973401625) (lf 801717702841434120) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812360920) (lf 8781343814799604269076) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1368103) (lf 9371702679952213475356) (lf 1368103) (lf 1368103)) (node (lf 178125984563269) (lf 88520618311688) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353229) (lf 945847186716147720) (lf 16980353229) (lf 16980353229)) (node (lf 1056881) (lf 7231871359099246788634) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1207006484530167821) (lf 3178821) (lf 8560090982201348735014) (lf 1207006484530167821)) (node (lf 16174686383) (lf 9371765736944066543656) (lf 16174686383) (lf 16174686383)) (node (lf 990904631520952460) (lf 10805739540) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9150666052578913616040) (lf 9224119711366920847372) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117108525703317) (lf 3309943) (lf 8781596032871411892274) (lf 117108525703317)) (node (lf 16577388723) (lf 8043618185729653817398) (lf 16577388723) (lf 16577388723)) (node (lf 64327135043605) (lf 945864784204152902) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675407238955171892) (lf 9002812826777043746830) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 8117288054694580748428) (lf 9150512881256066826256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228341807) (lf 9298122896727891165262) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 909805195020582920) (lf 1794139) (lf 1794139)) (node (lf 139105067163867) (lf 7748380189865518874644) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 128104447402149) (lf 7600896313666168111132) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302198343) (lf 127554154201096) (lf 5302198343) (lf 5302198343)) (node (lf 14967038159) (lf 891820483057057800) (lf 14967038159) (lf 14967038159)) (node (lf 3293449) (lf 7453376403172240179226) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7526974222789667537028) (lf 3391821) (lf 8781541983078813581350) (lf 7526974222789667537028)) (node (lf 102266796671155) (lf 9150539916047970631720) (lf 102266796671155) (lf 102266796671155)) (node (lf 131406606491851) (lf 1157559254988521498) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826572574767) (lf 6051198666989325418510) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429905055) (lf 3473789) (lf 9224281871739832057924) (lf 14429905055)) (node (lf 12416622761) (lf 8043681238323460374586) (lf 12416622761) (lf 12416622761)) (node (lf 121510330671253) (lf 1157555959674814538) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298262528114529304756) (lf 9076689875064563744782) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12819095695) (lf 7379508360984463310872) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 9372062998708729348180) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139035) (lf 9932275720) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084829) (lf 8781532965983954173972) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 15772000395) (lf 8043744272225569259548) (lf 15772000395) (lf 15772000395)) (node (lf 119310502125765) (lf 1157515273583230988) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827025) (lf 1126008766681628680) (lf 1827025) (lf 1827025)) (node (lf 3408153) (lf 137449289236506) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1597579) (lf 3244315) (lf 7305658340891777351716) (lf 1597579)) (node (lf 128655344124076) (lf 9372026939125384740892) (lf 128655344124076) (lf 128655344124076)) (node (lf 128107668906181) (lf 1157540562351046668) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105565) (lf 1098989367538040840) (lf 2105565) (lf 2105565))) (node (node (lf 1171471) (lf 3162451) (lf 111061815083046) (lf 1171471)) (node (lf 1482805) (lf 9150666016837537234984) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 1157552658589745188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538449985582) (lf 7748299121773691174926) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14362787998) (lf 3506559) (lf 135253084520516) (lf 14362787998)) (node (lf 16711622809) (lf 7896134307331279798330) (lf 16711622809) (lf 16711622809)) (node (lf 9002984002601856041108) (lf 17248698450) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528440148023) (lf 8781559984283183562766) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270365) (lf 7527172385566955733016) (lf 270365) (lf 270365)) (node (lf 1056831) (lf 9150666042126304673878) (lf 1056831) (lf 1056831)) (node (lf 122610245001371) (lf 738675003700232200) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020102025499227422780) (lf 8781541973183208931348) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1677860873) (lf 3326247) (lf 8560172045895129923620) (lf 1677860873)) (node (lf 61026049777679) (lf 7379535385880762466334) (lf 61026049777679) (lf 61026049777679)) (node (lf 129206509478091) (lf 1157532865903755278) (lf 129206509478091) (lf 129206509478091)) (node (lf 16443580645) (lf 16509747208) (lf 16443580645) (lf 16443580645))) (node (node (lf 9346855575561) (lf 3539297) (lf 134151559610406) (lf 9346855575561)) (node (lf 134702322573461) (lf 7600869301964008489006) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027448465) (lf 1157555957258895398) (lf 14027448465) (lf 14027448465)) (node (lf 62129856913489) (lf 9224065669270903930894) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87421711769739) (lf 7379382255796850196496) (lf 134153707094086) (lf 87421711769739)) (node (lf 16845889723) (lf 8855355999663247949896) (lf 16845889723) (lf 16845889723)) (node (lf 14967038163) (lf 16778535034) (lf 14967038163) (lf 14967038163)) (node (lf 1117028513516011702) (lf 134149948997646) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 125905692598437) (lf 7379409283991684235292) (lf 125905692598437) (lf 125905692598437)) (node (lf 1450145) (lf 88520216551438) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 909817289648668680) (lf 6241820701) (lf 6241820701)) (node (lf 140204578889967) (lf 9224470996535902896148) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1171595) (lf 3359031) (lf 8781596025174830497828) (lf 1171595)) (node (lf 8781505959783715618958) (lf 9371873817837565493278) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249052440094493409292) (lf 1157516373631746068) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835899561) (lf 6125012663782550487052) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220629) (lf 3457393) (lf 7748524321546269409330) (lf 1220629)) (node (lf 11437260579666835947558) (lf 9371765743541136310324) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 981902380739748034) (lf 1157560356110778418) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16846315731) (lf 8560036925811680657422) (lf 16846315731) (lf 16846315731))) (node (node (lf 85835946946058649289785356) (lf 8043618164838932889616) (lf 137453047332946) (lf 85835946946058649289785356)) (node (lf 12685107381) (lf 9372081006510169096264) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 9395339272) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979499) (lf 7231862348601457147924) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 11678318759) (lf 6715398554930970476572) (lf 11678318759) (lf 11678318759)) (node (lf 112713432342661) (lf 91268122460168) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604059) (lf 1107976775717404680) (lf 8523604059) (lf 8523604059)) (node (lf 3187075) (lf 7305712378589747757082) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112711552835723) (lf 3342661) (lf 7748515307749944885286) (lf 112711552835723)) (node (lf 16174686377) (lf 7527172394363048755240) (lf 16174686377) (lf 16174686377)) (node (lf 61029271330891) (lf 1157562553120800788) (lf 61029271330891) (lf 61029271330891)) (node (lf 16846282987) (lf 107761535320076) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525670533) (lf 3473785) (lf 9003083062545895768114) (lf 117108525670533)) (node (lf 3825655833) (lf 9150512902146787754038) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530389) (lf 1157555959406379078) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641205973) (lf 8560172033800502018062) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 34636696870927) (lf 9372080975723843518480) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 9371927887421373104206) (lf 4228243487) (lf 4228243487)) (node (lf 52232909840411) (lf 1098956382188716040) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578791611) (lf 9076545763175022510100) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 828759099802173604) (lf 9150422815860589019164) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 963883583378350274) (lf 141303216979976) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587295) (lf 1071964470836232200) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 9076689881661633511450) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 13221601413) (lf 3391773) (lf 8781397866791225835556) (lf 13221601413)) (node (lf 1417261) (lf 7379454321087469649950) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 1157559254048997388) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1777825) (lf 14093533192) (lf 1777825) (lf 1777825))) (node (node (lf 43433863553039) (lf 3293523) (lf 9224281855247157641254) (lf 43433863553039)) (node (lf 64324987412517) (lf 9372080988917983051816) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125265038) (lf 1157559255659610148) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 9224038647673139658766) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84628054252200188107194376) (lf 981891931620196380) (lf 111063962566726) (lf 84628054252200188107194376)) (node (lf 67624193450011) (lf 8043735281518988918842) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426915254355) (lf 1157562557281550418) (lf 65426915254355) (lf 65426915254355)) (node (lf 1684412239320891446) (lf 8560235084195285319694) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1319069) (lf 8855337958876459368472) (lf 1319069) (lf 1319069)) (node (lf 1564861) (lf 9372062999808240975958) (lf 1564861) (lf 1564861)) (node (lf 138003407855771) (lf 891797393312530440) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975676) (lf 7748542319452104507412) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4899151881) (lf 3375405) (lf 9224254832549881741348) (lf 4899151881)) (node (lf 16040468655) (lf 7896044219945569435678) (lf 16040468655) (lf 16040468655)) (node (lf 8634058124478226456770) (lf 1157540562485264398) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443547813) (lf 1126030756914511880) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898505) (lf 3260771) (lf 9076870032243798425638) (lf 44531361898505)) (node (lf 103915996881045) (lf 7600959373956556062766) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948553) (lf 1157560355305472038) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161131920359472) (lf 7305649321597894688782) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 120409073885339) (lf 7822122127965194256400) (lf 115462277578826) (lf 120409073885339)) (node (lf 16845856923) (lf 9150512912042392404040) (lf 16845856923) (lf 16845856923)) (node (lf 135804653068487) (lf 1157562559160598638) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440393833) (lf 9076870019049658892302) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125906229502117) (lf 8043492070646436053020) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 137449759055994) (lf 1614019) (lf 1614019)) (node (lf 14832853205) (lf 1098968476816801800) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 7305649328194964455450) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1663115) (lf 3375425) (lf 130852890460196) (lf 1663115)) (node (lf 3288702993) (lf 9150566932148176764958) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 891801246838079508) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789159081) (lf 84671790792716) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801187861) (lf 3178869) (lf 9076689894855773044786) (lf 46732801187861)) (node (lf 12416639143) (lf 8855392017465150701620) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 1044942876494856260) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 9224119712466432475150) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736230924) (lf 9150485859658302554128) (lf 9224480053213180903534) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 9372026965513663807564) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 1125976880843948040) (lf 14564384921) (lf 14564384921)) (node (lf 68727731871803) (lf 9002749779680795328532) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 22542605918217) (lf 9371729701549977747484) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377182341) (lf 107762944606216) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523604047) (lf 909824986230177800) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 9002812833374113513498) (lf 3416479) (lf 3416479)))) (node (node (node (lf 95118293082253) (lf 3539273) (lf 9002893904764476096550) (lf 95118293082253)) (node (lf 168228903354419) (lf 9298059825442386935848) (lf 168228903354419) (lf 168228903354419)) (node (lf 114912858300615) (lf 882794047985975322) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056427) (lf 9002920912068589207564) (lf 2056427) (lf 2056427))) (node (node (lf 954848893111279748) (lf 3219847) (lf 8781541999571487998020) (lf 954848893111279748)) (node (lf 3825541145) (lf 9298122883533751631926) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 1126008769299300422) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 9076680867865308987406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613844549658) (lf 8043483061248158040088) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12819325103) (lf 9372062995410194464846) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 747678904554258440) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034555501134042) (lf 7453286327881157722132) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1044936280432255142) (lf 7822320292945868685340) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1646665) (lf 141303753916424) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 909835981346619400) (lf 761945) (lf 761945)) (node (lf 3522833) (lf 9224281848650087874586) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 882795696851353733) (lf 3359007) (lf 7305712384087305895972) (lf 882795696851353733)) (node (lf 11879686285) (lf 6862972508620426952734) (lf 11879686285) (lf 11879686285)) (node (lf 50033081294923) (lf 725164211931660302) (lf 50033081294923) (lf 50033081294923)) (node (lf 2900074) (lf 1126015363751493640) (lf 2900074) (lf 2900074))) (node (node (lf 113811198697611) (lf 3359063) (lf 9002956955159259398182) (lf 113811198697611)) (node (lf 101716973740197) (lf 9371864818334892130348) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965261) (lf 909818394999078950) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 7231817309306648477710) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 972878685320454292) (lf 981891933633462330) (lf 9224281872839343685702) (lf 972878685320454292)) (node (lf 103916399648923) (lf 9371909862027747311674) (lf 103916399648923) (lf 103916399648923)) (node (lf 65427317907527) (lf 1157560359734657128) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204444672215) (lf 9076743918260092289038) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29140078370853) (lf 9372026936926361485336) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105535) (lf 9372026973210245202010) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029675162) (lf 1071941381091704840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243729007) (lf 9224281845351552991252) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 40134926016521) (lf 3359023) (lf 9076689887159191650340) (lf 40134926016521)) (node (lf 11745419407) (lf 9297996769550045495326) (lf 11745419407) (lf 11745419407)) (node (lf 8634058124478159274122) (lf 1157555955648282638) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642313) (lf 6124958620587021942796) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849072136) (lf 3211625) (lf 7305793456577180106802) (lf 82209907429036952849072136)) (node (lf 9002857885867424759972) (lf 9150512897748741242926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 1157533967831318578) (lf 1728595) (lf 1728595)) (node (lf 1153054011328954544) (lf 9002749776382260445198) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 837756402579759242) (lf 7379409277394614468624) (lf 135253487173706) (lf 837756402579759242)) (node (lf 4094124061) (lf 9150539933640156676168) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571270) (lf 693631310173929480) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554793) (lf 7305604288900155785236) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026915284316102788) (lf 9371657643955939688476) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1613893) (lf 141296639508488) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 882796790993436680) (lf 14832804045) (lf 14832804045)) (node (lf 1056895) (lf 8781388854094412939290) (lf 1056895) (lf 1056895)))) (node (node (node (lf 42334217707533) (lf 3506497) (lf 7231925408891845099558) (lf 42334217707533)) (node (lf 11879702701) (lf 9372080983420424912926) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 1157540562887917588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992018976014504) (lf 8560036924712169029644) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1243039680132513813) (lf 3211639) (lf 8781560004074392862770) (lf 1243039680132513813)) (node (lf 12819292339) (lf 9371927873127721943092) (lf 12819292339) (lf 12819292339)) (node (lf 64327135158341) (lf 1098986072023400516) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 7748434229762512535566) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386137229) (lf 7822338300747308433424) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091053) (lf 8043744299713359953998) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 801718802353078280) (lf 16711885001) (lf 16711885001)) (node (lf 13946306040904549089338) (lf 7231871355800711905300) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 89464347826477860678565896) (lf 6863008536317934354460) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8412670170696942895236) (lf 111061479538696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967070927) (lf 1098976173398310920) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 7748515301152875118618) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552835717) (lf 3260747) (lf 7748524314949199642662) (lf 112711552835717)) (node (lf 133602945179827) (lf 8043708250025619996712) (lf 133602945179827) (lf 133602945179827)) (node (lf 122609439695047) (lf 10805788698) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856929871) (lf 9224317869750525509644) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12282224793) (lf 3391869) (lf 111063828348996) (lf 12282224793)) (node (lf 12416639145) (lf 9372026953419035902006) (lf 12416639145) (lf 12416639145)) (node (lf 119311307415701) (lf 1044946175029739594) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298276040563618513076) (lf 8560181040999756775438) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12819095707) (lf 7379454317788934766616) (lf 12819095707) (lf 12819095707)) (node (lf 12819292319) (lf 9371927890719907987540) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439131) (lf 909808493555515400) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 9076599806370551054356) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15772016813) (lf 9371864809538799108124) (lf 15772016813) (lf 15772016813)) (node (lf 57729259970569) (lf 725160913262510092) (lf 57729259970569) (lf 57729259970569)) (node (lf 106390194915959185433296928) (lf 1071965570347876360) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293461) (lf 130852219371546) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 319503) (lf 3260709) (lf 97867541135396) (lf 319503)) (node (lf 97318390243469) (lf 8043591150937750011934) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486246156383649867) (lf 1157516373229092878) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1990891) (lf 1108013059601661960) (lf 1990891) (lf 1990891))) (node (node (lf 927837190414786698) (lf 3440993) (lf 8781695105466144456742) (lf 927837190414786698)) (node (lf 103915996995733) (lf 9150666019036560490540) (lf 103915996995733) (lf 103915996995733)) (node (lf 7583965201) (lf 1157552658723962918) (lf 7583965201) (lf 7583965201)) (node (lf 1080995317913600174) (lf 84671925010446) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 50031738724379) (lf 1144027568137027662) (lf 9224317901636362715206) (lf 50031738724379)) (node (lf 138001394393243) (lf 9371927876426256826426) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384979) (lf 16375881844) (lf 14564384979) (lf 14564384979)) (node (lf 135805995245751) (lf 9003056021156922195982) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 160532187643941) (lf 6420178592157042720796) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105533) (lf 9372063014101892137072) (lf 2105533) (lf 2105533)) (node (lf 6241869909) (lf 747687700647411720) (lf 6241869909) (lf 6241869909)) (node (lf 69826975227967) (lf 9224317874148572020756) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 10403029131) (lf 3309875) (lf 9002920925262728740900) (lf 10403029131)) (node (lf 16040452239) (lf 8043699237328807100446) (lf 16040452239) (lf 16040452239)) (node (lf 42336231399437) (lf 1157560353694859278) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361844068098120) (lf 9002650696090946486284) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 936836693155233932) (lf 3260783) (lf 8781532982476628590642) (lf 936836693155233932)) (node (lf 65424767508531) (lf 9150666020136072118318) (lf 65424767508531) (lf 65424767508531)) (node (lf 185823505596499) (lf 11946696754) (lf 185823505596499) (lf 185823505596499)) (node (lf 16443662515) (lf 7231871352502177021966) (lf 16443662515) (lf 16443662515))) (node (node (lf 981886983952621706) (lf 9371720687753653223440) (lf 9224471026222716846154) (lf 981886983952621706)) (node (lf 8389107765) (lf 9150666034429723279432) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 891789696731021320) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812229816) (lf 9002704743684521541652) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3691323431) (lf 6862963500321660567580) (lf 3691323431) (lf 3691323431)) (node (lf 178126521434181) (lf 141297176444936) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832738461) (lf 1044926379994693640) (lf 14832738461) (lf 14832738461)) (node (lf 2105599) (lf 7305658335394219212826) (lf 2105599) (lf 2105599)))) (node (node (node (lf 95117487743115) (lf 3195205) (lf 97867675353126) (lf 95117487743115)) (node (lf 11879686313) (lf 7379535391378320605224) (lf 11879686313) (lf 11879686313)) (node (lf 990906280989720716) (lf 17248190484) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1925227) (lf 7305712370893166362636) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190661) (lf 3375481) (lf 9002956961756329164850) (lf 99516071190661)) (node (lf 12819292327) (lf 9297996782744185028662) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400632852) (lf 1044943976006484038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 9224173755661961019406) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8117414157133615939732) (lf 9371873810140984098832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341791) (lf 9371909873022863589454) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978123) (lf 945833992576417800) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067032763) (lf 8560036929110215540756) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128104984289447) (lf 7822257242551085383708) (lf 128104984289447) (lf 128104984289447)) (node (lf 5839069255) (lf 141302814277640) (lf 5839069255) (lf 5839069255)) (node (lf 17114587351) (lf 909834881834975240) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 7748524308352129875994) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7527046280383705464964) (lf 3457357) (lf 9076689888258703278118) (lf 7527046280383705464964)) (node (lf 1089973376620331187) (lf 9371900844932887904296) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 131405532717199) (lf 1157560354500165658) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856700463) (lf 6124985643284297842702) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12215107736) (lf 3506557) (lf 115461874925636) (lf 12215107736)) (node (lf 12416622745) (lf 8855337977568157040698) (lf 12416622745) (lf 12416622745)) (node (lf 134704470204565) (lf 1157560357721391178) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040562678857908) (lf 9224263827654508593166) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966579343) (lf 7379517368183718068248) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 9372081013107238862932) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066955) (lf 1071938082556772360) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732084797) (lf 9076680871163843870740) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550791307) (lf 8855419025868775440412) (lf 12550791307) (lf 12550791307)) (node (lf 128106595147973) (lf 747686058225090572) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105567) (lf 945866977925742600) (lf 2105567) (lf 2105567)) (node (lf 3424537) (lf 9224443978236673507354) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 13020250244) (lf 3293467) (lf 7453232293481722200100) (lf 13020250244)) (node (lf 128654538801290) (lf 9372062967922403770396) (lf 128654538801290) (lf 128654538801290)) (node (lf 8560262142083443769540) (lf 1044923633632083980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1810593) (lf 1107996566926999560) (lf 1810593) (lf 1810593))) (node (node (lf 2080514063) (lf 3195219) (lf 8781559997477323096102) (lf 2080514063)) (node (lf 31339638579237) (lf 9298239969427482083368) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 11007172644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 81373390077966) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253401) (lf 3539327) (lf 137452107808836) (lf 1253401)) (node (lf 9150418326558640242840) (lf 8043708259921224646714) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9003002017000365523092) (lf 1157555960211685458) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 9002920913168100835342) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270361) (lf 7600959361861928157208) (lf 270361) (lf 270361)) (node (lf 499769) (lf 9298239994716249522262) (lf 499769) (lf 499769)) (node (lf 138003676356763) (lf 747682203089190920) (lf 138003676356763) (lf 138003676356763)) (node (lf 14020102025498824769596) (lf 9002902902068126203924) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 2751602697) (lf 3424553) (lf 8781532974780047196196) (lf 2751602697)) (node (lf 91277957943850287122137102) (lf 7527109338470707314718) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813212455051) (lf 1157533965415399438) (lf 113813212455051) (lf 113813212455051)) (node (lf 15638241477) (lf 16778215432) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854093) (lf 3162467) (lf 135251071254566) (lf 26939175854093)) (node (lf 101716973625493) (lf 8043618181331607306286) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 1098969579348983846) (lf 14027432137) (lf 14027432137)) (node (lf 62129856913457) (lf 6125057700878335901710) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 102815008792731) (lf 5829873768000938803216) (lf 135253218738246) (lf 102815008792731)) (node (lf 12550824091) (lf 9150503904843137646664) (lf 12550824091) (lf 12550824091)) (node (lf 135804116164807) (lf 17249026170) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050661371592886) (lf 135249460641806) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 99517145063557) (lf 7600770212876601507868) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105521) (lf 88520619204628) (lf 2105521) (lf 2105521)) (node (lf 8389369933) (lf 945846087204503560) (lf 8389369933) (lf 8389369933)) (node (lf 140204578824383) (lf 9224480003735157653524) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13624270987) (lf 3391803) (lf 9002956954059747770404) (lf 13624270987)) (node (lf 3288719405) (lf 8043735266125826129950) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 801729254290505748) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 6567734521552385032204) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29139004497941) (lf 3482023) (lf 8560181060790966075442) (lf 29139004497941)) (node (lf 11437512784544570728498) (lf 8043618184630142189620) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1089988771796639938) (lf 891820489163980868) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16846315699) (lf 91268994875406) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127537679366701088780) (lf 7527172381168909221904) (lf 9224444009022999085138) (lf 85837127537679366701088780)) (node (lf 12685107373) (lf 8043735291414593568844) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 1071933684510195720) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979483) (lf 7453223277486374420500) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12215189671) (lf 6862972507520915324956) (lf 12215189671) (lf 12215189671)) (node (lf 117111478853765) (lf 141298384551944) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087583) (lf 1125991174495322120) (lf 6376087583) (lf 6376087583)) (node (lf 3252619) (lf 7748434236359582302234) (lf 3252619) (lf 3252619)))) (node (node (node (lf 86321394720901) (lf 3211591) (lf 8560172046994641551398) (lf 86321394720901)) (node (lf 16174686353) (lf 7600959370658021179432) (lf 16174686353) (lf 16174686353)) (node (lf 61028197556239) (lf 738678859909857306) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943819) (lf 108861046964236) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 3506553) (lf 9076870038840868192306) (lf 117110136348821)) (node (lf 8120639543) (lf 9371873831031705026614) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 1098987171535028294) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641205941) (lf 107761669537806) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 52228882915343) (lf 5829873772398985314328) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 9150666037728258162766) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195803) (lf 1107963581577674760) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578660539) (lf 9224119715764967358484) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8560118009301034123428) (lf 9297996768450533867548) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 113263121064130) (lf 134151224066056) (lf 113263121064130) (lf 113263121064130)) (node (lf 778333) (lf 1098986069003108360) (lf 778333) (lf 778333)) (node (lf 3440913) (lf 9224263834251578359834) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 11074183301) (lf 3440925) (lf 9002758795676143108132) (lf 11074183301)) (node (lf 1351112876781576204) (lf 8043537107742221467678) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1044953874766045382) (lf 1157560353560641548) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2105553) (lf 1071972167417741320) (lf 2105553) (lf 2105553))) (node (node (lf 9961593105864873607183) (lf 3342675) (lf 8560235097389424853030) (lf 9961593105864873607183)) (node (lf 64324987412501) (lf 9371765739143089799212) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092016033906830) (lf 1157522971909570598) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735727) (lf 6051225688587089690638) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416393365) (lf 878304192522305566) (lf 8781560015069509140550) (lf 12416393365)) (node (lf 67623924949019) (lf 8043744288718243676218) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426915254343) (lf 17248878696) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086666477617206) (lf 115458251046926) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 1319065) (lf 9298059816646293913624) (lf 1319065) (lf 1319065)) (node (lf 1564857) (lf 9372081014206750490710) (lf 1564857) (lf 1564857)) (node (lf 138003407790235) (lf 945840589646282760) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345000124) (lf 111060607123476) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4899282953) (lf 3391789) (lf 7453376408669798318116) (lf 4899282953)) (node (lf 97318524477583) (lf 8043618172535514284062) (lf 97318524477583) (lf 97318524477583)) (node (lf 8043708269824413548682) (lf 1157552657113350158) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15369543845) (lf 1108019656671526920) (lf 15369543845) (lf 15369543845))) (node (node (lf 82208726765350394861289480) (lf 3309923) (lf 9224443984833743274022) (lf 82208726765350394861289480)) (node (lf 134702859460773) (lf 9371864819434403758126) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027399313) (lf 1125991177113255974) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011731804336) (lf 7453223274187839537166) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 102815008776331) (lf 8043483056850111528976) (lf 8781596046065551425610) (lf 102815008776331)) (node (lf 9224227824150620029082) (lf 9371873840927309676616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967038151) (lf 1126035157578367094) (lf 14967038151) (lf 14967038151)) (node (lf 113643749955258445950812216) (lf 9224443971639603740686) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 125905692565637) (lf 8855148809891132719132) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 76968028635144) (lf 1630403) (lf 1630403)) (node (lf 14832853197) (lf 1107975676205760520) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099197104318) (lf 7453223280784909303834) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1155085) (lf 3408193) (lf 137449960325156) (lf 1155085)) (node (lf 7583703085) (lf 9298140884738121613342) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849485) (lf 1157533965818052628) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835670185) (lf 6125057699778824273932) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1243022086335823893) (lf 3277173) (lf 9224263847445717893170) (lf 1243022086335823893)) (node (lf 135802102669479) (lf 9371900851529957670964) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972369477) (lf 1157552660737228868) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867093) (lf 7231925395697705566222) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86322065875085) (lf 9298059812248247402512) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 9372062994310682837068) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 666610811518697480) (lf 14564368585) (lf 14564368585)) (node (lf 69827243499579) (lf 9076536755975767752724) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 57727112241189) (lf 6862999529118679597084) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 141300398063624) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6375989279) (lf 945853783786012680) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 9076599809669085937690) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552868493) (lf 3162443) (lf 9076680881059448520742) (lf 112711552868493)) (node (lf 168229171789875) (lf 9371846801737359360040) (lf 168229171789875) (lf 168229171789875)) (node (lf 131405666967751) (lf 1157536165243994138) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925323) (lf 115458116829196) (lf 1925323) (lf 1925323))) (node (node (lf 954862087519273109) (lf 3244411) (lf 9002902928456405270596) (lf 954862087519273109)) (node (lf 8120639529) (lf 9371909859828724056118) (lf 8120639529) (lf 8120639529)) (node (lf 117112149942421) (lf 1157562556476244038) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 9224254820455253835790) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572614550798350) (lf 6862900447727854010392) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 9372081009808703979598) (lf 12819325087) (lf 12819325087)) (node (lf 67626072629275) (lf 801722100888010760) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372081034555501134010) (lf 7748434233061047418900) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1044936280432255140) (lf 8043681221830785957916) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 57729259987013) (lf 137449758998536) (lf 57729259987013) (lf 57729259987013)) (node (lf 729169) (lf 945864778902454280) (lf 729169) (lf 729169)) (node (lf 3178773) (lf 115459056353306) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 122889) (lf 3408159) (lf 7453286336677250744356) (lf 122889)) (node (lf 12684992677) (lf 8043564129339985739806) (lf 12684992677) (lf 12684992677)) (node (lf 58829979623499) (lf 1157509776159227918) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925349) (lf 15570108424) (lf 1925349) (lf 1925349))) (node (node (lf 113811198828687) (lf 3318163) (lf 9076743931454231822374) (lf 113811198828687)) (node (lf 101716973740181) (lf 8043735273822407524396) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448785) (lf 1157536166049300518) (lf 5436448785) (lf 5436448785)) (node (lf 140203773255855) (lf 7305604285601620901902) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1269787) (lf 1144026468625399884) (lf 8560235114981610897478) (lf 1269787)) (node (lf 138001394393267) (lf 8855419042361449857082) (lf 138001394393267) (lf 138001394393267)) (node (lf 12617996333166656897094) (lf 1157562558757945448) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204444672183) (lf 9224317870850037137422) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1315079681447624741) (lf 9372080980121890029592) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548473) (lf 9372063002007264231514) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029609626) (lf 1098962979258581000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243663455) (lf 115458653700116) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 40134926082057) (lf 3162419) (lf 9224263839749136498724) (lf 40134926082057)) (node (lf 16040452263) (lf 9371783745845017919518) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 1098966829294845966) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 7748272099076415275020) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907429036952849055752) (lf 3342697) (lf 7453367409167124955186) (lf 82209907429036952849055752)) (node (lf 9002857885867424759956) (lf 9298086850338686091310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 50033618231379) (lf 1157536166854606898) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 9076536752677232869390) (lf 16577896691) (lf 16577896691))) (node (node (lf 981871590655615114) (lf 8043492064049366286352) (lf 137452510462026) (lf 981871590655615114)) (node (lf 8389107771) (lf 9371909869724328706120) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 738667307118723080) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554777) (lf 7748326146669990330388) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1026919682362613892) (lf 7379454319987958022172) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 46734412161093) (lf 88520215609352) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 891803990382395400) (lf 16980353237) (lf 16980353237)) (node (lf 1056893) (lf 9076536759274302636058) (lf 1056893) (lf 1056893)))) (node (node (node (lf 42334217805837) (lf 3522881) (lf 7305712385186817523750) (lf 42334217805837)) (node (lf 11879702697) (lf 9150368779262130241576) (lf 11879702697) (lf 11879702697)) (node (lf 936861435992506508) (lf 1044923634168954900) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1117020815994978472) (lf 91268860657676) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 86321931657349) (lf 3252619) (lf 9076707909254282559538) (lf 86321931657349)) (node (lf 12282388647) (lf 9372026952319524274228) (lf 12282388647) (lf 12282388647)) (node (lf 46734814781461) (lf 1157559257807093828) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675407239156768820) (lf 97866064740366) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 121508719730837) (lf 9371864802941729341456) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298010295745849426076) (lf 8855401038958056620110) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564270233) (lf 882783596853706760) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140467) (lf 7305658332095684329492) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 97318121824421) (lf 9371765730346996776988) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 115459526115336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587355) (lf 1107983372787269640) (lf 17114587355) (lf 17114587355)) (node (lf 3358983) (lf 107762474844186) (lf 3358983) (lf 3358983)))) (node (node (node (lf 112711552966797) (lf 3293515) (lf 8560181054193896308774) (lf 112711552966797)) (node (lf 133603213615283) (lf 8855364989270316662824) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532717255) (lf 17248239642) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856929839) (lf 130851279847436) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429708441) (lf 3416479) (lf 8781560013969997512772) (lf 14429708441)) (node (lf 12416639129) (lf 9372062982216054931510) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771093) (lf 1157552661139882058) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040563618382004) (lf 108861181181966) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14966579355) (lf 7379472332187444281368) (lf 14966579355) (lf 14966579355)) (node (lf 17114325175) (lf 9150666041026793046100) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139083) (lf 945837291111350280) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372076526007534436538) (lf 7305793440084505690132) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 12550774923) (lf 8043708243428550230044) (lf 12550774923) (lf 12550774923)) (node (lf 99135754527527676485861384) (lf 1157506477490077708) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827037) (lf 1098987168514752520) (lf 1827037) (lf 1827037)) (node (lf 3326229) (lf 134150754304026) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 581647) (lf 3309861) (lf 8781451909986754379812) (lf 581647)) (node (lf 103915460010125) (lf 6863008537417445982238) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486246157188956235) (lf 801729253887852558) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1925315) (lf 1126027458379579400) (lf 1925315) (lf 1925315))) (node (node (lf 927837191354318991) (lf 3473761) (lf 9076843010646034153510) (lf 927837191354318991)) (node (lf 134702859460787) (lf 9372026947921477763116) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027448525) (lf 11141390374) (lf 14027448525) (lf 14027448525)) (node (lf 1144046262788145326) (lf 8781343811501069385742) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 50031738740763) (lf 1144046259834699888) (lf 127556637229126) (lf 50031738740763)) (node (lf 12819325107) (lf 9150666026733141884986) (lf 12819325107) (lf 12819325107)) (node (lf 135804250415303) (lf 17248977012) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 9076842997451894620174) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 160532187676709) (lf 6641539521041959993372) (lf 160532187676709) (lf 160532187676709)) (node (lf 1515697) (lf 9372081028500401651824) (lf 1515697) (lf 1515697)) (node (lf 8389369947) (lf 801730896981164040) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186634616894) (lf 134150351650836) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1155211) (lf 3326259) (lf 9076707901557701165092) (lf 1155211)) (node (lf 105015105872015) (lf 9371864810638310735902) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052440094493458500) (lf 1157562552718147598) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1621357445551554600) (lf 9224011624975863758860) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7674638256168252850316) (lf 3285391) (lf 9002893911361545863218) (lf 7674638256168252850316)) (node (lf 34638307680295) (lf 9372026949020989390894) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410953392339) (lf 17248436274) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846348531) (lf 7305658328797149446158) (lf 16846348531) (lf 16846348531))) (node (node (lf 1286173) (lf 7379508356586416799760) (lf 9224480033421971603530) (lf 1286173)) (node (lf 4094009373) (lf 9298239987019668127816) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 909804095508938760) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302006923448) (lf 9076491719979493965844) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1324087980348211239) (lf 7379472334386467536924) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 178126521466949) (lf 88521021014024) (lf 178126521466949) (lf 178126521466949)) (node (lf 9298154428528259072156) (lf 11140382728) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2105597) (lf 8560036932408750424090) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112709673787531) (lf 3227973) (lf 9002812839971183280166) (lf 112709673787531)) (node (lf 11879686289) (lf 8043618178033072422952) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 1157555956050935828) (lf 1695823) (lf 1695823)) (node (lf 8255299691) (lf 7748434228663000907788) (lf 8255299691) (lf 8255299691))) (node (node (lf 117108257235077) (lf 3408249) (lf 9076743938051301589042) (lf 117108257235077)) (node (lf 135802505322663) (lf 9371846809433940754486) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400518164) (lf 1157552660871446598) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576181) (lf 7305793436785970806798) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8117414157133615939724) (lf 9371927853336512643088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341883) (lf 8855419053356566134862) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978075) (lf 1044913185854963720) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578857179) (lf 91269397528596) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 128105521160359) (lf 7896044218846057807900) (lf 128105521160359) (lf 128105521160359)) (node (lf 5839118407) (lf 1318920) (lf 5839118407) (lf 5839118407)) (node (lf 14967038111) (lf 945863679390810120) (lf 14967038111) (lf 14967038111)) (node (lf 3326221) (lf 8560181047596826542106) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7527046286980976582794) (lf 3490125) (lf 9224263840848648126502) (lf 7527046286980976582794)) (node (lf 133053122248883) (lf 9371909852132142661672) (lf 133053122248883) (lf 133053122248883)) (node (lf 131406606491847) (lf 1157562553523453978) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438324303) (lf 6567707501054132387854) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14362591384) (lf 3539325) (lf 9224317900536851087428) (lf 14362591384)) (node (lf 16711622837) (lf 9150485882748046737466) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406084) (lf 1157562556744679498) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 7748542316153569624078) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104910) (lf 9371765728147973521432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516157) (lf 9150566962934502342742) (lf 516157) (lf 516157)) (node (lf 138003676356819) (lf 1098959680723648520) (lf 138003676356819) (lf 138003676356819)) (node (lf 14020102025499227619420) (lf 9224254823753788719124) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15772115119) (lf 9150566931048665137180) (lf 15772115119) (lf 15772115119)) (node (lf 128107132035271) (lf 1157516373094875148) (lf 128107132035271) (lf 128107132035271)) (node (lf 1826977) (lf 1044946171204288520) (lf 1826977) (lf 1826977)) (node (lf 3473689) (lf 9224480007033692536858) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p34867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af46828cbf09ae09b462e883705621f14644881b0339275e3e087bf07460e7431586fd0de60f5c35e801100260aca4a0c60f0c16288c207863313ae0f1c1da87bd0f862bd42128ae1092a1efc57c85a712261ecc1d483a715de013c222887b0f9a2304356825312824a368b680c09447275c1e38aef14464a3a577c7bd084a2b8430783a9074e030c946894093af1ef42128ae10c1e0ea41d38aef252a030c605894100a64a3407289d6a52b2bbc305860f0812288c94c4aef8c16183c204860507520e8c08a8ae78a02296e294810094471ef430783a9074e00f401d9247018230cc511894101162b9c1f18104884b1ef448987c30f82183c3058605084a296c1e0845308ba104402086530c4a4a5c2844a5b8f7e1ef457c87c115ee2ba436787c315ea109452d8637086e343c68f862515dd10963de89130f821efc307860b0c0a0ea41d383a3073a4a5468f84250c6610440f783c107860f1457486fd0562317408a897f0192275c0b08063000d109694a8d1f086e183c3028d0f0c8e2bbc1e0842508b92bbe1f687bd0f821efc30585fd0dfa1bcc14286b70d761af46918d05197e09b441b87c510b60eec66983fd19c614d42898aee884b343c32392951a3e1ef4489860f0c1618141e0923f08a6010494c85010d76188c2129254a5331ef448992978012001a94ac7bd0f822bdc3df8af91226183c30586050d9a1b3c57483c10a12114c22e929380124a460208006a51f1ef44898006a51b1ef4489860507520e74605805313ae4986930815ea517057c944c04b000d4a1e0328006a50b15bc67952838ff60422940c0c3128149fe129849d0d5949f61a185ab0e661e1c46f927b91ee23d293cc0e1022949de30783a9074e01bc061521b89ba486c46f5273a4e60efa93ac7c10f86194a8e7c615239e229a939c8651042067a8fec02123f949c640f926f912e218a936c6bb0c45200e3ea880298c7318c3968c58a4d704743a68c7ea4d316ac0a652678776499630a885b24c723ac45347d390261f4c47e8786a4c30124003525f8d8e0cac141525d99de118469651798c5a1af48bc525b808604f292cc173026d45d621e9174a4af183c305800d082149562949248a4a7010c00352518522067a927c7bd0bc2184a926c36f025e05fa925c5a10b824872924c3af07d548fe253923ea43b48740a65247872a17f40bf49018bea1e7c4808898a48b48c42c952438c5206da920c6b90c4548fe1e08408a47b00f4003523b875a12842ea92372452184c211854f07ad1ad63e184ad0d6948e63e186b4a46f16b42d783d6a46b19a434d5233909e0e2a914c4a12452184a918c4c5098e1b142cb522f875a0f5290bd217071548b60d081eea4571adc391522987f6121a913c3af000d48963108006a44700f403c52218faa229290fc7cf11c148762fa880d11ee226a90dc8f7112122863e988a10be921fe2d38211088a20cc451887ea43320c446388faa42f2134480c90312014856824856b2081484e2aa873ea4232224402c8d71009483e31383d486430c8416986c705052fee327874097f32fec5fc83aaa41b19ac229520b829a0a4c407920991c6210a903c6bf0c4548163368622a40706841a682b4a4030d3412e83aaa3ff0f0420851fd988631141d551fb854e07640db51f98d8e188a8fbc873111147d640388f3912e23ca8f9c6690c4547c61d8866f086947be3368329041547b6332862287cb0ebc1f247a38f6a1e8a8f5c7b70b560e2c0a6884f23d323dc40651e78f761aac1c588c5118e214a8f2c8f71181478e44491e191ae23ba8efc62d0c4547763618622a3b7240c44a4881920622028ecc2b1037122a6454861496d31f0c3df87bd16de19ec5b451d7874e0e74009800d0441298e30783a9074e01bc05f4a618f861f045318a5d0c6a29828aec6c122b921a644b8868904b117c8b447cb8f9620928eac5290209474e007800690e7235c43951a9a35232fa8e8c4d5236120863e58820a39f1f1440d819ea39b13548e5c4bb23930efc8e3d1611109471600880068fdf23ac3f751c3828204828e0c0e9000d46fe28584bca37b144c8d351bb8da21b3c8dcc26f234a12ea8dbc897111946d61da84d509fe2dea8d9c055181546be8d78614a363185425d91af915a46b645f888aa3570ff432851a98586348a8d3c4bd04e2469644688971079468e00e8c32a3430b0c8bfc61522fe09c28cfc0cb18c1467600780f2a337182c302800f002614228ccc00703ee06e28cbc14101a9465600e8021184d464e1618270a32322b430a518f851a461c0cf8837231b23ac40d518ba30e46268bf8614a30f0a341375185802213bc0795183a2a621ca8c0c28f0c2a09bc8bfc8ad107722fc41d517d886e45ba8bdc70516d945e63e087bf05461bd28b4d169084145de30a8461115e45c42105175883e45ce8b183baa2e3225c43b516fa2d2107a8b6c00d22b145ae3e2885b0779295e3e187c10f7a2a2c542867b14ad45a63e38872a2cf00645f05165883e0efc8b1c86f22c323ac42d515f8f821ef42938720a2bb1f043de915b8a561c8202dc14100b5456601d8006a2af22a4433c8ed10cd2ade63c8cfb0ad6341a3e3c7c7115722ac30a4aa58f821efc5528ab50da22ada8aac5290995454e46b88aa904723b441151518f861ef411b869aa29f183c30583e3080d) (ReplayFast.packedGroup 6 0x1f043df87bd17421c145c74b498f821efc37a80e70de52ca63df87bd0c1e0ea41d3839d018608844b291b315412c0e1f88cde95931f0c3e086590f7a2e744ca8a89168218ec557c03717b92a563e187c10c1e182c538c4090ca127d627e89d693270cbc10549578da2467a48bc2e10e4d218e31286528f9349c40ce46fd80da1f243de8917253101b63e4806d0f7a245c30283a9074e0e741108a9510c6255c37e926113e9218e3de83a70f92245c30783a9017e20be02280068f931f245f047d58faa1fb23e4c82f0c6601b43e087bd169e1efc5a887b30c160ea41d1839d18f6002408a89930a8a0bc43e4895700ce27d462e927d018e1b3415c8ac88f931f043de8b4f07520e8c3058c7b001204544c982f10a8a061c006804f105e2d2453886330f7e2d443e18b4d04a612740198b290c8e1f2454a807113ea0d0c4318ac9105a1b440638c6090c70e74036882f0c661ef448b87c1169e1ecc1d182b305721b3435e87330c4623840fa81f90f9e2abc581885106b60e2a3e4c7b30fca1ab466988c307761f3c43188e10f921ccc40f86d1033931ee1d183a700da1ef45a48a7103ca0004307860507520e7411080c3152a255c6058051014a27d4619815f046a080c0938098969301b43de860f0c160ea41d383a3073a2d2411080c3152a255c0188c891816264c0ca8051022a2b2407189f496931f043de8b4f05de072c417863300da1efc5a887c30f66182c1d483a3073a002408a89930ca61514018862512ae0ae40338ac913ea1b4493e4af7839a327256fc03117b928fe1d383a303dd20be03687bd0f822d3c3e18b4d074e0e8c687863703de29c2036c7bd0f822d3c3e18b4d15ee002c0368a710c6e20bc0da86291a1d21061f091570c2920be3e087bd169e1f0c5a6806d14e218dc68787c1105e06b43e1806d0ca520be3e087bd169e1f0c5a6806d14e218dc57b800b0f7e2d4456481b70da218b43148d12905b1f043df860b0c0a1bd432d86bb0a011f96127834104221ab48f2882e80db2bdc00587bd122e1f045a787bf16a218141d4839d00da1b443678ac9169206842f380e72505179e30783a9074e020c040803b018101b657b800b009e064c3e087bd169e1efc5a8860f0c160ea41d383a30fca255c060803b00da27d404085ab0686068456482eb02d6031456f416b830a482a036c60f074e0ea4060808515ee002c02781930f7a1efc5a887c3169a1ecc302839d00da2a5412783411756347c108862d105a20c40dc87d90fa20ac440a88fb02ba1e1c08b85e702d605cc51f47e595ee002c30283a9073a028c3f281a1010601f401e8d1f056205723f2c7c30f7a2d3424e825303122bdc02781930f822d3c3df8b510f66182c1d483a315920cf417592811326045406282931082210c3e687cf0fca213c40780b3071631ec93489f498f702143e087bf0f7a0ea40a780db248e196c51f816518f54a063de8af70016245c30283a9073a4a0406280c713ea4a0e91e815ca5031f043de8b4f0a8a0bac3df8b51067a06240c9829310821f349414af78f821ef45a787c3169a182c30283a907460e7457b863714e24a0494781a303420694564929502c227d408a89932537031c62e52958f821ef45a787c3169a18d459489170c66183c305841107ae13f468f51518cd24542947d2810f7a460c4ab860507520e7454a8c0b1a3e014431689f502c20ac400781b8a5031ef43e08b4f0f862d3457b863714e2460c4ab87bf16a218141d4839d0da21b3c5648b490342069c54a86fd13ea039c0b051838c1e0ea41d380c295ef1f043de8b4f0f7e2d4430283a9073a2bdc5649281251e460c4fa81611a3e039c3678b48a51f343c3149274a503343c3de8af7159218a43e087c30c0a0ea41ce82b102c227d432991838f7a2bdc564860f07520e9c0d081a7152a030c37e895697a718a43e187c103b6194a57bcd0f0c521f043de8b4f0f7e2d443e183a3072a0a143688d1f22f21bd465f86b70ca6348c0ed8af599420b8c577c2c308492ba693283be914f229c30a4adf818e04544c94ac58c2a460c20e4a8f877649c40cd497f901a23dc3fd49418fa22312489c3a7073a00fc11046fd827e0834028808318151bde5e98bcf07de2f7232dc6fd0c321bda2a0c00b000d12661d383a303d910963e187c10f7a1ecc305860515ea2bdc2128adf0932150431a8ae912822bbc4bf818705e2196c547824f0d5a230c3e787fd10d6244c086929507ed244e489804f0f7a2bbc4bf842515be183c1d483a700664a02489c7bd0f862bd42128adf09321f0457b86350f7e2be432d8a8f0f66093c35688c30f9e1ff446087cd105e250468f86d1158a0d04577897f05e2061c2a083a3073a08440c982b9018a042232dc7bd12822ba43e18af50f822bdc2128adf0c6a1efc57c8913074e0e8c1ce928f0da22b14687865b057208840749299807e001a32dc7c30f8206b40d0865aa52b0ed493cc0c50a112bbe4a08ae90f7a1f0457b87bf15f2182c1d483a31a3e1b4493c8ac492831f0c3e0842512822bba574c7bf0f7a2be43e08af715d21b3c947c42515de288c68f4aef8f7a1f0c57a842515be1f0457b8ae18c6a343a511c7c30f8225063128650884b1ef43e08af70f861efc57c89130c1e182c212894115d21b3c68f89d70822334c31286530dfa1bcc0e582850d76)) (q (ReplayFast.packedGroup 6 0x3743978705084a03d4529800706ca0d7455f81fd164105263e187bd0c160ea41d1838904a209345448a9f022a1ef43e087c3173a1ecc95681490e650bae3de87c3014e2b5c46f884f0f7e2e7c1a18185048e1f045ce87b30c1e0ea41d380f701f2294c21282e706c20e2c05592ad01c2030c5bc89610a7a0944126873315122a7c0a4c633245902ae30583a907460452053c84f102e1fec3df87bd0f862e7c1a18185048e1f045ce87b30c1e0ea41d382eb18c626540a485e90a722e2407b80f914a610941b0838b02e2021405f8961014e02aa0b5c4fd084d029e3e187bd0706029c0b880f714a502ae3de87c30f822e740a48539171217a43fd8c63132a0bac42788170f7e2e7c1a18185048e1ecc07b80f914a610941b0838b02e202ac5da41498f7a1f0c3e08b9d0ff6318c4ca860b07520e8c0a480c5022905263de87c10f862e7417587bf173e1b443d988df0e661fec63189951136182c1d483a3022a05240b54427884e001a0a4c6330f7a1f043e18b9d05d61efc5cf86d1050a0d0c2d58185027e091c48f87b30c1e18142fe83a9074e0e8c061896100a601b49158b4114de126c0f785f50326003c8ce80070526109c42184ef0f9e203c47c81490f06045c2b38b94a457183c305841100220f04079416b8c661ef43e087c3173a0bac3df8b9f0da20d0c2d58247074e0e8c0b58193176a07bc0e98a8898c70bac0c28545018e042252dcc6318c1255e3e087bd05b21b0c3914829918e20a2123c2472551218e3e087bd245521463e087bf09da1aec37947d991c61ff2123c7bd0f864aac4ca83a707460e740058009001a255c43181ef0c4a20b415987bd0f821f0c5ce92ab132a002c004800d12ae1b3417885450f660e9c1d1886303de18cc39988e10f9e214446e87d9108a18944168a5b14a64ae40dd8269048e10941b082c492af1efc3de87c3173e1f045ce860b0c0a0e8c1ce895694b71f0c3de891f1446001c0048a230f7a1f0c48f8007001a002c95589950f7e2e7c3e08b9d0c1618141d1839d12ae4af495186bd22f21b343de87c10f862e74955899505e215143df87b30c1618141d383a3001a218c0f786330c4a1ccc3798a9511c214043e7885114b6091e95c87bd0f821f0c5ce92ab132a0bc40c387bf173e1ecc13981c116422afc19b835b07160924123896100d22a7a431d2ab0f861f04564886324ad4af695186bd22f2288c95587c30f7a247c3e087bf074e0e8c37a8625257a001a951ca2325561f0c3de87bf173e247c3e08b9d074e0e8c1ce80070016002400682b315ae1b44951882d0c4a4af692b81ef15914a8e6468c610516330a674d2a319d14aee428838a94470ea401d8a22a5731f0c3de891f25724a625cac7430b2a2e5295cc7bd0f864aac4ca87bf173e1f045ce860b0c0a0e9c1d1839d0016002400681e51592495c329862512af142415c8b7912ae2b5a95bc6270ca148d63e187bd24694ad60c3810d016e4ace3fe88e30fcd4ac65bc80e715ad4abe3148650a55b1efc3de87c3173e1f045ce86cf0da22de40708ad6a55710a4954c7c30f7a247c94c4b6b92062112214c60b07520e8c0048114884f1f0c3de860f0c0a0ea41d3839d08aa10a4023804b084e2e5405f815f248e2dac4b08a0514a6022c08d8c16a54f239c952c8a310014a8e5f483f119ad4a86023800698f718e463d520b85c21c8a664c34302991bde37b8cc894df1f0c3de8a6f0c6a482a537c7c30f7a29bc5a0522d874e0e8c9164adf8c6e2b7a94fd28f11314a2e30283a9073a4a2c076529d8ffa238c44e52958fa21fa2947c90310294a060988006a4fb01340034cc99992333c1f98bcea4e31efc3de8b7d0c1e182c66983b708122d123e2c01107ad01863e28060a4d314a426352619072235647688d4a34b0c3c8bf51578f821efc3de86b70e421c8c37a850b05760a145a4c4b9234a09b242dc7c10f7a216a581c62d0de9288e01e92469227244c00349f58f821ef41d1839505c61adc42dc5330e410f761ee83bc8f8b0eb44fa406180c203a466986f70c16183c20480e90f821efc1d383a322ae07bc158862d0cb61bd427886b70f891bde37b83f516051f162fe860b0a6a1ef459b819799c634142898d2281d3182c30784091445018603086250f861f04329865107da0ebc9308cd3074e072c31286fd0f821efc3de860f07521f1437a86f316920a1415884cd01d2001c48985e701863224605819700ae015449847c58396187435c885b050a0ac41d3839d1a4e32240ce881b0f8a20dc1378309061e31dc024800704120024110485b8d761ae430e87c10f7e196c2668d051a4e0ef442d87c5110a12ec2ad856d0ad231dc67c804b0865498665f87c10f7e1af415286f4832f065c93883bc95eb32fc69183a3072a2bd28cfc0c312c10186307860b082201848cf91578c1e182c20887c30f821ef48ab8d0f173a2d04905c63b1511479631681b6a33f0e9c1d183af03de07b4158800f0c5a06e400383e901f207cc0e44061875e18141d483a707460e748cf81ef0562003c31681b9000e03ac030804902bd467e307860b0822455c5644aaf951a18d455751578c1e182c20887c10f7a343c6698be107ea2d0c537c63714dd03663e087bf01b6036432d4c7b806a2f725a7c7bf0f7a1f045d087c3173e183c3058411168a18d40198bdc969b) (ReplayFast.packedGroup 6 0x3744cb88f524ee259206ec0dd000d23d63df87bd1242001c00880e9169d20c635b88158c4a188a3f4c06100ca00243e647d18312022c2e780b30fc61fa448188c7102a20440b7837f02891f363df87bd0423248400341fb80da1efc3de860f0c160e9c1d181ef081e2a340b5cc7b1689017e03080ab0012013c1d780d911f20104031805f02d608440fd824f8c5a4762108c0610f861f0430786050c4a19441fe845283f7343c3df87bd0f822e8403683a7074618dc0f78a8c82d71b3403687c10f7a1ecc1d383a302d6281c4e18931049e0d040fd88f511f61f343e888c1106249fc10886330c6e064c0f789ba82d7031436687b3030a0d0c0b548f9875e4a5c05547d3846a02820b5c5ab0fa6332206cc03d252d02ae1d780ab01b201848e2887e81b305ac05583af0f7a183c30283a9074e0e740b088f90dfa302c06180d8923f14a407f48f990fe22463e087bf07460e7444880070792004c159865a912318ac3e087bf0d7a1bcc1e4800690ff183c302845c90a318ac42844458d6e455c26686f282d702ac1d783a7073a11140b5484f830e0bc42a28109254e1cca421c8fd1027228c409480d8d6e188a0b5c7cf01560ebc0b580070356004c41644df8c1e181426f86228ff718ac3114247848e280c4f4811f1369091e1238a3702362c723e7c3a7073a18b4110453d8f7e1ef435c866d0edd137e315845c884f0ebc31142eb87821172073c3af0d764552055c0450092039c026860f074e0ea405f8605073a057c3de84590dfa01841758c0b015624c2175cc771816050462e41fb8f7e1ef450487b30c0a17f43c387810b3e1d0c2cb8a0281cf0e9c1ce80e703f60882123c11d023229420fdd17913ea218c57a40e7809a17f430781f3246a122c0fb81fb0c0a0e741d4804902be0ebc0e483eb038a0aec28582470c56214431185930d721af407382eb18f234b46608ab71a0e0c3c8d342eb80da1ef433e8c771a4e33e42b78b64848f183c302845500c205ac0d281a1105905ae1d3839d0441039e3de89cd0f7e1ef45608abb24d62aaa06cc0ab1262015c49e40ab80a601544e1406d884e091c03680ab181901b617582470f7a1f0c0368a05073a18141d481610f7e247c3e084df01b205ac32d40d98f7a1f0c0368a05073a091c30283a902c2137c06c82eb123e183c073928b08b1137e3e087bf01c6039432d40ab85d61ef43e1860f074e0ea412380c312c2109c302839d00da28140b08be9014a30e4055849780221172055c7bd0f860ea41238605073a01b4502815f008602aa175c7bd0f86183c1d383a9048e030c4b084270c0a0e740368a0502be058448f806117d230340528c3905d6010c5448031132a035c0034427873a091c30283a90f7a1f0c0368a0502c21efc5cf87c1173a1b3c36892b085d71ef43e1860f074e0ea412380c312c2109c1ce860500da28140b080610f7e2e7c3e08b9d05d62b5c3688be9181a029461c8605048e0e741d487bd0f8601b4502815f0086058448f83a7088b474c11044278dfa091c3e187bd23662a7a175c3a7073a068411042e7811630ca0a4c273065d02ae48f8006814f12fc280406d85ce029c3e6880d048e1f0c3de860f0c0a117403680ab02922de41e08b4080db1ef43e18247073a0e9c0368221153e183c1d48051233d0b9e03682470f861ef41d3839d0dfa088454f8057181502b60308500815318bc1ea406d814e1f3440687bf0f7a1f0c5cf85ab030a091c3e08b9d0c1e0ea41d380c312c202ac5bc82eb0d9a1b4456b82e71992014454f81a100da2d0456480e1015901b612387bd0f86183c1d383a9018625843df8b9f0b56061405387cd101a0bac36682e71992014c03680ab16f2182c05491fe85cf1f0c3de80ab16f2183c1d383a9048e030c4b0887b101a1efc5cf85ab0c16181406282e70a120ed41e086fd00a6125c22242eb8f861ef405387cd11ea1efc5cf83430b561ecc3c342e78f7a1f0c1d483a30c16031408a8995018e2b5c30783a7048e030c4b08b41159205240d08051153d02b63de87c30c1e0e9c1d482470186258430583a3022a2ef4019899481571ef43e1860f074e0ea412380c312c2224440687bf173e16ac0c287c1173a1814367853d015a332426f8053076a02aa056c7c30f7a182c1d483a3018a032405641498f7a1f0c30783a70752091c06189610f7e2e7c1a185ab030a182c1d1814d176a031401980ad822a2652054cbd30f7a1f0c30783a70752091c061896101520f0437e805322ce2ffa054cbd30f7a1f0c30783a70752091c0618961014e1f3440687bf173e0d0c2d5860b0c0a102405480530157117403640a9830a182c30283a90746053406281150a021424294917913ea0402053c7bf0f7a1f0c5cf8343030a091c3e08b9d0f66183c305860507520e9c3fd88df014e2b5c05489950a8a0bc40858109018a03240618b7912c200c40198a89168202b40c981a1153e01440a48411015614220a4c24d076a0f0437e849710fd02b63d983a707460e7415c81ef01571b3431987328153091c3de87c30c1e0ea41d3919f0f7a1f043e18b9d05d62e2429c889b102e1efc5cf85ab030a091c3d980ab07020b9c21280f514a6172c2fa8171015a02a45da40ab91be1ef43e180a715ae1f045ce82eb171214e40a4884f0f7e2e7c1a18185123e1ecc1c580ab255a))) (q (q (ReplayFast.packedGroup 6 0xea41d1860b022a265c02e806d0c0a0e740b0876b141203240638b7d15b214243178c0b00a2014c5508b5103420f04546927502d5018603083a7072a1ef43df860f075203044b285fd091a2dbc3e78921000e01240bf82e714a9018603091510dee1ef43df860f074e0ea4060896503f6189c3e187c10746079432940618f9e1ef43df860f074e0ea4060896512421f0c30585fd00c2103c5e984df0cd21a6493e848680c301cc3de87bf0c1e0e9c1d480c112ca1f045d0806d168a18d40308c2f17ba029460440618dee18bc03046f780e61ef43df860f0f861f0430584090fa22d1495786f68f9f01cc3e78011001e1f4630787bf0f7a181422e8b2916a11f3e03987bd0f7e183c1d383a901822594305860507460e7408a8161132e282446f80130fd61dae5fb8bbd014a304a039c7bf0f7a24841d485fd072a01cc52a817f144648f494b87e880e71efc3de89210f9e002494887cf018a1efc3de80731412013c036860f074e0ea40608965093a094c3e186050bfa121c5b7808b0fa230a408b811b02322e645918597184e11843b58699186921b6226804100f51f3e3df87bd00e62824027860f074e0ea406089650f822e84036860b074604544cb87e911be0ed43f68b4510da00c4546887f1826313c3e7802118be4544622486d8f7a1efc30783a7075203044b280731412237c305806d0f822e8402783a3022a265c1da87ed168a103c31387e90f862ef443f86528fdb151424e8253031218d401980b707ee1fb442c886c91bf1ef43df83a90746182c08a899700ba183c30284090a122d145be803301922ef23f4c05d0f7e1ef4307860b001a002c204867d19d22d12039c05d0f7e1ef4490860b0c0a1fa452a88df000e003400480728fd301743df87bd12420ea430586050bfa0e540bf8a23247a4a5c006807380e614243f448df8f7a1efc30783a7075203044b285fd0082121c1738b6e91231efc3de8921075218141ce80c5250521fe062805d0f7e1ef41d1839d141203240638b7d15b20f0415c81a101051fae02e87bf0f7a0ea430283a3073a03140b082b91412031c56c47e98f7a1efc9388b508f9f1efc3de860f0bfa19c4234848d16dd158602e87bf0f7a182c30283b509b6158226fc60f0bfa0e9c1ca84de8cfb01743df87bd0f822e84305860507460e7415c850915b21b4c5be45e79a3e32241488c5c8ac314245be44df891a0914220c7bf0f7a2dbc0368ac10cfa1efc3de8b6f0f862b0434f808d18690f5645187ea817f094c24e80b280c31f041ea405d80ba18cc05f80610d9a1efc3de87c117421ecc1d4860f0c1618141d383a3073a04544cb84df109e11044168409015649d42b0800b0566079435e82d715ce1bca2b0c7bd0f7e265c49083a90c1618141ce923d02ba28240648b7d0a0214a40038a2301fd11063df87bd0f822e841d483a300c2182c08a89970a8a0bc4366805d0c661ecc399818709be2384471889d11be23dc43d89210c1e18141d3839d076a21442f387cf07822d442208161018628244b280531815110603684950f7e1ef449087b3075218142fe839d009e48f40ae8a090b5217d422084130b262e642b0856518e11f3e3df87bd1242137c2f387b30d9a017431983a9074601843058115132e1f045d0884f017e18141ce8b7d07ae0324504816100c622422f3c3c5078e275a26fc7c100ba02fc1eac7c30ca1017603087bf0f7a1f045d0892100da0ea4305860507460e7402e815d02c200f408a899707aa2d1431a8bdd00662594033800687ab1efc3de83a900c20e74302805d02c2057401e892124ae001a074cadf151901763de87bf01d22b6403087c11742248403683a90c1e182c1d383a300ba04542088997168a2d3c31a86f712ca2f7405580c1006e00ec54681ef034e001a02ec7bd0f7e018402e8b4500da1efc3de87c1174218d449083a90c1e182c1d383a3022a2f744cb803312ca4a3406141f799ee164c639856b173101763de87bf01d22b6450480610f822e84490806d0752183c30583a3022a103c4cb80ab001a07dc2f3922d151a2b7c4b2805d000d07de42880bf00c21f043df87bd0c0a17f41e0844d16fa1bcc06486b918aa319462885910ad22e62074c7bf0f7a282403083a90c160e8c0748115132d03a6030929a817f1efc3de89210c5a18940fb80e9017e244c55040bf8f7a1efc05f86f115b218b4312862b0f7e1ef43e08ba10c1e182c1d383a303de10445468a6f032a32120fbc62b00c21efc3de83a90c0a0e743e7887f02c22a845a88c0b00ae2822074c7bf0f7a1f045d0806d074e0e8c92b8429168a265c0f78aae817f1efc3e086250c561ef45d0806d0c1e182c05f840715c22d1205fc619017e1efc3de892124d102fe312862b00c21efc3de87c1174201b4307860b0c0a14045be80bf0c6a10445a240bf98b2333c26b8d0080c31efc3de89210c1e181403080bf0c2e186431584df2526114a05fc0bf00be1efc3de89210c1e182c074840f168a1bdc27e801107a903a605f805f0f7a1efc3e0860b0bfa03a442884fd0de61adc29a8197171d02fe3f480610c1e181405f84fd08b902fe3f487cf0f821efc3de83a90c1e18142fe83a7073a0e5437986bb11ea0134024804503ee07cc2c9815f017e05fc1238ac112ca29540448c1691eb1fa405587c10f7e196c03087bd1242) (ReplayFast.packedGroup 6 0x2e6c543863b167d1bde8d48ca08dbb1efc2128adb0e8e2b72369c74f0e9a00d2356c67d16ca1d245b146ab9a361184671467d8f7e1ef45838b0b0e8e2c222d4c0211961158608d8a908a732a443a48a988a2f31e42b78d2c8883022c0468a16881b15bc3ca8b64881715bc331916e85df2ab4597867b16550b9e0c280c905da0432162c6dd0dd6188a108c0e506a604c20fdc5d70f6107de20586090819065625385af0c2505ae3dd86aa828b1efc17f86e30e7904c60c68160825f0d0c3c241258bee17ec22c40f78bea4a7c0b84065801e490a02ec2f10a8a17d494e8108806b03dc02e87bf0f7a1f045d083a90c1e182c30283a7073a04940618965031200d44cb82f10a8a04bc47187fd02120314284816100c900d6307860b01ee00d43de87bf074e0ea409280c312ca011402e87c11742248430283a3022a037456c800701ae037c5048b7d0da63034029845d16a104be3de87bf0c1e0e9c1d481250186259407b8b4f0c6601b43d988c324fd04963de87bf024a00d401d8210824b03dc00580090249049e35f876e81ef00d407b80450f9903de02e87bf0f7a1f045d083a90c1e182c30283a707460e7400680130022058406182b9022a28244b28ad9132e031c6308bbd0da600cc5be83c7168903d622c83d0814708d4105406596fa032450440618f861f041fe92b6806b30cc03280610f7e1ef449087c10752183c2fe83a7072a00d405183fd018225940928127025e05fc07b80f515f21c9c5a68bed014a0364607412f80ca018401a80a307fa04941d487bd0f7e183c1d380c112ca2484302839514aa02240458ac116de04bc122847708a62d440398b28825f1efc3de8a55006a018430783a70752028c060896501162dbc1f18b8f0b961f045d0853900ca0ff409283a30c16049c082808915820314036849d0312017449087b30c0a0e7416b81c1056a2a3493a8ad90c3204bc06f80db09fe001c4898a0909962a8419d842b00a2487422985a916a104be0328061006a028c1fe812507521ef43df860f074e03044b2805d0f822e844908b7d098e1b4c1778c8d014a06546068aa10012244a093c06507460e9c030803501461ef43df89970c1e0ea4060896507fa04c41778031151a07940dd805d073a181430584ff025e0ad413480a50f822e842a282f1024a03140c485fd072a0b5c0848af901fa1fe43fe817f1206238c08b8845101e0b141bf8359028a2c8c0938a0882631efc3de87c11742265c2a282f100ca018401a80a307fa0494062806d0c1e0e9c1d480c112ca127412981890c660f643d985fd072a12d4294925502122e3c07f87f9100205fc48188a3112a232428b86ab0b8219c45cc858b091504be3de87bf15b2265c0328061006a028c1fe8125018a18cc3e08ba10f662df4369884e824b01743df87bd0752182c30283a3073a0ae408a867d0a122b644cb8c6101962df2051c7bf0f7a1f045d0806d014618dc5468065147d028e03287bf0f7a0e9c1d18c8517ba07bc0518af71519028e03280a3074e0e8c16b81ef038d028e02e8d13190a1efc3de83a3073a0ad465d828d15b100d63de87bf00da1f045d08b450c6a00d45ee87c10f86018432886270f7e1ef449083e90a520bba01ac7bf0f7a2d14032806100ba1f0449087c30752183c3058605074e0e8c0608965014a00d40b58a8d03de0fa432885290c4e13fc5be80a31806303426a8c0481471efc3de892100e7002494c40658f7e1ef43e08ba1124201b41d4860f0c0a17f41d38073001e03044b282e7000e01945a280a30c6a30bc0528c0903f648f402081f71a0101961738065024a006460e4125802e0b9a032c4410f7e1ef44908073001e001c173806d0c1e0e9c1d480c112ca12740c480c500c201743e08ba10f66182c2fe839517a610442b083e3171e14e4032817f024a04bc07a813114122c8c3938b99066a137c052924a80cb18bc5e984410f7e1ef44908073001e001c173860f074e0ea4060896500ba1f045d0806d14aa041417084df014a022456081c1151a06dc0da863701c2302403283d68ac32f4c03084410f7a1efc30783a7075203044b2805d0f822e844908b6f07d603dc2998a550116137e61c8c2f0e5a30f2220c7bf0f7a2484039800f000e0b9c30783a7075203044b280610bfa0e544cb803300622d1454684df0d5a0f8c22081c10ac203f2356c3a90bfa0e5407f8561809205fa26fc7bd0f7e183c1d383a9018225940c48073018a1f045d0854505e2042440088a311920b9c0188a8d00da127412987b3074607b431986ac85cf01845dc82e717a600745e342ef979e01745f487bf0f7a182c3028bd909fe13545be42e780ba2fa43df87bd0f822e8403683a707462f7431b872d151a2fb40f68533122d075617781d483f701843df87bd12420fa4294806081471f0c3e092ae80e71efc3de83a90c1e0e9c03980c112c901ce03087bf0f7a0ea430583a3022a265c039800b01462ef40188a8d03f62f4c8b38c4483f7017463087bf0f7a1f045d0860b0c0a0e9c1d1839d14b607b44ab82b715b21b4c5be850301d31b048af40a38f7e1ef4027816b168a0ea41d1860b022a265c051806100ba1f045d0806d0c0a224450480c916fa14241fe887f01d105ae3de87bf07520e8c3058115132e01743e08ba100da00cc3f68be90ac22ef2039c7bd0f7e)) (q (ReplayFast.packedGroup 6 0xec40268b2316522ac451d820b046a1234218800715762c4c3ca85130ffa30b40e08469084928ee06e8a6716462ca45588b21009a0ec430585fd0a6a1d0c43f860f073a0e541978a79091a001c21a8431139a2aec099810516261ef43ca85130ffa30b40e0846914762ad2594c0dd14ce2c8c590804d0c1617f429a887f0c1e2ca41058235091a2cac596c7bd16ba11a46194b29809a0ec430585fd0a6a1d0c43f860f073a0e54184832f14f2123421a855b16522cae3ca8b129653197c3de8b5d08d224846164a79846a05cc53c80069647459c656879515e92c8653380dd0c1617f429a874322ce21fc3078605162b0e741ca84850b222c2452886ad065e2c4458985131a092c4e00f8c3c94a3183c43f85fd090a1d0c1ce839514a21f3c5408461065e30a4588c049046a1fa2584c6050bfa1d0c2c8860b0a6a2ab464b846114a1238600f8c3481bb03743378a6714aa238206ec60b0bfa14d41d483a314ce238452a83b1009a2c2416b810104fe037408a4b0b85ae0a0a584ca6711c2295402687431612082416b81c7245a09ea584c04d10fe183c30285fd064e09e42ca91f1091a2c1611a81c894ab182c2fe85350e860ea4302859105ae07240828101046a491c024832702760a0c06b922491c3182c2fe853522ce0e9c1d18c9d195a2ab43ca8a5511c21cb40f391791951299e43f8d1a94ab1d0c3e087bf0f7a18142fe8b8b171a1d243a38b1116fe27d61938594911b1854457917f112e1b4c446491d8cbe198c67d491b90fe211246fc007013627d438ec0fd0e3a03fa093c7bf0f7a049a356c6050bfa1d0c2c8860f10fe121433e8a8108c232dc614804511be18142fe87430b221ef45338c6f14aa0c3c33c8b1c8cfb19f436986ac92331efc3de891912361d1c48e4ae18f821ef457046ad8f7e1ef43564aff99820b0c69540e380920ea430283a7073a0e541938281027a04ec0b98007048a038c101807102c12bf60b9813501fe035c0034af982e6496a57bc65f1a350f161e2840895e30e9c1d181e495df0ec4576c62315c718a43138ae295d70c3c2b68b1923762c6a573c55b0612469a572d15d191e326c6358c9d07621f043df860f0c1618142fe839d072a0cbc6588595061e15b42198a5516322c6c31a91bb15f632a42038a6d07821adc3794199851a06623f0c8970fc12b8e3e187c10c1e182c1d383a303ca102432c4ae18d862b7e16d872295431f0c3e0860f0c1619643298627081121fe8a887bd0f8619a434d823d10fe00745504a918f7e1ef43638a9094db183c30583c3080d29160108c1c9487068c0034a3b948a02244ae495b948602244ad44258f821ef451d917b084928ee380870715c927361d4860f074e0302400c9310ffa1f043df8801139a18dc3a48a6c900328ec045894c8c771f0c4008adf0c7618dc5954adf8f861f045b3863916592b762c5843495b3183c302821908b92b5e3df87bd159316243b648d9917e2362478c8bf11e12b0600380df01fd2ad63e087bd15721c0455a4abf8f861f043df87bd160a2d5c5ae8b5916b629cc31b87491a2d26564ca8b5c9577183c30583c5080d2abe3f58aaf1a5920063e187c1100123e60428395074e09142fe860f091a182c29a88f9138611a43f54ab38b1e1db24e6c7c1139a2982546ccef151a34c2556caad19592ac666f8d150a26340254cd1d7000d2a1e649846919492a0654c8a8719c929ae540863514d52abe3df87bd0c0a17f45ae8b5b14a21d242ca832716092ab6649851319352a8600f8c92953f18dc6874a9988ce11a466c4a9186521dba546c5131a192a262fe860f010a12346968ce519f62a242318a50951333942898d06950f118c67d4a838cc245da53fcd2b19ca33048de8d0694f303fc4fa809894ef01a4110481b8c2a498c40d4a6f82e6026c4fa80fc94cf299c9428c7094cf15b42b48c6e94b71f043de806d172e18dc5414913922630fa36ec6dd0da61efc21286dd0e922bc252ac7c30f7e01b45c98749162d294e2ad84bc94a31efc3de8b5b16ba1d1c5aa47cf8f7e1ef43e786d3162a1d1c5894a3791ae22ea511c56b16a91f1e32f87950f8d28263ca8754940f198c2b7916891df198c2b784208f9f1efc3de87cf161d1f1e3aa87c711dd2816184917e93eb10a48c140d788520ea4302839d01ad27a62b68894939b18dc57f49c3872a0e8c17187bf1a5a32946958cc11a0e0b0c289842515da1d243a391a6937704548e981e491f30e541d182e319ca33bc6758c9311f232d248bc39507460b8c21289170f2a16a24dac67b16cd1fae3e187bd0fd62ac24cbc7c10f7a01b45c68635166d2656571870316b125963e187c1170a1c0c575496185ae041249ec703234d24c63fe87c30f821dac3a48a61163e18ec57e476b8f861f043df876a8ffb1f043de806d14de1ff431c8b4292431d548f184bc922f00846564913872a0e8c1718c35183a30f461088f98f2a2bba47ac173020923863e087bd00da2e3431b8a7e91bf05cc09e40d781ae0582461d17f198922e6381917e91630aec8bf48a38a2622568d784bc9123225c446c88d097921fe8ca8c1c908b0084652480194ee29e431a8a668ffb1f043de8a6f15151fe63ca86848fdb1f0c3e08ab5156618d455647eb96ba19ec5ab47e982e602823e8c8ed11711f3e5c0874917051f3645886148ed7) (q (ReplayFast.packedGroup 6 0x29e23e7c5a9072a0e8c47982e30c1617f429a8605073a23d42ca832f0f9e265e0108aac91e722e430585fd0a6a23cc1d88045064e2bf2479c8b90762011406b87c30f8218142fe859511c310cc00383c515c619421e2c60f0c160f1245cc87f0c1e17f41ce8395090a22e458280a305ae2c4419748b98bfa183c43f84850c1614d43e9c8b913861f4c2d448b98c0a17f42c8887f123622b4511832715f122b62fe860f10fe12143e9c021161119fe67e851319e519d640d819a81bb19fc33a806c81af338c3e087bd01ba035c360915a893301143e940a3808a028a06bc0dd22ce1f043df87bd15c2035c33686bf024e1db439187210612156c15d850b05c2323c8d38c9a81af03743e087bd01ae1874337872305c2126206bc0d71369224600f8c2091171ab429ec04d0415035e06e84df0a7a0ec402280dd15c2459c43f8ca515ca32c46478c9b0cbe05cc003888b0a16223438e80d70c2a04dc457855b112122363e087bd0e460aec446488b808a1f043de872715fa1fb615d8a048a7b037424c84df85c22c1224cc6050bfa1644307887f090a459c3e187c1194a32746588c9b192e15a42308b5f16c218dc24c8a7481bb1efc3de853d0cde137c06e86c51591037626f88f30a7a19bc02680dd22ce0e741ca8cb1163a0cbc105823514e5137e5368b2b10fe14f4026866f076222e421884350ab629b406e8a671476238430585fd0a6a1f0c3e087ed08d230b461e8513097a2cb44458679117e2e1445684df132e49023f6c87f117229b453388e10bfa182c29a8b130c1e182c20787ec947728ec6964a6d8a7a19bc1d8804d117210d430585fd0a6a23cc06e9167153e299c5908a7f0ed2188a4cbca6d0c2a19fc4cb4a9f94f232c245cc53d009a0ec433785fd0c1e21fc2468a67046a081c0e283a7074622e253cc23504160e741ca8a79065d299e8b3801b178d23ce29e866f076203748b38ab71962299c364862305ae23cc1414a67a2ce037455b8cb110fe34b430785fd1652123451dcc3f08d22aba29ec0dd22ce21fc30785fd090a145c51d853d14ce26d600d801f177123ce1d383a30392071c0fe8abb000d1fb621287c30f8218ec47981c10fd61fb438089b494e7007c61f4a6787660e741ca8b1116420cbc33686c514fe188a29eca6722ce037428b860f10fe17f424287bf0f7a182c29a8a9914c22abc3368a7300920cb429e87730416156c54f842519fa2ac63309168953f182c2fe85350c1e070454f8ab1081e18ea54fc7c116b2007c26f4a7381ba21fc8b3851714ce2a645308a731a1633f463e86610ad645a2539c0dd0c1e21fc2fe848522ce145c5338a3b1532298455787bd0cda1efc30285930ee60c243058535084a0aec5398513197233cc330917e94e71f0c3e08b590fd62d5c0e08a9f14e52abe30585fd0a6a1f0c3e08d311a2e2a342128b590fd62d5c31b81c114e52a66307887f0bfa12143df87bd075218141d38045046a02745888593144619b43b682070c422c52511c60f0bfa121467f925d144528ee8b380dd0a2e2adc51d80dd156e34c453391670a2e183c43f85fd090a182c29a8a9914c22a345578a23084a07041938abe956f19b45484a238bfa18142c9860b0a6a33fc6868a8d144631fa54cc60b0bfa14d4307887f090a011411a91ef19fe2a3492e8aae94ff0e9c1d18045046a081c0e281a503dd265643f866d15222384307887f0bfa12140228235160a2c4410582bb156e0c2453f45178c1e21fc2fe84850f7e1ef430583a3072a32946568c9719621984230866d15220b8c21285350d8a1db42ad9168884b10943e087bd1329037643f860f0bfa0e9c1ce83950e8603741d98517009a19bc4008b2f163a0cbc1058209046a12342188a9915b224c6498800695330ecc54c4b2f8a2e2004337804d01ba0ecc1d383a30d92188c16b8007038e2aee0d481ee91e71f043de806d16da18d45974801a2ce328228bc51701ba0ecc8b3887f0c1e17f42428801157623cc590c04516412aee55d916701ba145c307887f0bfa12144008743073a0e541978b1111e729844798b2b803e30ba479cb2b166d21de3aa88f310ed2cde3e087bd0c1e182c0368b6d0c6a103c5974abba2ce037428b860f10fe17f424288010e8628ee3648a3a94c32a042308c2890031f043de860f0c1632746568c970f2a11840368b6d0e5a18d46548b2f10a2101a28bc0dd07661d0c8b3887f0c1e17f41d3839d072a329459b8517009a19bc58e832f0416082411a848d086a10c440084c10c46001c0d7893180ea0882400d16710fe329406e8d11166e145c337804d0e860e741ca8b1d065e082c11a8209076617f4307848d0862298c1d4817f186a330463c830f020a001c0e08abb14c224c431d863910012c76337804d076621fc30785fd074e0e8c56e848d046a081c0e288b9800e068c0f7451790fe330469587430f821ef430285fd073a0e5448e8cfb167e165c1978c790a2e0c3c58e88b916312cfe43f860f0bfa121458888e0966f21fc8b38ca511c22ca616b8b04947728ec5854b218752183c1d38235013a080c58ac007156b01a40614a3b8d920ecc1d4860b0c0a17f41d18395064e165c26482d7160a072413f817f03fa470408a80fc81bb1d0c8b3887f0c1e182c30285fd0a6a03745338a3b0cde2c5251dca6701ba21fc30785fd1642) (ReplayFast.packedGroup 6 0xcbc1058209012e001c07e810508521304311862904410586071866f009a049c1d980d70f861f04470412d81c619bc09640e390fe038c1e286050bfa05842cb8049072a0e8c07182e30c1e21fc2428127076608020b0c87f01c616a41d187c101ae1f0c0b086170ca6194430e860f0bfa121409383b30c160e9c1ce840d12262a0433e81f9099207942048851002613bc15b81b8881b0f1c0b040e38f82035c3e181610c2e194c30e887f0c0a17f41d38395084a0914071859700920c9c140820303422bc2071c161084a049c30e860f10fe17f424283b30f7a038c0108cad1962329464b8c6b183a2a1c2064425824e1f0406b87c30c2e194c30e83b30c0a17f41d383a3008a0f1c2cb83270502001c0d381e4878f01143e080d70f86185c328861d024e0ecc307860b0992001c1e3840882c321fc0b0812d078b007c48941618c1e21fc2fe8485024e0ecc30283a3072a011409682e302c208042cb43a9920620d20b0c395074604b417180450c1e21fc2fe8485024e0ecc100860f10fe17f4242812d02c20ea41ca839d065e109448b82c319620f1464b44259a6233f41e2c4610cf90ea60108c8e82c30e541d182e310fe32946968aff1982247436e830902c10806537800682c34684695412d824e0ecc06b86c915d9049e06b87c10f7e1ef430285fd025a19b40b086bf024e1db4391832d0b260b84577416199c604b4336887f0c1e17f410083b1009a0ea4212848d086a156c0b0846901ba30b44518c3c82c30804096866d076201342fe860f10fe109424684350ab6035c0b083a91522182c29a83c5112234140cb82bb0f861f043df87bd234e1fac18481c10ede186432943c5884a17f4307887f091a182c29a83c4884b080402683b1025a19b454880d702c2182c2fe85350c0a08d458280a3038a081c15d8309084a156c3b486230c4e18943238d2309fe341428991a71796330c65984d507e22cc2212c3b117a61efc3de83a7073a1db42198619152a113411043a990fe006c5f2420181ae058430585fd0a6a04b4336874310fe1f0c3e087bf0f7a183c30284851532080453083a90b260124196876f0416186432981c1078b109458943a990fe058409687430cda2a4454c820114c2183c2fe848501ae182c29a87c30f821efc3de83a9072a1dcc3b68309065a18640bf8653020a0aec0e087eb0cfe19841e2917f19710f1628988c2840305844ca812c82c3299c0b0412d825a338a0b0d167192504b63e087bd0c0a17f4096861d0cde16441e28ae10e421c8c07d82e102c216a4570887f0d5a21120b0c7c101ae1f0c30b86510c3e0ea4307860b0c0a0e741ca8201065e001c09b8409002200340b043c5878a04b433785151236143a28ac87f078a04b433788ac878b183c43f85fd025a19bc24287c101ae1f0c30b86510c3e18743de860b008a0f14390872301f6026c0038409001a460a1e2c0450c1e21fc2fe812d0cde121406b86170c3e0f1411a8a95013a45b48c143c58c1617f429a812d0cde183c43f84850fa504b606b887f0f861f043de860f0bfa145409684df091a1c741d8804d08620b8439180070c320f14328471d8a2a04b426f871d17e2005c61f471d8f82035c3e185150f7a04b417087230c3219441f68bd30e4e142c43186050bfa1644307887f09be1234570891d0e3a2984420471d873a0e8c15a8cc11a0e33ec61a8d29191615a4231828d159504b62d4851515c2035c3e783b11062013443f860f0c0a17f41d383a3072a1c742468245086210d4105820714c6156c2ca812d061204cc55092031116237c2348a4491bf1f040108c9b183a323c6548aa516d246ec4ad488b8762035c5708aa1106221fc3e187c10c160e9c1d18cc11a522bbc30c865103ca48fc8ce8af72302317a38ec7cf009a0ec428a80d70f861f041d4860b074e0e8c445817315da186438e89bb0ca522e61d4860f074e081c55a80989117145457087cf01ae0ec441887c10f7e18142fe839d072a165419780211936323c6548aeb18d51f3e2d4887f072a0e9c3e782450c0a17f42c8860f090a145457080d70f861f041d1839d108a222c530832f1232012445c82070c32194c462ca4303c91f3e2d4851515c20114307887f0bfa121406b87c30f82182c1ce8395108a1ab419787cf1172186c1d68a7091732bb406b47cf82e6188446f455d8a16225228ac87f0c1e182c30285fd0a6a1f3c24688b91262143c1d8804d086210d42ca80d70f861f043078605000e0f14328862708ba01d42148209026603fa287ca7310fe23e453086050bfa164406b860f091a182c29a8633073a0e54528891d0cfa246433f8309065e012400389cd12b20aec46187bd0f661e5428985150a1e01b45b2895d1752157424e85f5113e231c462927e92b3273421281011a1630f4214856917da303c05289589263035c45c8bd30bfa183c43f87cf091a18141d3839d12360ec40268431086a165419389310411246e2fe860f10fe1234305853511f229545308d3105ae109247cc6050bfa164430585351a562a2461a48b990fe1f3c45c8913132e23e245cc7cf10fe0e541d382450bfa183c246860511720ec4026843513ea082a45cc7cf10fe22b61ca83a7048a17f4307848d0c1614d44568d2d151a29843f548ad915a246a3e7c60b0bfa14d402288b907621f3c479cb0505ae))))) (q (q (q (ReplayFast.packedGroup 6 0x12a6009862f166e09941e984a924712d8629a80fe96bf13547b1426184c21ac25aec01b1b692d6e00c8dee96b3118c20e4b5787e236425aac4a307cd2d460ed81c4969f485c3d04b4d85f607b25a2c2a304fd2d0e2b588ab0c2a21cc8db895a9683230c44c4b3f8a16492259bc0130c5e1ad4132826103692cc6266855b09752cbe00b8db6965b002c8ac4b2b89722c861f6850b07d123e647c8420810714a492a83e90942020a565c01b1595020e1f4890308022bba03fc083000201fa58ec46f150d07ee3ba876f06ee07ea58ac7770eda0d2c3c94b1385f21cf2584c52907d12bfe22f925495fb13ac26448bf87da22fa578c01b1b752bbe2b9857f0c252bb63ba8793071a1eb2575c4ed098d240e36284ca817302e403c43b989722224442887322c2107448183b895cb39ec00b8d6a95c719945484add83be2b6616681c69597005c7564abf87fa29d41f3845f157e2b12564c4a30d612afe313850b086e29cc1e74ab5850a196a557c421155b47dc25d4aa58cca1fea550ca530ee12a7e1188a9983ba071254ac4d909712a4635c8814926315ac4984a8da3ee1082544c0191b412a1e1fc83e68ee70ff41f347718ee618743b84a81804237d253fc46107c129e600c8da294eb0ff41f44a73899a290a538d005003636724fac62713ea1852537c54b0e7927d68b891b7083a10dc4fa83ce94db005c6da4a67875a189c3114a63851a09b2530c2bb0396071a52ac3f51b19294639686d8948b063c0c580fe948722ec30a4a3b907a09b2511c0171c3128160b9809893eb133425c49d78ad645ba3d3c6b90cca1ddc3ba87a70f120eaa4e6c2a903b247924e1c28f04d922e631788b8937712ac0604997855a06e24cac2311327075c0e2445188a20f5a4b2c4a312c922fe45f83e692cb099491c495d83a6066a4adc8990842230e28588c292b315ac1f383e908be142c498c42123ee226248ec1cb0389246e8db881e9233090c0e2491789060f9a489c4d9051e2d22481c3ed11f3117c1f348f789ae22d2479c2d7039123b63638b0a91d745cc20e48e3807a00341d680068ff70eb435c87fa91c31cb446fc8a911aa1c3246bc665075e22ca467c8a1120923361f683e6918f18bc1eb48c58c5e004c1eb48c388be492244fc3af113d22fe22f841c917746dc25c48b9802606e245ad1c9097122ce35c91de915f00f40a7813a915b0ebc91e48a5883a458c1dc489f801648f244ec6c70501226e2b58420913315ac25e40f5875a03d202ec18700b9225e1d99230912706148f547e58f6e1f92448c04b15b90b9e29f82e691172594036484f8f72213a097c7b7025d21fe0c28cc890b30bec900484b8f822fea399c7b90e651cc63dc8730829706140a54147830a051a0a6c18502991e7e3da879e8f431ed43d040af831202ba058c18901611cbe3dc872e8f031edc3c040b7831202da059c189016504360c3810c8213061c084410b830e042a3c1c7b70f051e1e3db87868eff1edc3bf47858f6e1e12354c7bb0d51212642c8848907f212c41f4809909620223fbc84b0fed1f7e42587de900f225c40347f5912e1fd23edc8970fb521f6463887c90f7238c449486b91c621aa436c8f710f5211e47b88468047240c0114863917e233a3f9c8bf0fe51f7646b87dc90af23b445a485591d62332429c8eb1165185645786148beb22942fa4851913e17d2426c89d0be9211644d85f4906b22642fa438b90aa0e2a3ebc8530715008e3eb8022904f0eb48b6416d830605b20b7c18302dd02d60c480b482e3060c0b8421180e208420fdc7bd03f51fe63e092128fd7003443640a9802602a2127c00f049d02fe0c480be8f8b0eb43e247e9875a275a3e9c3ad246d1f3e0c5924c8f630eb490747af801e47ea061c191018502f60c880bc8177064405d40c1832203020aec18d02b90f4e1d683d282b706340ad4159831a05620afc18d02bd10c61d884308d671f0c35946b18f861ac2357c7c30d5d0f461d683d087af0eb41eb44c78766131a262c3b30989130e1d984c2879f0eb41e743e9875e0fa21f3c3af07cd13261d984c889970ecc265442d876210b221ac3b1086904560c78114885f0ec42174433876210ca3c9c7bf0f251d063e087408f5b1ef43d8473f8f821cfa39ec7c10e791cee3e0873a82ff062c0bf47ab8f7a1eba3d4c7bd0f591e463de87aa8f1f1ef43d4478d8f7e1e4238ec7bf0f1d1b763df878c8d5b01348f8467f91c6209a33ec38b0bea488442b45a98032374228bc84d071514561c5885910ad143e00e8eb2891f00646d3448982e6026a1f5c3af09060faa214c0430fd11096289840d8ad20f1e2108201a3ee12f2093c61522a622ea071c48f0bf6122206bc12722ba338c071866d01ae049c1d986c50c4618a43de87bf0eda1624307887f0bfa12148b387430a2e08044da43c58cc233e2100c3a7073a011411a8007040e29dc04e40e399c6038c4da41618cc21072096c65f0ff1038e0718127076621fc30786050bfa011411a8007025a19bc1e384850fd2165a096cb05046a011447980fb1171038e6718127076621fc30785fd074e0e741ca80e3009a19bc0968161091a091456e899282c3049c071804d025a05841d9866f15ba0e741ca832f04120e8c06b83a7118a2a820b0c395074604b417180e30cde013409383b301ae0e9c1ce81610b16) (ReplayFast.packedGroup 6 0x343c66983c50c321f043de84930e5a348c39080e90a16125663d8d04892718bc669805f1a360f143148d0f114e214c31e844387ea2f8221fcd0f19f2183c30585fd090a101c355863a878700f40a78080832f083433a40dd8c36001a02fc05f0c2e037463e8d1a81bb338c02f8d1b0f7a185c3e1869908fa26d2056c009029e03ca048c285099a196a02fc6190f821ef48b38ca12416024468286d31a4e2acc63b87bd0f7e186430b876d0ede0c242ad8bab08261f043d9860b0c0a348c0cb80dd156e32fc221806d006a19dc02f84230dfa12542d380ad0a1a1444450884511fa21b43bf843f0d9a46ec8da40ad806a34143e087bf0c16181425e8887111e235441f870904de46ec1428d1f0cb618ac056405f806a013406b83090122341430b87c10f7a492421883e715722db42858437078607c48dd8cd31a3e23dc02f8c5c8887349c55b8cbf01ae0374184855b0f861f043398681088649245b3850b1279110e6938ab7197e035c8b38ca10612156c20987c30f821efc21185a3097a469c44482bb0e06201444581c916962e6c09083e303e2169c0978b3d153a23ec249805710fa110a2d1cd27156e32fc18487c30f821efc383870104e22bcc55e8b4b173620f40e081f10b4e201c5428a9d0242092c1a08057025e486410741979a0a348c63b91671942156c2fe8395232246b425e850b032e49242d184790e0e05fc8bf8961197d168e01a806d0ab62eac3d988ab232220148d684bd0976142c28685110b46492421186fd092a2114090885ba4f604ba369c0911a0a19c430c86170c0a17f43a18af70da631dc2ca856d01ae1ab442d845f1a461e543e388a906121f4429e82230d091b4e3388af70122341430c804b15be32fc55d86d3111a348a369c67115ee1f043df879511521f348c8803511aa20fc8d68709097a12e436786d3099a347c55a826e957719c457b861b0c321f043de83a70746142c3908d23032e1e544548af507d2492400387d108be1a1411181c50c8e2aea56fc09115be142c570924908f230cc65882d7193932c630c8ca895bf186465887c10f7a2b7a658c67115ee348c3ca8d230c3222a446a8711057632a619382829567186430b87bf0f7a2aca652d1a7197d327600e8ca092431e544904c978096162c2194c93809a0822048c09124aa035a1e6c041089a10c2048c0910a52035a048c61b0c32132c263842b000e0f34307860b0122189406b8c8d88220fa2048c61b0c32132c21580070846162c26386170c1618142fe83a7073a1424560919b001202441108206988b142c1f04b93a4de0ef2570cae1032d2cd62898a4290831c0442040a981522cd2195c6c70f7e1ef430285fd065502a60548b931a4d309e10c800b03692e4e1f6880107ce1fb630785fd22a219b455b8b871a36122c0518cbf03920f143f64b91818603ec04c4b878c1e17f48a8823509152c7e1468c588ed70ebc90240a9991a1f0c3df8cf9163e02a45c985691a0a31140368795097f313c68d40a98f7e1f043e18c8d163e2e6c1f6876b00da1d0c30285fd0b2202a4691872d0e02347c5c386bb097e1bca054c6050bfa16441f686330f821ef407486c119c61c841f784bf0152334a58fccf90cc6323403687c10f7a1d243a380d7163e313c68d87951a4603a468287cd232220fc8d68b91197e1b0c8df872097231d1c3a487c10f7e309c1378d1f050a1adc37a4b1f81ae01b43a187c30f8218142fe83a3072a2e4458f85910b2e04cc07483271a461e5468d91510a520b8c0824c8d99f20fb431a80d70cc6313c68d83e90a1622a48c888d5235a323469180e918c63412646c7950e11313e91a8c4ba2a208f48d18ca0988b348c0748b3599c60fcc5f04b3390aa229a054c3ad01512b56148819c95a7313c66b8c45199613646254a698f861f0459a8a690c6e2cca568c7c10f7e1ef45688ad3184e2b5225fc6050bfa12fc2c8432b8ede1db41958592824f049c0964c8b8576298a56bc6c515ad321629484ca98ff197c30a4c7d8f861ef423b8698987b08340cd4bed987a005c5f648bb917630a263dc4d5148531e6061809c98e710f45624c71a4f62112637c043026a019c04c4c6ba4ca0ef2632c4cd1189318e2b484bc912b15a444a4c618e5a1e5462fc70b11b2464262cd18904d902a61d383a3015207ba62ac049065a082a628c4230b21313e6228d0909ae3182622c4d509b6315261fc533249130e629983e8986b0c9c1054c2f8132122a416c3a3073a0acc4164c298ce61852613c7492375309645488570c81307607d809e982f0fbc9334c138d2e1eb2607c2f90e7d0e260c48851109a4a543ec80b507120432606c15b02be0d3c0784c098c0217e42a9854d248930162d6859681232fdc04b80910861300e04b8bf697ff004c1e94bfb84b61ac25fbc37902fd2fc6180811497d3308c612861297cb1b142c684c897bb02845e7c09b04b2030a5e3c0191bbd2ef600c8dda977300646c54bb58bc212125d4c3ed07d12e862a68114973f3ef400d8d86973b415c00d8db297331e0c93d9232972b0aec0e34b8f83b6071a5c6c021003237d25c5c01b1ba52e263148622970b16344814b83876648f25c0c3b324a52dfe00c8df696fb00646a14b79869a09541d54b6f8042446a5b4c72d0c812d9600c8dca96c70b0c0df4b37858609b236bc72d0dad)) (q (ReplayFast.packedGroup 6 0x190623c84348c7b49242ad91be892b030403c444589b246c220cc5d106d224021e2c5d106d219f2195c28f18b103a615d850b122502ae4f98a3d02322c02054c99b14260474508406d8cda0cb4104403580be035c1d780351a4e01b468280918d8a4812036c0351a4e33e43df87bd00da313c1e28615236e226463b832d154101b606b80351a4e0ebc02f80950122322425a806d006a349c1d1839d1a3e02a4332832b197e0ad414691511a461f041d1839505c61bdc57a8701158502a668f88010122322401a8d27078a464441d860f01ae142c92485fd09162adc5828c8b197d024601a8d2701ae0ebc02f80911a3e025635c9204812300d469380d70122142c92487ed10010246400806d1a46017c5e98d0f01521cb404888a922a20f12048c85711aa1904530870c80db00d469386ab01ad018635f9204806b035c67c860f0c0a198c055806108a612fc01a86fd0f2a348c0748d050ad2106201ac0d701560184669805f0f861f0432883ed0ca6072c67c86630e860ebc3df86050bfa025401a85970b2203645c1800b19121854453926f231a0ef40ce84cd050a196c2f3403599f2035c0558061012a017c3e187c10ca6072c33183af006a15a42b78d0518ee18f406c800b1912229c8c6819d01ce179a01ac0d701560184669805f0f861f0432884bf07da194c0e58cf90cc60e8c1ce806d17a6322401a8d2301d2255c6828cbf088a1bc468f40358f821efc3de87950c2a229c01a8b9724de463424a83bd033a024468f406d99f2035c0558061012a334c21c843d097e017c3e187c10ca618cc3de83a7074607940c986471a461e5403680350fca086454d464781ae03a4682864722f2111465f46f1856a0a345684647832633e468285690c0a1d0c2fe859101ae02ac0308cd30c1e114c3e186330f7e182c68f84ff09aa2d1c5b98b71087a10e404a87e504322a5a055c4bf01ae1bc40748d231a1e017c0548cf90cc61f043de860f074e1e5432380ab1816347c3968c610576030c5f088a912c6215c0528641186607445828ca08c8f035c1d7803f000e002c3234703802606d2378c6f11a1d10664558873232246b43818418888b017c3e087bf08891bc667c877f1a0a017c05487b30c0a1d0c2fe85910de233e433180d719f2464445591b1235a21cc25e850b24920fa422f8419086e133402f860f0c160f5c20847b399f2198c3d98d0519f2183c302845900be45bc8d88095099a1fa43e28d1f09b231723d9ccf90eff15a46824709a36e1084381c45f237e4922378c7c30f820e9c1d1925700162cec59c81ef0c6e29aa369c50b104a4922355c05f0d7e1daa244c04309111a663368c548d0314cc1714677963604645004675809204f2323c3a70746495c0f787fc8c7b31dc5c18d0480bf185c3e187bd00be312c34d409599a610f4605405f8c7a0254305805f0c8e183c31784108c7b017c04a8647147d110e16b80fc832f070407e405f80be33e4221862900be0f1404a81cb1912065c04a84430c52183c02f86170bfa0e9c1d180d707ce122c0228207046a079231dd18d033912563688494888702541d383a3088618b40f7449590360672221cd0f1a36347c04a863b00be18bc1e281cb19a6110c30c87c10f7a30943968d230e42142c30a886914fe338c07484948c7728fc04a4639808a081a2d1c56b09750f161e28d1a8927487c426443f919a0ef204ac0d71a360254693805f078a168c45540959a3602542498d23087e017c67c86190f7a182c30285fd0e861e5401a86390c7618f42c88a5b1a1e189c31284ff1a3e1b3c5ba463d8926348c02f8cf90c3218ec3e38309078a229c8b087950f861f041d1839d098e133431e828305020aec3788d1f057231842778d0f19a619641f683bc8c7b2bd492a8b87038918ee2ad85690996341231ccd1b00be33e431d85690c7118ee02f83c52322142c8d684bd0c7314a4682449380be33e41e286190f821ef4390872301d2142c15d8d0509262254693450d89aa0ef2249cd0500be186430b87bf0f7a1db43b7832b0ab60c24652443f812a322402f8cf91a360f1430c86170f821efc3de843f0c4e343c8c888ab235a124c2868d230e4203a42858d05097a156c2b4876d1a4d14362d1850c89271f043de8a8b03a62f8221fc0951912017c68d83c50f821ef421f86251a1e124c6919191115623642d18d270f2a1c2c54582bb039e071c65045a390e6017c67c83c50c32185c3df87bd0c0a17f43b6876f0ab60cb42c98aff0841124e312805f078a18643e087bd0e421c8c074850b057634145398d0f19a61f043df865b050a124c26b8c5d054a316465f4511907609b2249c7c30f821ef45bb8b7b14f619e431c8b53229e29a221fc09519a6346c3e187c10c62347c32c83ed00be33e41e2861b114e45841de83bb09b610f462e80731815025602f86190c5e18b43148cd31a3e10fc04a84cd09aa341429484c6812b346c02f83c50a22025424988a68a1b1e5469344938c5e45ac66940958c5e18b48cd8d1b0c52343c02f843f0926143430d860f0bfa0fb431c83e714ae122c04a80068a23346c317862d0c52343c02f843f0926143466987c10f7a2dec53d8c290c722e4a286cd1f19a618643e087bd0c16181431b872d1a461c84074850b09fe341426a88bb14f9124e3168d1f00be18bc314843f1a36) (q (ReplayFast.packedGroup 6 0x12740b54c5585e2151408592b30169313e2a48534989702241b2817098670bd412b81c103d930b6178872e965f00745974c298d9230b4141836f02fe14946144c2d8d920dd407d817f185317642654c218ada12ea605c54f0a8e0fa25ffc5990b2e1754291924897db1ca4391851f0e81087e2fb86030915087610e821f01ad2f8626a8bd98972471c1de4bd387f60fa25e5c04708f210c25d5d2490d3a1a7c33287b28d6b1ad45aa923897370f9c924854908212e66333847d08611cee2a5873a972f0b740e44b878baa12325bdc1c706e60bcc01a4b798c5e06da5bbc6dd0f2617dc2d887ad0eed07d630b81f503652d2e5a58b7708ce11a48614b77a1aa118c8654b7586fa17940bf4b73894a030a5b8c1a703892db617b81c696cf0824105821704262d4e11980d696973b6476884611da52d1e0ed8629000206d40f98b50967b076c17c81c6967707c45a84ab984322ae2359c4a30d66081c1099238967318b44064ab9840e08242fe8ab8964717dc22e4b018bae1d9c3d44af78cde0dec1b8853c95eb19bc1b9836b0a792bce3b887770d721e4a55dc0130c5e01343378ab3037206d4104834515752bbe2f083770f512b861b887a8918f01343378a85002618bc463843317fe153c2ea85ad0942066256fc66f150a1ab456bc3e7249206562e9819495a710f41dd4ad18bbe2fda55cc00b0432309c5548ab903712abe2b48aae959f01241044acd98e21e0a55cc34515712b0e3348206957b0cb409d4abb8cde255c103836d1573095c06b4ab78b7a04c255ac5b902612ace0dc82fb03691bc625d86f114a12aae1fa83ba955308640058c2705f606e2550c80910f12a7612181c8953716d40cc4a97836a0d340db4a8b8a660402542c04d0861116e24f848a88af116c301845694fb17843d54a7b8bc2304a53bc30101f929ce32781ee94d7011411a8669136b26d40514a698b12240a52dc20b068e081a52bc4c7180a132a51fc22904ca071251ec6690d4106562a481949427119c2104a11863608224cdc1c51336082a4f9c44b07f606624dfc04d0cde14f44dac1c51337081c1b5897f85ea24f24b2c20b127a081a4b1c5e301c6122c25080fb07d11f3e334823712ca258c1b787cf040e07240e282cd1279258e334823712ca210c105837512c525962f185e50d41258e024817e92af19bc649493d84ba0d1c06b493b85ea035a480c56f0ea923de26d83bc91a30f8c39048cd83b6195a45dc4bb0fee223a446cbfd0887062c0c784429117062c0c683270269221e0c8818b10fb08d404c486d89fe093c28048598d92131a425c01b004236e2359c4a30d22096c3594843846e0722416c547104b176c0cc48018d361a844b281c48ffb142c08382bb02011fb62c484328fd7097c53b47e58d8e09fa05ec0c3017a096431c47c38a961cfa2f9c5ed0be217cc3a4835f17311f0629586c1098d1efe181884a8f7b210c3c247b38bba0ddc38f87a880b3009402c47a78ab20c1408a477f8efe014c02b893a8eff26fc02a892a84cf099c061470d8a92155c080468b8d161ac236fd2390d6219ce3c686650c8f2a443c9463d801203aa309c97f0211183e2ac87408c1718a40d946058dbe0d4431186650f1917f601f820706da08222f3c5af0b6a132225fc08100f6097c060449783be0b3c0e34035806a2de2041c03501050eae01a87a6874f00d45774195806a06521d1c03524750e7601a8858872b00d49144199806a184a06bc0350755017e28983e0806b00d41ca866b15ae459c02f8c9b01ae30b400b8bd880bf0e5402f80350762481435f819922ce32b406b8bec83330e5402f80350762481435c81991a3d035e02f803507620e5490280d70cd60e8a0ccc05f006a0ec41ca92050cd6459c06b83a70332323c1ce83a3814611e43b486ac873b0e9c0cc8c21002e2f2a0ccc199099a135426c805f19a6317424b87c483331efc1ca87bd073a0c243b8855b006a19ac649820d22ce12ec442888f231a215441f8ca10bce09b452882bb1a1e071c5e981cb033232221cec39500be00d41d892050d7201341d3866b15ae1f0c3de860b0c0a0e8c1ce85fd0ed210cc25f84970a060adc2f38c5d04de136441d8acf159a19cc8c84497806a01341d8860f0c0a001c00484968bfb1efc1ca87bd0ee2156c06b85fd2492142c25e888f107e179c13745fd806a1efc1ca87bd0ee2108c2ad866b1926017c2f391b9099a135466991d707ad179e01a804d07621ecc00343a7806a0e5433583b100be47e21cac70d0c3a00d41d886050bfa0e9c1ca80d7009a191c2f3863d0d921dfc1228207186a16543e084328eff1c3431e86c9006a013406b861d076218142fe84790d5a10c42ca8007064e1dfc649463d8bce349c06b864715ee1c3468d8ca116461b046828615236e007461980d7006a11e431e86ac8f831dfc00345e7806a01341d88007006a0134386861d0f82082c1ca839d039209e41978309040e07141d391d70efe068c2198c970442156c00480690fca2b4c65f85e7237234123f2c00900e21f923f4c677149d1f9601a805f0fd6086441647c98236279a3e0c2351866005c5f047b3851e0a3462e800f19111dfe8eb860f0c0a01d422e470d806a0ec402f86fd8cde188a37bcaa915561d1c5534541876201042a046f1a36e2342355c7c90779191e01a866718f9) (ReplayFast.packedGroup 6 0xa0a340c28b0c27067c137820d061208222f7c66b1629179e1b581b912fe479226ec49f0d8a179c3628903105a13221f0c4d709750e1e272851d09890dfe3338434867f1fcc40e419787fa189c32a41718742062c1c9818f01fa1a0407f416f846e1a720b6c65f1241052e26b91ca828f062c0c782e101f903360c8818b0135029e0c8818b08f2026a043c18b031e247a015c7350de9009e30685ff0c22181c5f484d71855008e306819103160634303818f00022234015800b0012008c4958925126a009c06480c7129224fc28486e90dde1b344a6894f05e215141a185ab148a029c09b894b0236052c6368bbf18ce203c600921f03a61cca013c1910316008c49a818f124a0634495802b0012223400083931776291401380a71292169429f80fd010e051c0b7816d1882174409a80cd12a105be0c8818b126a063449583930232250c06689510ba2005c0b8414d8fb24aea0a3c817103247a43ec814d070e0422066c71f1601021e1bf83810c260532013c191031624d40c6892b026e252c08d8c40804700ac0048023177600940158009111a062c0c6818f12d625c4013811b1316051c2d2802b0012008c4468c49004e045c0c7818b12e206344b5811b023226040b7898b0016065c043875d019a263c47e881310fd021e015800b0012008c4468c49031e06344b5818b12e2009c08d898b022e04644c0816f032e000419f839b0bfe181c2ca84b50f1a263c43f880f102221ec94a84dd0bde07c44bb824d010e02ca19fc18f031625c40c8809912f20224608419787420e6c303818f0d9a135415c8c5312f6162436a871d131d05be0c7898b031a25ac2ff86070b2e1d0c3ae898f10fe0d0c3de4027831e06344b5802b0012008c44680010316310409b81470b4a009a0a3c18f0316262405380fe804f062c0c68001005600240118c41026e009c2c6800b07420e6c303818f028e1b3415c871d12f61b544c741478046063c0c6896b028e204494a880f10f6202c9478027096a062c4b884dd0bd217bc0cb816f070602ca0cbc18b031e021c4b84027800206340c5802b0012008c6208135026e063c4b8896b111a312430685ff0322181c62985011312169426a8147102623f40668591004e02240458979130e07c4211807e819b1d0c3ae898f015f0d0c3c1402783160634000802b0012008c62081370b1e04d40c789710bfe06441c98c110136026423e80af0f56324a011c02b111a008c01340af831e062c4b8839310162044947929502de02fc2e8898d13221a443b38a7c804f063c0c58971031a25ac0008191015e04d44c08119177e009c00c808712ea31a460a8c0701f902be000800b0012063c0c58971031a25ac05781371316046c5df80010322062c00c808718d221f460a40af831e06344b583a103160e6c07f80fd014e26240668c8f12f5008e4468023004a2f32011c0010056002c0048939032e25f406480c7077a2174432886711aa20840cf833f031e062c018802b01fa0aec07f8009001600041d0839b0046021c00e8a1b1786110c15940238a1600c45d1825105da06440c58181176e02bc04d87e30fce0f5422f87d90716042c2a2802300422f44299848317d62f8c3ce870e80470f8401149b78c4a1cd432b497d800200ac0058009032e00c449c888d12fa26dc306818b031a181c0c780ff08862f0c52c827313a2032c4f685010a5200845e84a598316063c07f818d134a17fc0c88607026a27645df811f13de021c0108bb717a2026c29484790b2525f61d0818d073625f45e449c9841a067a4dbc18b031e03f20cbc9390742062c0c683a5031e30044db81e5032e2722506c6bd04fd27260c6818b134a24e41d08191073602644e480890886307c4bec2b30516274249cc3a10322062c0c683a5031e2f0401880fd127226944db81e5038202644be89c89273063c0c58bc101fa00c41d08191074a031c49c8a59143607940e08099154625f60448c189273063c0c580fd074206341cd83a50566110c13981e5026a2974506811918cd00ae4be80010322062c0c780fd17fa2fe45d8801700562fcc49c8c07838202625fec97d004a2ec24bec1910316063c492897117f2301c5fe897d12f207044ba80271761324e1b48990980f062c0c78c069803032406386aa97fb00040c8818b1801029e3068607014d2fe65fc8bfc980f0aec07e47658eca1eaa600c223011202645f94bf980322ec25fac3a1074a003c0f2488d80020e840c8818b031a0e940c78013001a2ec4446892b134a25ac01889b701fa07940e0809919262722446c00d17620e4c1d283a10736004c5fc888d039607346038bfc911b00340088bf5002600041d0819103160e6c1d2818f1802031c07e888d056624fc50d8a5903ca070404c8aa3192702245f9488d801a2ec400c888c98030034008801307420e940c789751802110c0f24c07801a0e4c1d283a10736004c5fc80110376000c30686111926074c60386270caa195c0e281c71936300416c8b130d7a1a2c3114c0197ea0e4c1d283a107362fe40c782b318020a2c4bd4c9b97ea0e840c8839b018e00c444682b3127d324e5fa83a10736063c4ba80c7111a0acc52c4c8f84e60aca645c3f507de2f42644c2fb05e6071a63ec7f524de034c01683bc98ef15b425e4c71808605cc57c8c61826a16cc0984c5d84a6)))) (q (q (ReplayFast.packedGroup 6 0xc4128814d02190b1e303839b031a02ac500878d0f261ae40c589ad06ba243429c8611074a27fc163923913fa0e243ac84930662274c3768622892706340c8892f093a094c2a282f10f721b342ff81810726145447488cb185a1bfc3d686710d510ea645981e6871306340558a010c0e0e6c126c78d0f261ae412642c7831a181c1cd878d0f261ae44868227049b19b43bb42278bfe0e4c3ac8831102d02ae0c5818d135a0d740c8892f0a7218443bc8337058e27fc1c48771015618cc113824d0492094c4e089cb13fa1a3c13042278ef21dc42a282f10f6e06340c8892f031626b42ff81810726145428b88e91106232c1d487310dfe1eb433886f723ce27f4346868f13ee272c2e7808b08d6008411340ab8ef20bc42a283890ee21edc0c68191125e17fc0c08611074a0e4c91c89fd04a6127428a88e901561cc48f386ff0ce21eb2055c8ff031a0e94308923913fa1de4058818b0c0e18d44f787810f0a1cb436785a71a4227e405586bf078248343ba438981623492163c77901620b1c185c7711a490b1e3bc860d0bfe0e841c982c70f5a1ea439e86650d721dd2163c18b031e0c2a058c5ff03160e4c0c7874301621ea4163830b8e2e1c5408142c78162181c1cd87430f1a062c0c682c70616047c08e874d13650c2e3a185ff07261ea437f87ab0322063433d830b09260e2408d8929093a12444f1868d13b5124e1c2854505e2181c1cd87430f1a0f343db85670abe06440c0818d0c220e9424988a10c66239c91c872f0efa19f42e5811b1252094c4f145cb8322062c499825314610c2e3a183850bfe0e4c3d586710f521bfc2e5830a8cf7062c0c68a33023627921e6c18b031a0f322e5c191031a0e2408d83651252271c24e868f13c50e260c8818b126612742488a310d1a28a21c2c18b031a063c4b4811b12dd0c2e1c183850ace157c0c58181031a18441d285450926228431988c924721aa4518811b13c50b1e3a185ff072602c43d586710c0e0e6c3c681910316060430883a5031e0b1c91c867b061628bc4a28b1b13062c6458b87b706860bc42a28253093a0e243ea88030a2a0594186c0bf02820422185c19103160604185830d0a7204645268a4f126e172c525467b832206040c6818f13c228044ff892f12da27f4185830d0b971edc1788253093a14541c4c8cb0d510b1e3a185ff072602c43d486ff0f56181c1cd878d031606343198389061e0c2c186867b058e27fc08c8a4c858f14e437f8191030206343dc82f10a8a1cc446e88e511d22dac4a085150e02124c3a281190b9e172c49789f713f60b1c12486970e3e27123a2c6710322062c49b8c5d0492292c3478a168e0319c40c8818b0dee046449b8c5d0922292c3468a408def19c40c8818d125e317424889fd0d1a27da33dc60707361d0c3c6818b031a192c4868a010ef6347433488308c9704642d58a4e8a73062c0c6818f12e604644b644938f720bc42a284930e610e263388191031606040c6818f145e251458d89e113062c643db85ab05e2151439888e511ce250462e8b170d1a2c1c2e78491114102c6303839b0e861e340c8818b0302063430883a5031e091c3da87490e8e28bc4a28b1b13c2260c2e885ab0cf61c04126825304a2092429c8b1714be1bdc13092390c9619343488b1915f62c1c2a280330936022c4288389252a05040584701831a2784303839b0e861e3458d85ab0686062c51785d106d2063c4c18191128a1ed40c08611074a1f5c1c58515120e1e8c37f87e9162e48e43808b190c922bec24d85430cf91c060c689e10c0e0e6c3a1878d163616ac3a2818b145e17440c78983032225143da81810e02151458788a10936124457d8841160e0f8c67047e983021454465818f130606444a2860d0742127462e867d0c66151439f8b188faf062c51785d106d2063c4c18191128a1ed430683a103020bb417282f105d2297c56d8b19158e1f2458b849d0fae1cfc27c86ff0e322c343d18b0f0a6e233a3ebc6330c9e05ac57d88c90a8622823e4c611074a192c91c467b8c0e0e6c3a1878d0316063412387490e8e278458d85ab145e17441b4818f130606444a287b50bfe060430883a50ce21ac458b867b093a19e437b8b070f921214245808501ee14ec2a18b0f07c62bea05ac0b5252a1f5a3e4c60707361d0c3c687490e8e18441d286710d622c5c33c87950c0e0e6c3a1878d0e921d1c58386110bfe1f24246823519c2008464f47c983160e941c9818f08f20914690874f8a660b840814749831606343a787490fd11d1e0c5818d0e8e0f363e48a348747113400683cd08662f2c1d183d2925719b436285890d5a29ec3bb49258a262a5243bc661061e15bc477879510ed24866058198923f0954110490392063d3426b90289207135426c8f44911b0c54140487f86260a0243dc80f1919219e17e80e110bb154c08a482d846a071240cc6690d39205e3d48ae30f59204e3378a8489f30bfc374874084bf097c06144f389e613e40cc48118cd208f4105480f87d21284924480b8866127c21a47f3864e012400782a104f60a0430e8619186a08240db825506e6085c49d40d18002496202cc05901a11f8e26b83bd10c246b41f047bd864e255a2f2c5e50f511e761d888910b161874265471d847208ac06b4451801a1142387c6f305fe1bea36ac28105e6) (ReplayFast.packedGroup 6 0x224058830a811306440c6805d023624a40c58611074a022c4f186b10b4e1a344e3809f011230c2045c18d00ba046c485818b031e022c05580b50cf502ae0c8818d023624a44e3849d0f76171c1c281810a8a02ac41a928f189502ae0c6839b0c0e167c4f381430f19022e055805d023617fc0c6839301161eb43d586ff0d7e03dc33d81030b3e279c0a1c7590285040e02e83850a8a0bc40c8818d023624a424e87bb0b8e06041cd86071142239c39786cd0f26173207bc18d0236242c0c5818f016b0ea40a68102811706440c6811b125212743dd890b0b8e0e140c086710d2a1a5c4ed808b028602d433d814d13be14ec07b40b58a8a02d20a1c18d12160e6c303859f0b3a279c4ee80c9858a1e4a05ac191031a24a424e82530f7618340c08611114220d4464888102d611ac319863507b2103c4ec40ab8322063402e811b1252242c1c2818b07060da40b2836506c2091c4e389d50b4e0ea44f1867b093a009462a405d831606340558a2f00ba2c5c05a836906ca091c2d38aa6816b063405589e1031628bc48a8611074a017458b86b1247202fc33b83430b5619c40c78983016a2c642a282f1019206444a280b10302050c12385d10f42241448388a10a2a12441248b070d222a9a0a1c611074a1ac40c88945031628bc0c085a70d1a2a9c58382490b9e124433e40bf8736181c339405d831e02ac4c180b51632151417880c9122a06344f08191128a062c51781810736181c129849d00ba19dc3c687930d72050c05f833b158e05163769204828724540c78983032225140c58a2f031a0da40b2836506c2091c62a8aa715b6089c0188c3314bd02fe05f849d04a619f41c58143254a042205fc253017d0176129854505e20d0c02e80bf82d2059c1c583d5254a0c3202ec3430b561274129854505e219f42fa81650faa02fc0a0805c816b03240558915031e260c0c689e1032225140c58a2f016218341d081810736181c16380b505da0b941748a5f15b62b1c3e483a9162e091c24e85d1028a1e4c39e87bf0cee1bfc57d85ab0a8610620a2c18f130606344f0818b145e060436686e90dc62c3433b85a50a7e2b32064c0ab122a062c51780b1031a0e6c3088607074a1eec3da87b7175a2c5c12386770eb2191c91c40b581560cd416380b5031e260c0c689e1032225140c58a2f016206041cd8607071648cc952927b0192297c01882e7161a05143c9867706b316ac09740c981560cd416380b50162032219ac915031628bc0c6836906c2091c1d48ada858f063405589e1031628bc1cd860706760d0c563868b0ced03260c78983031a27840c88945031628bc3068181071648cc952927b05262bec3df8145161a14fc064810885274a941ea85430925051636686e10cee16ac3c140b583222514128825314be1f2458b40ab816206440c58181031a14e40558119066a244449b80b50bd217c42f6853f0a76150c2a28a47149228e45268145029a091c14982c70a2a09441298a0f0a2e292a163c60d03160bb41748a0f143a1ba43df42938c1a0e840c5890711fe1e7c37f873d0d9a1b842af414d8c1a17fc1d083930e2a1cfc40b873c828b062c488818d06b20d7c51083a9048d02d60c580ab0232064449b8911066a14e405883a1030206341cd8145141e00c412882ed0526091c05a8a4b0f7612740a6835914420ea45268637058e4ad405b80c5018e1f9c50e921f0cfe1ccc0ea86cd03260ae2163c2ed04a200c40c5818d07360e940278051028202a408682210ffe064c41481d4829b0bb41288031071605341ea835c816b06440c58937030218441d286b10d1a169c520809f142e1244220835b174a02d2149c53905da06440c58119126e09440188335030218441d287b506be053428a838b0282241c1ea80b70bd612743d08a4b0ce21ac20a2c18b015604640c88937122214e40588181031a0e6c30382c705260e0417282f105d228845268a1d0f92292c24e83a9048e051437f8719149217243cf89051142192c345c6e30f2505160c5818d023224441d48247032224dc24e83350c1a0e840c081450e7e2c4c3258a4f0ee218cc3668d2f0f0623ec47e894111421e6c62e43a98c1a17fc1d083930e2e1cfc40b8b12852702ac08c818b122202c40c6829306b60d641af8a171442091c0e083a90d161a5434785ff07420e4c3d482e30d8e1dd2347c7a51a491a2e2ff83930d150ea60e083a10736181c1d2878d0f261d6411383a88d171eb43d586bf0b9b19b43ba45a78c220e9434786b0852702ac08c82c70322062c49b80b1030206341cd86110c0e0e94149824904a6285c525868b0d62145c33886910d1e28e4520824715e6126c2e6878d0f42192c467455f8f06293a149c0ab0232062c1498a1d0a72064449b8181058e0cd495d87d90a2a23fc1cd86070abe1e4c3778567148d0a4e0c080ab02320b1c19a92bb0fb214e406382930219159e06480250219157e05581190162062c325812f149d145e30883a50c9a48e2249c03309360e26086835d828202da163c18b0f761ee452587c914990a4e055818b023214e40c88025126d02ae29c83a10322062c0c0818d0736181c1d2818f135a24bc1ae80ab14021e4c36682c70dc61b844e980ef13f20cc417480cb0a7e2e9c0a689b90f9227f412992bb0fb2482408682930066064c53989ee829b)) (q (ReplayFast.packedGroup 6 0x2d120b5c207186609fa0b4c3f50779059e0e381c903b2075c5a94165809a10ca0a6c355028b16dc3c641438c5a0abc0d9412f8cda2842093cc8904fd0436301860909420f4c1e8862b0a05040e2cd85f70b3103de17081c881971b0c16d827e81931af437c40c78232274a05fc7750ee21afc53d40b7909223fa05ac75714cd02c632f8126815f1b0429584ca815711f41bf409f8f2a1c42012c18b031a04e40128c74811b184430383b1075a114a045c6250e6a1942044c2370389017631287350ca5014e100841e806715a48b740318042306a012c0b10736181c02987930616063402e8025023e062c08e860707361e4c4d983370b3e00cc0c88927006226bc24e87bb01620604044884524f61e12044c18d031624240c789670a7615144d5814d1361014e019818d00ba009408f8191031604744938031135e127412987bb1212063c4b380b103021b3402989b30b3e0cdc3c188fd114214fc29d8545135226ac4d886e9029a267c12382e90be5014e0c6805d004a047c0c5811d12120e6c303878d0d720514303839b0f1a0174012811f023a027c0c6818b133e181c1cd878d1212063c4b38759058a26a407780cb18b500ce02e8025023e06340c5811d1212063c4b385ff0736181c1c985c10b8a15942b185c31356091c4d380330f5a1eac38f871b01ee268433586230eea1e4c37586ed1352267c077827d019609ac6234033831a0174012811d023e062c484839b0c0e00cc19b83311366267c3c986ed0c0900ce012805d023e04740c5818d0b8a091c2e189a70d2e26741ad86930ce2063c4b389090b8226ac0a689b105e206444938031135e127412980b10302479c31a89a507c603243d98ced03920084657403180ba009408e811f0316063430883a50d6200c42e285c3048e1a344d3403180ba009408f811d0112014c0c5818d121218441d286b1247202fc4d983370b3e1edc3198191124e063c4b380b10c1a0e840c088a10bea213447e882b100621ac3c186cd0062269401983f7076a022c4d8873d17de1e943b8408b8d9a062c0c7818d12ce183430382f10d9e043493c89a880631b34044818b031a242430883a50d6248e405f89b30c660644493818f12ce0e841cd80ab0a2e26c44cc82f10da200c412881d5133e04340c980c5057102260c5818f031a259c2a18545134a02ac4d84053804a062c02e811f023a06344848611074a1ac491c80bf13660cdc3db86710322249c0c78967016206042f584910936269c4d280af0d2202ac123899d13620d7c12482f1169d009602e80b10322062c0c0818d0736184430383a5070a022448789a3126602dc045867b05e200942f5849d092228c451486b1015e1a4436f8671048e28541e6836704920d0c5a7402580ba0e14045867b0a8a0bc405b818b031a02244d185a1032224cc05881810c220e9401282470b8a22842fa89050faa200c02986b10ce21e841c18493018e289401885171415014e02e8385011619ec2a281810316063404489a30b4202dc01282470b8a04ba012c05d070a022c33d854505e202dc0c5818d0112268c2d081911266060430883a5016a17d402986b10049014e05b805d070a022c33d85450316063404489a30b42060405a85f510061f5445088e705e20644499890f0c220e940818a29028648e42d38633017e285439983cd049202343678493016628ac0298a248287062c04480b700ba0e14045867b0a8a06344d185a1030202d4097c5f505e206440128932820702dc02e8385011619ec2a2818b031a02244d185a1030202d42fa82f1032224cc05780258b960094063c8030faa0e2205ac05d011619ec0c5818d0112268c2d0890f070a02c42e085650ac6170c5168a29015e28c405a80c70d26040c69280c98f4a0322081c18b07c611dc512863519e9032630685ff0736181c29a86c50eea032426440c78a8a062c0c689a3121e17fc1cd860707261eb43d586ff0e3603dc33587750c461e4c37686cd0dd628646168a2b018e486a07bc5ff0c2212142938cf0816b02240c5805d0b8628a405785cb0b8228b41c2808b0cf615141788191126606344d1890f0bfe0e6c3088607072618cc05a87ad0f561bfc38d873111ce0a4c51283e3176a19ac41887930ee902d63198089031628c402e818d134616840c88933121e02c433880bf18ba0f3442d88c0815f18441d2868d0d61022e05b818b0112243c02e818d015e02d404585c10b8a28b40a68246816f062c044890f016206341cd86110c0e0e943dd87b50f6e2eb45188247146a48e41138792816b062c044818d1346243c02e8385016218341d0853f0a76150c5158a2d144a053412380ab0b96014c05a873f0e8213e438c86e11432287c1e6833d018e0ba41b18892816b02ac2e5818b1462243c0a680af032224cc2ff839b0c22181c319864f141600c405b83d5119205ac338867914520f8c242866f15e62fba029c18b032224cc0c689a30c22181c027805305d6289a055c611074a02aa057c18b032224cc30883a5093a126c5188a250157192491c408b80ba062c0c68089134616840c088a10bea23f4401805d0316063404489a30b420e14058839b0c0e022c3668793025e0f32045c18b032224cc0c689a30736181c0578a350f261b843718a2b14320ba42b340898112181c1cd824d0115027e3368af28117) (q (ReplayFast.packedGroup 6 0x3aba4baceb1002e369a4b9c0171d85053637c814d0de925c61ff86b092df035c38e8323040525b618c821b040525ae363920492d32d440ed81b716f606d24b3cc890069254633688b291431c9439088a12491253e1b887ac8b7716ec22e46df9572086436f494d8906090c5d58a9c85ff1bec37982ff0f850f1633383c492971c842aa887a92930c3c8d04643899a190a4a2c83710aa29424a1c0171b99250676b893f802e374249dc43702c924e630c85330e4924de1bd869714f924d670280171e0d24ce00b8d7c925f12f48e383ba92570c241384929802e38a2493c4d71195247621e871b11c92456410883f0b9d244626d9196921f19843e6490d9e321894792490b83a62092484c38519120aca483d11f0c4a4492482c48108e2066247fc71b0c2920ae145882a91f715ac33088fa9083210413845c79192171a47ec66108ce45a247dc8e5236e2d048b448e9827e0352473c47f24912396330861491bb163c21948db831e0e6c0c683a1056a03ba452c3eb0906090c54e89190fce30721dcc3b90a160fa492483ed08be2292467d1b711b51bde21a86f70865141e0538506919b11e40538ade9197223c43287149193135c38b44f989ae13e40c2438b877e0e2c25d44f987da13e2460c7790cb522fe39288a186ee29f2449c51f07d1141e5e584790a0d224628f88169117136425d48878036373242dc0211f8120ae3e68c591042216a0c3c82b0f99061626b8c6a819f06140c380ce9107006c70048818ad618548b491b707be226243ed09b0c4a429205bc0b7062121ae26a85a290b7298441248518fde20da426c3530411212626b84d51f3d200e40188fe908b08dc07b48418246201c41e482b90422092414c58f08692096145819c902f186439b8720902300646f345c39042170a3ffc0a10bb216523b3c61708fa09f411e84350ece1a822e3c28b0b8d1fb6666862519a91fa60e482f503891f9e13187c88fb3006c71147d7859e07223eac6170f9f08d44da8b048f9307140e482cd03dd1efe80d81d120011ee632f879a8f6f413432f904e8f6b006c6d447a387ea074c54747a18036355a3cfc2e1038d1e6e187918a867f0cfc069478387e223da3c0c4d707791df626d91428ef70ca410447498bee180c242474789b62ba23a2c65f2245057616c872480fb135426b8f8680f301e403e85bd02b91cce10a82088e631754602472f903e1c6e9379171117e0eea38bd26f236e1c5659583bc8e23073c0e68d5e8757053c076404180820eac0cc846d086112fe30185b5097d1c0630c8617063e0a0c1b9820a8dfb10d421885d30b5e165237bc47507551bbe03c89bb01011bae41092508dc30fd437046e3a4ca05a2370c1d30d551b7e0c6819100f1125609f812088930d3c1a6844907320d3c1a684948a13151c28446d18ad61242367c1cb03391aa6301848c870b0d341a289568307060c1c2468f86e600d2346c55708211a2e00d8d5c8cff182422984be8cef0dec3914449810212ac03c43f786d6035a1d5c44907ed0ea61d483aa823b0dac324411b8c3219da063c11b018e267c08e8a1c818f047c063411b939e2b1c08d8a188cf72084111891d033919e6301821f173519de28d8c0b098d03e608780f9038e19d60e4825703dd184e3098f228ce710d440588248c970b3453b81c68c930db40e446478bee17e4284464390ca0ef231acefb0e5a3bd2309c65f1e5117ce26385f30995183e23088768c0b006c77b45f5831e063407545d18ba23a2c1458eda8be716b428445f18a3610041f4412f807e04ba2f6c19d0a23144440e45eb86f61eaa2f4c23714b5179e106830912ad1796410883f0b89174614682911cfd173e14685c48b970fc41f78d5e8b9315ac20f45c7903e20f42e2c19d03962e5413645c3907e1a022e0c2d904fd16ae16b827e8b4f190c39245a595fe23ba2d0c51b07d113e627c83e88b3b10042cdc52107d1166640f819c8acf008477b456584aa09122b1c6610939157e2d685b50865150e00c8d5c8a7f0a34355453d801203c229dc51d098d14e61f78b688a2f0ca410845158036354a24ec61524de13e424e450795ae10d226ec5890662137421a45058b5a066227cc50b148512c68c68837230d12765d483bc89370c9c14044938a0e18042824491955a107a235cf290cc63c0a227c5690cc646c2220d18d1076184a097c21b025d1066187856d234d0fde227819887a3165401243cd861e15b48dc43c588ee0f0e1f392490862065421a43ab9d0a136c78943a989aa135c74543a3a3622ba41c5c55b086e10ca1c4c215045a081a1c2c7b507890e0e02083a2870324ac124437d8c5a179a1b4c3f913e50d9e4cd81c886cb00941d5410d893e04321b1c6bb15d50d86332920686bf08cc0e240bd84be02f21aec9bf03910d6e1148992868718ac00884fd245d07ae36484ca83d307ac1cf81e8867b007c597416f8cd205ba19dc00907850cd65358a9c866319ac3f6430d808a221a185c18b0f9d0bb6022887c85d718a446642e9846e28f2173c3270ce90b960248c34858f0dec6094293876622420b2c66f02c909f60228810814f011c053426b86fa1792133c0491115094e182860e84a312c4133406d809201b2126c37116010926337853c848f155c5f842278d920a0a108c6c9050108062dc821083ab0ec437e41818d7a) (ReplayFast.packedGroup 6 0x21c2c94ba5992a32642b58c6880eb01d49434ba3802e30425cac01718450ac600782b10be92dee00b801d17850bbe1d2861124720bba234cc8b17b60fc466e42ef8c2217fc24683b50c1a10246188bdf19c234641f8846905dd13ee2ad916e89ef044427b80ec89eb13d427d81988e972194430926f107e218c30a826f0e961b6a5bcc25d03d92dae2da850296bf07640e34b558c4e195a064c2a30c5a03225a9c013160224f40dc4b4f8e7e1f0c2a884c6968b071c12b81c8968308c40e28265175501960ed8064965f098c0614b2b86e60db41c7838d05720acc35e828286eb0dd408049ef862e22724e1c9c31fb627bc88549c3938644742b78fdc938715ac2b48fe693330ec494447338c3e1cca3f8c03f0432080a3eec7dd0fe10df635e82a306f922ee1a7813087ef0bcc1fb485189b20a3c42889c28ef7136445d91968d1f0bcc3bd868f23dd0d0626c8ad524a2465c06a86db04960d04107921906b11d5626c8998825b04b43ca8754963709045cb40eb81d603c42dc815e96331af4140423b9d323bfc2b78f16845b08ec1164b17962e2c642b5856d21f52c6687f856f21e52c5e7ec8fd50ad23f4a589c669147e1a6a587cb0f1f723ec42b48fae961f48542b7856d20712c364b185e317ee0722490c92109192c1e337804d063e08cc1054b0180262de257fc04d0cde2d9a57dc6c9099119ce2af867295e7128c3488bfa884716bc211859695d70134337820695b70a8c31681b2917b14ac16d81048eab1d5447888bc90e32b6c08147d190e21f44096484d8092213409a4ae395c6419483684d91ea92b8e5718b5f1eb52b8e26d84d721292b6e2ca85af10252b5e10b829b041218741404acd8d9209fa563c6c305052ae60d98aa78c3209fa551c6c30d8e1e4254dc6c323e52a3e18f83290f510df61be8280950b1aec264425b86e6096c06b4a7f8a42045407e46738a8e19ca53dc5ad0a8e174c0cc4195832a48ba53bc43d083d29ce2b486630ea110d6405924f08690be617982f90de906561eb8195099129ae0e585ec94c3176c2454a5fa45e0f4c2a38a9a94bb0ffc5aa865094b3202c2de845c92df010c4b74041807a010250dc04514351b7e01f86de9353104c4d4497f876225fa3b3c04d0ecd137633584dc847f011411f402b8c4a00aa4b6c03d12d9261e007898681230ecc0484733807e1cca2f4c6690bd1170636085c08ef719b43bd4389807e0e2246ec04b11b920a602588288def063c0c680ed1885010602085850ded293e0a7813480831bdc2bc8040949b0ec493e4a4b875e4562359c6b30d3508b611680d69493099435a47cf861a01143e74a478f662002520c0191bd928f623b83e68faf35cc0078da2847f08d418687d7047d098625682608fab0c343ea45e789aa179a4b4c62912d128e61d8866b1521286e3368a1a946b00fc55c45e78cde179a519c04504111f5602287d4847f20b411a823f12c9179e026828d0bce0e2e4478865071528c61d892a0945f007475c4507808e141a015c6b700550ede289866108c21854521886914fe0edc5624a2d803e28ae00d8d669453005c6c64a2784a20272512c0171b95288616681c28dbf19b436f4a1f803636fa50ec0191be51a0641e8680866b0c3419a4a1b861a08d4051882d040e0c940ef893c9433223c4328a1789aa0e2a46ec66b11b920a63358828942b135c1ee4a1189ae113a11fc2df047e0722507c66f2219282e0e487230e4a17742f54a098cae09943584a01910244da4ffcf2f0cc23c2a4fec4a5017927ee35b81d4937311f44dc49f98d6e47ca4fbc6c303a90f764538a4322c20f724f9c51308c224c24f7c56d222927b600e8ed693cf410432f903a93cb1e543a849a99352198c7fe441787c2105c1df49e38cc2198c87449e18bba1e3a450c6b70e6a22824adc56b111e21e44ad49dfa35e0f824eec4af0821276e00e8d5c93b3005c70a49d5802e383a4e9c0171c191b4e33186d28cfb1a9435387990f2e19f24e8c65f1411273e75c89cb802e36c246cc65f11b122fe2ad8437117d245626a89151195271e90891c29373135c2188435086e156c4dc49c59d3a005c6c949bf930e1ebc06b49bb88ea49224dcd1c907c126d600e8e869367380400b8f02919f15a404f88cf097926c621e8e56935f21dc461816c935b42a432f90a2935717944874927851609b441f892690a3214406948db8c1a181c27f88da8893112433186612295112689b865f22650ade22482b69353198432f8fec8e1345c4384471589aa1c524d3c28d131914668ed85188da715a43698894934b007478749a3803238324d0c01d1e51267e00e8e9c933b0064700499b802e371a1e8c3930c0e0e6c19783d093330a3c1e6433f867e06724cbc01d1da5264e2ee87aa932330f4101493b89ae12ec49d83be8bcf208441f819f0bce09ba4c7c28b105a2c140e582bb0a231444412498d8bca1f32497c479249122fe1f3924907da142c4974721917e1c824a6c7350116195c1328ac89233120c48c88a5129a19341f3498b82be03ba4c4c4d1099e19f249dc55b127523668c888d9013d261e10b899692570aec4954367846e19a41b3497d8d6e25f24c1c30f04e126062b6844492ff19ac903497d8e6a1be2468d13909063c22344c6890d261adc045873511a125ee10c81b892f319b41054977803a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191418186e50aa21d02029c6630ad2014a133c2db158d02ae02380aa80df01bc12f41ff808605e45ee41ed8cc2275a0f3c17311ea064607f818f85ee04520c6cdc70036005c83f8ecd0a520fac857818d098e131430e855b24aa141c22f8ab12119063601184e709c2241492a418b875a052e315880c81d318bc38140cd8d8a130a053c46111dd02362b4841e810f15a40a5407b808e2e62018c663081900b611b8ac280531afc39240278d8e0ca414140258652089a011c5ff0c0e03a41338023004e0074010802d00520ca40128bb717a2033423c8ba6805b009c00e8023008a2eda014c18f031603a407f850b004e008400e802304ce2efc5db8bd117de033423c808708be2f545eb86631261009e07484431786008e01180e9088606440c7802d005e00a400d8019124632440c5818f01d203f404383af00460fb422182670bfe0e840c886110c0e0e940f281ed0c520f9c4b58595004a09cc13c919903aa188c00081ff0cd230ba011c191031a008c013803f001201ec0468072804f079c00b80e90886079c01882b1004e01141d780a6856303a418681e68047079c0748443058e0bbc15883af00460114053c0a7000d0b1e00b81e68563079c01880e90886009a011c1e7006203a42218023004f00646484023807e063c0c580e901fe013c1d7800700460f8c066800d0a16021c0f3844317462e541588017004d0ac61de8861235a12e45e441e78062079c1588a45001200342858bd117762f3404382c717ad079e0188bd103ce029c5da8bb6858f135c5ec40a78002062c0c780e901fa03fc04383af0322184430380cd01320f8c01180a7175609e40f881ff058e188c1e5845483cf03a41d78007008a110c0f342b18322063401f807b011a001a018c01f07b20f2415883b307920f6407484430322062c1c980310002008460d8cab019a02641cd847d08be088c65180b1195e0ca41c0403181d2110c417803087932ea4074439b8bfe06440c58611008a033404c823d09090c3622182ef8032306a0f3cb7b176d03a665e81e701d2021c67042c7832206343bf89eb128e014454942c5851614420f3c0e904d20e840c58393031e03fc07e852b05c60c345d84171879213220a3c663231503a60b880e9058a051c5d640e9858e0b140f3817104d2062c0c780e901fa0b84177839b0022236a1cdc3a107360e941c991fc85df05c416380e9058a062c0c780fd05c2008437b8beb18850b1e0b881e7058a051c0108ca6858b05c41ec82b083cf05c41ec82b103ce051c0b88bad0316063c07e80ff0a160aec02485f483cf079c1d682690589079e0b883d905621844306817107b210ac20386cd0bfe0e840c58607074a063c07e80ff05c21c6438f82c70c2e186c31681e7247211a41e88007149a164c012804503fa121c17743d18322063c0c6839b0c22181c1d28023009e005422e8221018a1dfc5938985164a299431b884e85df1a741778cd0858f09a41e8897f0316063c07e82e1058d10ae0c5818f01fa0b8413483d10c4a1ae40ea82c78bfe181c2c980250612063c0c580ff0a1603f415d8171178200845d291a6856318342ff818b031e2d820b8cce117c6340c0c5818f01fa03fc15d850b02e20b1c6688be31a060ac40c5818f01fa03fc28582bb02e20b1c3a78c5b09ae12e4442888f22c220fc1388309004a1d6c215843e8eb717fc30380490b251d3e15d83af04d2001c2fa83d10e9e00945d5855b014e19ac25e88b3111e20fc136875b1822005c5dd475b8516321a3a7c2bb0d9a1834308830904e2254404a883d106e18948db918d09720054027841100461d3c6248c81179a242c3f6474f89ae2eec1fa8c568beb062c0c685f4858f0ebc134818b031a0b1447182c70beb04d45738136858f0ebc162862b0c22181c000804b08b20f5a0b8c18f031603fc28580fd057609a40b8874f075e0ac45f18d030c1a17fc1d0818d0736184430384cd0a022f9c25c862b050a223c41f82710612009416288e3026a31c45ef804b0d721fec3ad86650dea122c3b9873e858b2f6c1e842b197c6340c134860d03160634308818f120e0ebc0b880fd01fe1d3c15d850b0562133427e8be709720a1444785f5107e00041388309026a2eac1e88a390cd61ae420882c5147a07ea158c3af056209a42ff818b031a18441d2818f01da03bc0008011050a09b441e91b7097a156c09b83d1012a19b435c86250dda2e6c3e482c70ed9241e5f182b10c1a17fc0c5818d031e320c48380ef148a0a1407e853517a20aec17085ed039a3242483cbe30d9a340c30685ff031618440c784cd09fa331c5f485f5148a03f4285853508121c645ec82e108d2322c5fa89070cad2f8e6818269031a063c5f188db002203b45f5c5f517d313341428be78316063c07e80ff0576142c5a44be384d206440c58be3189a05c45dd801705da30425f1cd0304d203a46738171061a2f9c00b8c3681d3062c0c780fd01d203fa5efc04907a1236e306860709fe06340c780ed001e236a5edc62b01290f462ff83d09793006464c4bc18316063c07e80ff05c214cc64c802119b52eae00085ff031606343038025026a164a343c7230d0e19425d4c18b031e2eaa3a7c18b031e1d3a234cba908d2331a5dac01717bd2ec600f801b176d2eb60108c9897570b6c07e4ba988d233341f98bcc974f) (ReplayFast.packedGroup 6 0x34457c83490261184633186108e831ebc16b82a10c9111fe08087a70e4911be23f846e8dbf0a9406545ab854216aa34ac5d30b2d0d1e120880106ee072218bc3af23a50c560ec82cf038509ae01f80dd0dbd02e601d80b884631b141d991ec82bb0b5c0ae826b06f62c9411880d7068e254418a8aa703710c56592826b02ba08c44a8837b01ae0d1c55c869504860c545ba8317000606a48ee896082bb0dec5518b2516161eac4c987910bf20b640ae8b8f03021d02585c32904d70dec1358aa3161509ae476837b164a08c406b829b0b560dec361826b12c31ea42ee8960964b0b245af4abd852a00d2509c66114251d962ec8bf68d271b1c55e429785960a5c13d4641808e19022d6c5270aa7132c22ac4c72492203c2ea85ad181606621b8c61d24921ca42f083710d261d9207ac5570aa6182430080f508a90fde1a283f695ff175424f819895f7084c06b837106f6082a4b8c5550e79218632b89710ca517d62ed85f48e0b13545f0828d077a232c430883f10c609b438286d8929b1cd431286b70e420f8c4a649458e6a1adc4be85b70de90e761b581b9036e0bd41ce48f9851e251459b4889911221cc47c4abd865214ee1408abd050513d653a877307fa176c27a44e589ca14ea3cec5df0bc61e72573c13d026e0d2455b4adf8e5a309223bc47707252b1e2338661087a107255ec2f30492255c57a8034856b0bcc171838d056909d6139827503f52aee16a831f04f52a7630f861b0412081c0dc8ab304ae2542475c43d11d513d600883d3245e127c27a441187d203fc088841094f72fdc0824a558132248c05040f981f20fbc5ab40f994aa3f7a078c4c701db03e407880ed191229ea549c04d07a129ee1a782b494cb01245f2858d00da0cb4100813a940f0124104820706460c645034a5f859a035a523c04b0b1e2af251ec3ef07ea37ba13cc6190a5609e43e04a078452035a4f5cb330db1262e60680ec918b08dc52388428a7b14f44c548bd8b1213220f5c1eb185222f243cc28304f6187418682088dab0a0436a803490b71b1c024925f09e6126a0a4c34506d60522425c7a50cca1a6a228c6090a960fa4246425187fa1dcc53a859d0bb611b41e5819908960f3a0c6c5d50915051e197836d040d04862738a45098a2bec46286030c0217dc22f83e3147a11441eb84c90f8a27ac000861d0d8a1aec36084330e92121c090823d0c060f8c2fb8749090e051c0c6825101861a6c1c887a8831b0f8c04c817310b63f82090c121028f2a7c54e82431721048609080211096006c0c68dc31b66051c6ce4121824221e45034147861e051a503d0c3140e433a43cca4114be21e447780191bf5297e41f80191bf21b9459b4121a0e63d5c82b8e5120fe0504187856f11de2a840904a3d89ce28f2522c3cf147b1864264442f885a10bc30b800107ad28d631391ab032e0c0c5378a7493d7103c1e749d78a9206624dfc34b01ad008e01181808f63247c34c44f18d7613c42634405880a1ec24c2c529098925fe2ec817e92df04540cc82f70bb604124b4c199080e213a068c0d124a501be255806e92cf1564182873c92cb07241bc8c8901fa04142a68115054203e24a8c34506da035a324c1b9036e09ec324839c8bff0dcc2ff494780920d9a49ec66f10521a642c7832d017d24c61ad80d706461412491c4a5165d24861cc838d0412080c3348244892301140bd8173012e082c52d832e878b202c29483c508f211d4262855f0921241e2508198920b42740e9900c91b7236c6d9490382e603f246dcdc3051a3672463c54b02011efe3df81cd03a6416a459cdc907de372a1f9c3f307ea42d2427c52f249111be237819886eb0dd40bf484d9206408c82384db1e91212679e828b1f991fce00c86e48fdb3de44248f968fa33b1c00b8dbe8eff00746b0475b82e604d23a7c01109de0652398c3b30d820b8429587c10202041426580df25011c7e2ea9248831f03fc0828553031d1c760b980fe83d722f42958267026607aa339d255190a14a4041859d0baa19cc4078575033117ae17085330bd51c66024804516e91c0e18c884c8bd749241f481c9038e17ac43d864f005224dc39345eb8bf2155401487270d2e17aa37bc65f08ce1f4421046e58d3a367c6d6828f1ad51a7634e8dd5052235ba34ec28d051635fa347c49f08060f4a339c4c70e62132a322c6bb09da065231bc39705f603aa2a3c5470a6918462b491688c1b19ac2834195832a131a303c28304fe04741a280d685631864642852905610df662284c68047008c1be4195804606522ffc02312cd08b6011822c8beb008c52f44f5804613d212dc02304b514460118672886b008c21a450580462bfa279c0230d1d13760118a7a87ef008c1fb44c380462d4a248c02312410106011804088d3008c4df4443804625a21b3c02306cd10fe011896e8857008c51a43c380460f0a203c02312090f4601184dc878b008c1e243cb804613ca0b3c02302cd0e0e01183828793008c3f9421d804608721d3c02316cd0e96011871c8743008c4b2439d804624f21cdc02315750e5601188c686d3008c1b4439380462b7a1aec02306b900d601180348107008c041438180460e9a186c02307390bbe01183948333008c0cc40d78046035a163c4d509210ac601192490baa203c263811b0a0909e617081c70e4a)) (q (ReplayFast.packedGroup 6 0x64408245178c5e309a1e0c999094e0f041fd8517098927be23684ef0b5e175492249998b5e16d4262406b84c612ac03580c28c8f3e2c79a830f1ed511b627784c4889b132c26286bb0c8d10be226804b13322b9a1f1c42f0a46146c0f2846d07c62ae42b88a44885f2a1c291851b03ca2ae42b8842e885b2d7c2b8842c920f00344f74775960e035a17fc62b0d760bfc2d88a848edb180c3048503093d1d6633685cd0eea1db224fc3f9079e127c543473b962a1dd457646518a5a2e9224ac3fd0c4e1942225cb5f0a9606642ed852d0ee61cea079c49501e50f4e0f284e70eb2241c1e9417187fa05c20f2c44b03c930a60e78bdc984b204c2e08164983b04840cc4bcf80862f3c2144a498ee6167420349f1901e27c41f44697802e389a0e8c69703a230740e990668fdb193452445718afa15c23bec0171b1515863f6856121fa1364881456189ae1df208cc0a902321582611c64b01ad29b65368ebc983f00747924c1d839a07425f2cbe51d65306e00b8d9c983300747734b6b9bc62b7e00b8ee693e310040cc422186e60dac1c8838d0442080a0ebc1d703b2035a452c8a512cf0ff448b4955839620b2470cadf16422382178c2a51631042e178810a918f259c463405780ae3c92496c0171c09015e00b8e2280ab48bc5b583d280a30144496805513e10146028805712a91ffe0658267052a0c7c06b40ab808e01ec055847d0b5e10a43ff4c158032372220dc90d087a106a607c313181d304e30b869b103230462f087a8981f0d34102471f84520c4c06b45518aa22162297c52f0e3d24e616d8938981b008473349399516094c49c490d921a3512603c3050cb5243600b801912192bbe28588f493d3144c4f447b38f662bbc9244c0188c610925fec7150c290f7626a83dc921b395c3ea8e3890fb21f4486801717f921f660087d510f9300600c8bfd9c46189470b4bf985ae049a5fac4d70ad6472a4dfc6190c2e012438084ea8f0b1e1413f436d86da26fa5f9c21b007e24821aac355123d00d617e803480b31fdc0a0805897e337bc00b8ef2896312c45d14bef8c5a49b2527c03d149d27be1d892908e5b0b6409346078e5a317a093cb450c32049c30347e593de1f9416480d697d7005c75445a187f616825f4d01117cf00646d84be5802e36a24cbc99720b1246e56a891b15292f8e00b8db291270fec4494b6d86022db25f0cbe121c215bc8684be18ad615b486c47f38fe631625efc0191c452f7616182c497b33bdc5ebc0171be52f5671089ab1c012f4600b8f2494d70aec5354bcd802e38025e4c0171bb52f0e15d82c49783005c6f14bbf803237a25ddc56b11f92a36546888a976f15ac4454bb58466035a5d8c0171dd52eb614f816694132bdc3d54651941219425d5c39f072e08840a3c147041115c62b8819897470a344824a7f8dea1bec2a88c0e8f0b1b9c141474d94fe041205bc74d016e1e1212cc25504b201e25b3c03b12f204bc1d24afb85c20412482c1d303391e4e2d887928d0f185c34346cd8d9a2e8a037c66900dd15560c9890488a3155422848b3842e2bea135c00b04d500ce331803287e70fcc45941ff8bf607fa557c663155d279632f89e4953b001454e42518c4e0942261c62f098511a60078468884b198c2124aff96ce2bfa53ec00914f925163128944917b1b1445e44f58c4e13d2589c2291625108e2ea842295af0c4c56b497d8c4a25f257fc5af15fd0e26334838886170cd4185446986b611a2379c7350d6e1894379835112f91d0639285dd0e45087606b821d03c203a22d5c7410c3216aa5d4c3ad23892e9e12c85fd048907a60f781e905ea07225d2c51f03312e8e5b084d909b642e218ec7890639253e00e9086906b10f471c45198a3220d21b7c5d906de04cc0bf47758bba253a36ac7750bae1dba34bc1d11bc2073c6da45c18baa15dc23681988a2f16040cc42278b820b641134025804a13cc28b44eb80920c9c17286d504110dc61d782db0d86099c1b88622859f15d427584c4805330e461f853305c203dc3cf81050c9e0de4393869700510a7e16f82cf01ad0a6614c829f01ad1d663358589085904b632f812c816b1d6405a4715a4de46dc38a4b998d82132a4e3c56d138e3082192c32501ad01be11e8045040e01bc04e4b95864e09ea5c8c0dd03712dee1cb821b140d1d06007874092cb0b5c5a2896501ad29f60a79222805330fc299802914fa1c9a5bac0ab0ed209f22fac3fd0be91916315864494cb0ecc0248a65000d2d9e2fc860118a10c7618e876e8ab3047406b41d19b4240940e89002860b1564182873e920b2d9c4828dc096cf07340e78e18891f123c8044b619ede3dcc26a8f6896a7004c22146578d920b5c5a9426584ca0662223c47107f20f92132c5f90bf60e043628b6083cb111c0cc40df85c21c9408080df0f4d022e39a86170116195c13281e48b5b1b042d64b618a4a132a4ccc01113312a162768a8496bf11b45434b578302303c0644b5384fe089e11386e7868a04745a286e69667189c3a7463d829e18f2593c04707a12c2e294818f10b12ae629184e703312a9e5998a509547112c223847506d2224c0cc46e79912035a250c6170c3a1be204dc4a1095e026a347c6190e4a1b9c13f45f58c4e0fa41f3868f0c4e17d20b8c62b09da1aec1e78171245d258630c84c68f23) (ReplayFast.packedGroup 6 0xc3423082d71fa23f3c7e28fcb084a3f1a230cb051fd2316c41681cb008a0cd411a84fb05ae3f447e78fc51f961f3c230861d166619ec4c88f330522156c5428fcc861b3ee47db8fa91f6a3eb4169842501ae3ec41898211061a080a27dcfe914ea17d43b985db000200341b389e109f63f447e78d891c8e3f2c3ca851b082a087c2458e9302e22ffc25280a5183a257a28dc82d160a11c459780fb05d913ee5948c54894731247e2440f881e017c49c8fe9094613ec330851b0ab20a3400b8a6b18d9156633687fb1fed146e33687cf0ff63a845688e9e89f724e402f866d0ff6103c3e784a309ef13bc00b89a71b2d13be4d38ea0894f005c6c744a3927216ec7e44415946a29d42fa8773094600042ed83670915103e49c866d0f9e16f21a1c735141503c607b82e1187e29142f18c0281db004407884ef0c321f14076843709f611b2031c62b00220d0c27e8ba907ae129c2078601022213dc4c5815500c505c60b8851a881b21244c643df83a6061a078c011166613bc07843b796da07ba02fcc8d00bd0d9626686f2807700ec94b405f80be24e42f58fe080bf1b3c20687ed1fae3fa402f83651ffe3fa42b486630c2a45a48db83df18c50d9644a872e80bf24e47f4805f185d08be1178a9880bf1ca42dd85130c2a21a48db83b7166a31ec25e84cd0ab6017c7fa8fc91fee0d947f9405f87de305c20a805e86cb1ae43128a9f131a0a1437c86fb0e721e242ac83648e531ca419a8c5c8fdb3104206cfe1081a3f5a3d9c1cb13211eae11b87ab1085158e233861082d3135c0b4440d8d9e271449c8fe91936316c2b18669046e210c04487b305d21a6c22f87ed07d2142c2068c9299370cd42b149918f8e229c184918d1321158e62d85631fe9324e75280171b35315656e859d05ae23cc5a287850466045438f80d7053a09ea4e2c9390cda1f3c4e24563875e158c26b86150e3610f462a46cf9fde1b3c647c27912712bf614589aa91db0b6401342798a5609e2367c6cf1fdd16ee36382d70b7623b2367cfd7191e3fa43678c9318b624e46268afd0c3a1f3a64cc8c50cd20224421823707d21fb464ac7b30d351f9e17682350fce20b2462c66911892fb600f8ea495fb14a45848bed101e0c2c0448411048e03fa048c7d5012115ce2b98afc99271b146268c8e9893007c7494ad1851a29ae0448a6b10851b9e3738fac8d9f1b3c647472f8036366a367cfef1ff23f5c49c8ad11f663fa462d8c490cae1b3c7fb8fc91fea0a341b38089007e072c726819d087a1cba367cfe91892195c62d87cd10423fec7fb86cf1f912fb629492551612203c0c683ed17d91b3e05a828d0d9d28a65148e96992331747f04ad195a2323e7f08c8d8036364a645c5c30f9913ce2798026990f1184308481b90362e8a394c6611fe91a3e410890e8d131a3c394402b87fa00aa2d3c7350d6e1a242d34c83851a13548dc46898d6e31143448c3e8b4f30fc299872086e30a2c13642db8d860b6c2998c390b4e0dc2640c53310f51a3e29982db0d1e0dc2525c009149525ae4b5802698eb00444f7d17d07ad1a561fe8b0889db109479d4423885a0eb429489ef24a905c61fe862709da05c43b98423079d1096230842485ff13b41b18a8505fe1a52639cfc500363622636c6611b29146e28d8362967f184422f8b3f18c52256331889498cf319c1f44c69887a1c6a633c50b18c52256289889498bf156c0734c5d803e3a7262dc6631ff5315e21e8ae898ab3ce40398e4c98a70c24106820497db31ac2668984973314a422a496b8d8e13cc002896a89e70ca4279828096ab1b146264b499d22005c6c34ad181063fba49ccd9300323f023d5c7b3038a2c4c0f4478581fa2b44080415d83921b0c0ae8bec8a5b1cd435b862714ea065c52e84970a5a077433b83cb0de5065e3b981c515e6065a396c72d23b919de14f80d70cee0722343c6c305b21e122ccc4d5051a1c5c2cc40b5838a071c11182bb0162230c46c408b8612099a015c3ad0d6e1cd4418808b16aa0e3c17a82fb0e821c8c343802b016a1eaa3b1c3fd18711ca6299893906e1175e1458b4884f31b041d987c105c209e45cc87290c46175c3b18c048f0749943c14527801e0a841ce4523839a061a159c6f3056625f228dc5270a46146c31584ed05fe127c0cc44558d7611540734c518d92313629485529897004c2fa467b8cbe02c433d87cc98931aec339439d959a0e741084c4785ae0602622c625084d310e266855b13092fee0e28bfb00b9310600d8d848dcf007c74745bd9d1e005c6c245bb8dce09fa22cc32904cd10d6219880b0b750cfe145833e82bf1b1422e845909da138433584350bdd018e2de806302bd30f66db801f1aa5275e2e989d6986f11846394c359a8a378c21e8e008f1f005c76345e18bc21e3a619c5db033130c67f28c2f80363662616c55707d130ae75184631fd5147628e8198983b15a42b78fc686eb0dd407f4ba580323762288c6c1099214445cc4b1594ea1dcc285845f00612c1e294819095db045417b91d4957336ec70581cf1b4d29162998104828b0d2c0a24961861e09ba216c529002213bc4b083d68237046c21649bb8d92154a2a4c54f0a922162281c5f70bf2140a08dc4e107f6046c1e7442d93762d7c216857108ea30724ddc3e30c3a131c27084e707d20fe44dd81988323))) (q (q (ReplayFast.packedGroup 6 0x10f4489c66111fd1bae0108a448af7198471043ff804213dc148817900da1a6442d8b651496247c0368699065a19b4021870306a6025c09d83e7249215ec1ff4179852213dc196804304fa1bac0bc85cf1226290433680210682322c44a4179852201b434c84f7065a05e44e249d780422d6a4e2c021143905e6021817890bb00646fe477f8d1e067a02ec9b704c20172375c29109ee216c2e789d70efe237c036820d065a09f442d885d0dd619844e246eb80321f343758dd493af00844eb46cd96c21b3426b90dc93af0a44036869909ee0cb442d804316ca05e61d78007002a01c40bc813b026a15ec04b89f107ce0ffe1ff89d681cb494c07280d0948300845204a29904e282e06885b90f21244e47183fd075a010c0b98a490af62b9c06885b9079d1f760b98bce8b0f00646bd41798086161c0bc813680b7465c3ee805a910b00ec6a342918042287404182908fd7383c3f58e1085230a444d147eb8cc20a343d34665841a463a1a0c66122450a4614885cf00be19943f589130042006431383ad04d213dc3a1866d008a481c5d486e51416221444787ef231a215441f8b371c5e0d046c04a0b8ad622642858a751bee222c6b949138efe19923f5c665052200843f548fb8032381a3f5c5cf0efe189c1d68269148229d427a850b0fd6006437287a68fd7197490380191c0a381c6ba82c312251dfe35c877e8ccb008450582910b9e017c27b88fb0cca011411e827d040e296c184820d1452291c8c790ef075e120c3f5882e948f19945234a298cca1ae451448fb948a29e400c8de511f6376a53cc66d148f2f7c2b5828d10d6320c4428309231a27245194a458d7219b4514cc451439282e0108a0a8fd71fac04e40bd817a0272505c2910b9e262c5058a41145200647024a29851a166438a81bd1475282e3128a41075e02524f7c6b91889271600c8dd2935300845de498b803237724bfca4b1a95257e00c8de2927300646ba4895803235ca444c0190b9e3802148c5cf00be13dc14888891092011444a8ba918292256010856b112a2d941d780730032375469d843d2399225633686b9188a4322444c84911bd0a4627b85cf00be225449c88af111219b4148893d80422d92148c743075e2a4449e8bb7052222143f7918d10aa0d0249ed0bf07fa1d9c48b866121c922262b5802109ae43241f0888522c20ef41f689171112198487149398b9e22bc46fc0191b9922be42484f6912b212442ec0191add212602284f28f4f1f343d38c588fdb0a2c0c381bd18b112ee25d8e868f4f20840de819c8977002445640ad80122e0a01ac009115e293c056855b06f212ec01a84cd075502b60568b31115d04f6630813c82c3119c0b047938d8a3214294857f098e0dd40c7885d071e25fa3bfc66d14cd15ce36285728edf1e4c3b743cf8c4e0f3a279c6c709e507360dd81cd15711d9e1fe89588e5f08b41024729803a1bde00c8d5a8de70a443bd46e7804229e203bc8dd148e01dc036437b82e62b9a1aac58f065a1a640368355127a0dec3b8444b8cf619ac1d88a910895166e0f283690b351b3e00e8d6280df11f4037807a8d0300646d4467b881e07946124611803a35422f7c38f02fd03ce26684b701e517762ee85ee8b9f00842e745d7974e081a2e7ca1d0cd6156628384f780321dfa277c52117a5112e304860108ee12542258a74868719ac1d8834289db207c340449f803237c2207c4750b061ab2206c0191c150ede00e8ef686871d9c5ba862285ff13344f74225844a1bda02fc93900be211449c805f09be0bfc2078fe9093e3a72186c32f04090bfe647805e82e3189c2968a7509ea17d43b9876d0002003432883670a36087a076c93900be103c7f482e1108a2c14076817105fe26a427b42ff8d6e0d0a0b8c93900be0b8458285bc81db24e402f868701e231ca02fc0ed02e2103c49c8fe9080a017c17f8fe51ffe3fc4615861085ff101427d83b680bf03b40b8830d081e017c49c8fe905fe1eac4d484051056127c20684ee893f005c6cd8d8f0ac63652206c62b1d4a3a6473c856909fa31d217fc939081e05c407687ab1fd210145878e8f11fa3ed2076c93900be3fa4207830d02e213b424f82ff0dce03b43318bed1fcd03b613488a7232203b48c6883b0b9e103227dc23716361f2451f8b13182205ba24fc82d160a08d402287cf0c3a127a276c171081e017c49c8405094716842119255160e0c2e1858b0c876f28a400f8ea51d3e109474c4171876e05c464843b782e2017c49c830d081e3fa44168b050396128c61882bb008a0cd41db82c5075a13ec8e28f4109da3cd227dcba91e6d128e49c87cf0c3a2c144168045046a017c207849f904e2954230c0fb02fa295a0b8c05f0c4e24e4186840f1fd229d427a85f50ee6142c000800d0bb60d9c28d848b161a105424f8a5d02e2133439587a701fa0aec2de84611fe2175c79f44619352237a1dbcfb91f5a3ec42308425066a3ed2186c30d081e24e420283b71d26005c6c443b79272103c20288f305ae08a43c283b7038d10164168235008a1f241c8839904ba23cc1978202861b24e402f840f09f60c34251805f12722b7416b81c9038e2d14119871f0f0a035c43c827b10ce000414e8405022911867dc8fb71f5a3a3c6008fb0861b24e402f840f09f63fa44168b05046a0cd402281df03ba) (ReplayFast.packedGroup 6 0x16342f985ef07791a4622f88768be72d5420985f30b3f14a4473859e8be71634209846b0b1a0ef477340e1801e043c070854f836e2de40dc436f8d9232141b78b0a8a4f1b2429488590be6153c584421f8562149a090c529101e2c2492a859f0b42048410f85e3084625bc07f468d8d1a0dd2332c663220d16e65aa8c510b7119361d791f28c931984331914c8b732e642dc45ef882617ba31bc65d10fa188a2f8c6610cc6414a2f7c66313fd16e62d6807f082616342358f271d663b5c8c8883b0586298c792459fa4aa2c2429485a102420dd42118aed0bde04522c6c01d00fd0c8616482d30642035c1a8827487930d6c06b829b06260842173c32700920f241738ad718c115d62ab83748a8b10f447f453f89e23d5203fcb5500fd14de3308f228a33005c71544eb8cc2269a03fc5ad0fa201fc20984a3a4aa14a440784a310f632642fc848a89c34954294880f09f6122c0c685e30946104422644a3a4aa2c2409084a2884332648a543bd8c2a45c4937852907d249541f6845f077a310c210449f8c52127a03fc07f0c52104c3e8849f83b617c45c781c50886003c2d68add24aa2e64583873d12c61a4432942d988be23ba03fc08300fd057616c815c87a713841e940b78b3e02da208c80f0821049e5928126839b0ed4366413f8326073208cc13f023109661cc825888cb0c0431b43c5878a4952015c52d00551156119871e885f162c217432186421f92228c5f908a1042e2a2810a88770ecc5f742ef80062a7201ac1930069049e093864882ef0c24332820680d319a403440db8a520bbc92440c7946a1254564839f0e7901fe34a8c5102ee104c2948c4d24920fa440784550d82117c1f6807f02720634245805f130a178c22684cd23aa03fc08782bb056a036c171836b018e417421d9011051a42ca03fcc5102ee3b1c628817717c614a4924845f08aa31440bb841300fe017c4cd830f11de21d400b883b1b3a461c6e1407f8a521674924846f1332115440783b30aea0b3c4c285b90092001c09d801506120e24060807f041a42948c7900a8403198c33090ae82ef1a542f88413076605dc02f8529189a49241f4880f0052187422f83ed088e2c340c6820123aa06444c282bb00e61334209843b1dde27fc4758e3e888f08dc04488430c9a3252100c52907d20fb4924845f08aa203c20983b3161a06348ea8191130a0aec03984cd0402272c477886f22c20ef400b8da0840310ec10083bd10be2194439883f088e005c5318e30888f43a45638e62887723bc437887522e2458441d83bd130631fc85e4201802e37aa0bbc4130766012400389470a523134924880f15ba1874245818d140e05dc09b8201130910b665484eb06e60b921e0d17118fd048629485a1078210b458385e302410bbe294880f091617e443d42d198363a9a09cc6730d8214a4407925514ea0634245898502ee11348ea80ff05ee036c171836b0271048617785750241097e02182d080d30ebc4178483122e011411e8819013a081c256806904bd10362388a8685ff00646d24179907e464a05ecba91bbd00ee01d8d40806b00d40bc80bd004200642068b551be1041e0228978817b008417f86c5076602f40e7843b09ee173c083857309ca09942fd80191bda321429484070b1a4914278844707ca13341f68ddd0a7e3812083c0bd020e173c49c42ff82f2173c42e80bd804202f45aa8a1c817b041c0bc803509ee008400c866d008a37bc05e8d7714962ea47078d41148a377a168c53318721c7440785570d1a2ea40f34107887630a40e784f70b9e0bfc0108019020e299402f41078d8a0b4429484c7099a0cfc0838bc302010b463628825103e201c3fa828b018a37e43e0852b099a063c265833f232e058c2ad81071a7a048c080830905a22d9a21dc021087503960728a0a88770bfc5aa82ff16ca314450e40bd875e20bc3bf800d01790bfe0bc89a28137026c3ee41ed8ad60bfc8d84179804205e40e7888909ee1fac00c81ed05161fb4412881d107609bc184827d0af507b627b804503da2ea42c3417989ee00d43f581ed1112105c022866d0032209c6f88d79017a05e470c4417808a2ea20f6c95f00421fac444849f09ee173c01a81cf0032105c6f983af149619b43bf86eb17662ebc4428661121e23944109171236e066c106806d1466017c184856b03da226c44c91a1236210e421d84650a6e1462375c01909ee173c21e86eb1c41105e3f58889093e00640e7866d09ee011420b80350b9e27743bf8d7d0cc2243c410819b041a01b414849dd8fd6222400c866d09ee011420b8d72893f008427b803513ba127c5258b7d093e222421e84f7006a173c3bf80190dd6386224fc035093d27763f5866d09ee01144448417006a277220bc4d70fda13b493791b7082d291e26b871709d9277600c8d788dc30a2c26b86e0817b011411e8483163a02f23f5c4f7003221246e8477f808a08f41f58483122e14844ee809c8dd719840f6916f00be156c1968af887ff172402f42919686017a0bcc661191500d601084f7052205e40218ba911121bac27b829107fe0cb413e8a65006a00643f5403591121bac27b829102f20ffc036832d04fa1a64106877f149600d41a091ae8eff0064523828d14921dfc6f24a49851a135493987a7087a19846a34a479bce37dc6a48e29148b)) (q (ReplayFast.packedGroup 6 0x127e16188d888e310f4019446f89ae3d3a211c467155d0fae33183bd8ad210f48ba8b2100a50e4656c80d686d30a3c55342f789ae0c3c4e342cf81ae08ee1198b96831f0074235412b915621cc0b0823b22dd04a603f8c691cdd039e3318661228d038633091408187119c43b40938396063203fcc510a5201fc49780e10186024c7f440e18a5201fc38e924907d2203c2408557059e0662049c3af022e04a407084230026063c049800681c304a4061812b08de04a407086730b3a495430e8b5500fe0ebc17b40e180fe16b429483eb018604a40958b5501ce0ebc1b4844911f6038402291d286d301fc2d6852907d6030c5aa9063210636e48459087211a087c1fa830f18d6310c3e34129818604a446f807f0b5a14a41f580c301ce2d541c8903f227244ec3dc836887230e4400c8e030cbe38221c8d1a100320d8e1878e088253030c094849f20b104a607380c316aa01fc29483eb093e423410f90070f364222070c2c302524682061cc5100fe2d5406180e10a520fac1de86630cc2006471640c381c206ec2098b5500fe14a41f583af01860d8c4f183910846063c04980070026017c45588730b4a2e921c8c0e1182a0d8e07081bb01860d8a049c07f012649520c7c529075e03fc583818f1812261217bc0450922474c58340c380fe16b429483af02e6010c929871d11ea0bdc171839106e60dac050809918de11c4061436380fe0ebc1b184a3002620ba251c07f01c22d542d6852907d613c42518bb886c703842098b5500fe16b429483eb0a4e0d8c53a84230a7e192400c86e50f4e36ba29fc1bb08260b0c3f986630cc20dd47d1855517b9149e209805f01c22d5403f85ad0a520fac27884a3894600641618de889e3198c3309108894745fc1878121803237aa070c07f0a520fac070849f08262d5410f83bc81c314a44dd841300fe0ebc070812100262e0400384230a5201fc92485a101262c1a090c0e108262d5403f85ad0a520fac095821f20e241ac837905501ce41b409090670b3a203c92a896908be0b3c43b8fba82431e54455860723c20aec47a8fbb061e0482073cb550a5201fc35d80e709e2131c2978c0502e6063a095c52900fe492425184430b3a2d440078097160d03862098b5500fe16b429483eb008a127c10f80e1104e0d8c53a8ba908da017c453918d025636cc3df905f20022b547a9412b80fe14a41f58a7516aa087c09584e1914e46448c6883b12c2101a236c0450e3a23d417b822105c5101e80890a1120a371a070c07f0a520fac2098b55093e087c2d6907120d641bc82a8db508da419c2ce9255080e117c16780e088db400c487881b104241b4485853e859f0b3c0f3412b8a520d8c1428211230a2ea4236812b0845128e294807f24920fa443d84810c02302c2ab871d112d127e294807f0f9e18742a9446f91be41621e4cb2505a60f22220c8a7088246421f1c00b12f50f1684283878cc2428a1bac5f113cd087e10090870cbe4232094c30f02510846108828b043d04e64f085e1249104863ca8900823710f4205407f827201fa06dd1070162441203fc07f01b6046c2d68f08823701fc06d86ff16aa046c37b8ec08237046c24f84a281b7048406d43698b5a44fa06dc01d0236036c24f807f0ae1036e00e85ad00fe0da406d807f16aa421437f8c98825344f41958f94823704a408d812102510da600b8e0682370f8c08d83e9249211d41b4430b802e380a09cc3c5149904a6628807f027211dc869813908ee01fc2938ee11d5e0e1c23783751e1614a41f48b9902520fb47838e830ba20c2a237c387128e04e21c3c07f027211dc293867100be0e1c1ba8ec11e160c3c92a85ad11a211ac8d0438782722d5427042b5802e3692094c52911ce16b45cc83e924aa0b3c23789f10e1a302c2ab838708220ad409480ee8aeb005c7044527827211dc03f8527003a15c600b8db88a4f04e4293874309c311dc33485ad0a520fa422384e08a4f04e423b807f002e2d54704418d903e20f40cd8c5304e104e609c83c5000214a41d7818c89830d742608392878b00042948c4d101e2c2492a861d08ea0f142c585750ae11306111845f01610636626880f24aa063424589850bc62b04226418d89824924407818c898b0a2c4b0436f92e2194a09cca4d02710c2e47b84db0e9504e6185807f06de0c2c03f899706162d5403f83af098a3b047858f050cbe16b40038f09009204e2262c07f06162d54262894f0b5a007403f865f075e422c003804900be0c3c8c587c718be42221b7c36f1d5d131600e908c86172d5403f84c52076405c820865f075e001c024805f061e495418588b123a9131603f8b55075e001c869804900be01fc2bf84c51e163c145cc865f134e3c1a262c07f0a52203c5849255173206341f684c50a4e190a2bfd0f721f62e6432f830f231643e2293c83f1042005c2e2828d1c090dd676080351d5d0dbe00e90068563359c6b28aa71abd087e147900e84233d0c1468f628243167c09041399292017a070c87700bd020e187856f108101fe2d685f300fe16e4209821f0242149c151836f042101fe03f85b9037604e42948b850f2614a45c286c5190a15fc1ba84c70562020c0704139973217cc20981210b1a17cc2f7807f0376104c34a8ee91dde3bb47678eeb0f2a0b0c3038ee5027249543488e948d2b) (q (ReplayFast.packedGroup 6 0x6401a8e330cc615a43f686151b0245c400e8a7712fe359a05ec019058600ec493801d0da600d46c18d691496353421e8069122638b2059c02f177e00bc0598019005e0b0c01a81bb0076104c13483af1bd615a460c80691bca233c12e850b00be16740f380d908d902ce01782c3007606ec0e88c19008a01a400c803509e237ac6f28569121e26443e58223037d00e626a8c56805f03840598039005e02f433182011b8e01a400b8ecc817b00ec2098269075e18545a191b70e2e017c26b818d002e02f4039821118d2083c72d42119d9a0ef471a40bd9ece02f473e418d9b8e06341de8d38805f03840598039007619b44f782110cc236fc00b826d005e3b2c03490ac84db42ac0348ec8842319b44f7803b082609a41d7861516861f34094926f0e2a017c41088db042201b4039820d1cb209b40cd425d861e26ba107c52718c507a620081e68253104c5a187cd00be20844e4806c805f1664017870481c302cc83440b5882620b411a8b05008a0aec52a816302e6020c02f40b3807202cc09480b50cba1f3c07080170257104c23540e18cc6389a05ac129007624542e38413168618544c6805f0e2e0a1402484cd016a005c070810903d103863e68821097620b411a81cb03be07744b6819b041a10fa05ac0e1232223c430a91b7075e036428d8d811b0635fc3ca80b50ad2319c3a8864f118104a601d89150cda27bc094801714363c92094c66d13de388a072caf902e614bc09540bd98c6167428581e6816702cc05e865d0f9e2b7a05ec0b3007200ec20989a7017a03943348947088e256402f40e5807202cc01d89a7017a104c5a1882b00be005c02480e51ef63dfc7be8e810ad202d411a87b2821304a441640e5875e03640249101220a441c7738129016902f63368a1b13de2ec2059c0390076104c6f480b31bca251c02f8633075e29ac5a1828d0cc618dc6f386b91bd502ce01d83af0cc2269c6f38625012a37ac2b48661082618545a180b522e2017c0e58a130092264411a8d56807302f412e841b007201a43c7403980760ebc01c909d0cc218540728f5d00e631a472a4039a1460fd437081d30cc2239448788a918d61f6c93780171042215c2678aab15a62574482863f08720ce414386a7041e20cc1ea92a50166042401c441b817a41a212ec0bd1b7d06361d78073119235b205ec03b09ba171c13484130b5a02f412e865d08360634294c0170a6d106e1d78073002e3a1a12ec3af002e3a1c03981e98c2a20d438d40bd807613742e38413017a1974330851b0af606364a382370112210c02f81e903960aec2b5825d16262d0427d818d040a117c8b887610836193228dc3af007e01cc1b38d7c817b00ec26e85c708260ebc5a1805f128e02f403980e0817b02f46be44dd84d216b45b5426d805e2b4a09fc6151ebe039614584d718f903862098615186a1c6a05ec661017a171c6bd40bd905635c204fc82d046a167c582403b80fe410c070807f007601a407285428077038405e803b003206ec03f858d1c1e13d453a8d770a160a2c3b18e130586027c930826c81cb0074070403b81c204fc070801901c2007403f803501ce0ebc6ef8d5d0c2a1c6c3d3843d051600ec6bb40e1817a01fc2b880e101ca01a44b9830d86ce05c600085f481cb038405e807f0afe1dcc22f817121263b0c330830d0ec601fc84c840d0bea0034000877308be29d427a83fd08260ebc84b887700be146c1e784dd01c9146e57f837a861b189c03f83af0cda27bc0309095146a1a8c455918b146e0c243418223020d05c605e85f5001a29d43b98171061a20b42068415965e05cc176430d80fe3c3a0b8c41305be117c03f805f02e2146c78a8f1110ee3c5a16fc627075e19b450d806113de1052070c0e10b8904ae2c885b302690386294841301c214fa05ec12b017a04fe034801900fe276a05ec12b003201fc01a80e7027e0ebc707801d11ca243c6ae8821008a20946bb80bd18d200ea095c5c50aa609a409589470cd208dc04488430f920b7c1cc8a3f04ba212c18645e18cda1f3a2a9c5530b8b01fc84845538aa615c4134807f0b5a04ac334823701121eac55288430f920aec12e8205061209c441b8017231a3c345d18f128257154c13485ad0ae2005c209807f075e3c3478886610aaa206c7428f13002218ac27e809507ae10dc09585b980922ea22a9c571082601fc2a9908f20ca14fc2dc909300d225ca2dcc3f500fe0ebc2aa88e51eb649bc06c8ad31ca5154e2a98413128e14fa2a9c2690ae216b400b85528b5b1f3c4168235008a19b45cb87c907320974131820305da05cc197455380fe0ebc7718f110cc2154c2a280731c6d169652a81c48b1b36ec01a8e1481c315fc2c680e0825308d40b98a5481c301fc4a380e11e1e45043e7866d025231fc8a245a18632080a2c6c07f075e01cc787898f1f2d14fe03f852900be14fc2c68dbb1ca6005c7618069148a424a2c6c57f0b19167e07d8a548b1b01fc7878e6f066a1f3c582843d01c219b415d871b228a20f44c1457f802e15c603f8e0c8a7f01fc29f90908aab1a3c485453f80fe410c01f8367075e01cc03f853f0aaa0a2c4c789ab1e21155603f8f968a7f005c29f455380fe19844158f968a7f00fc1b383af00e601fc7078afd1aed14a603f90fc86d313641b445278a1611b2251c8d5013d) (ReplayFast.packedGroup 6 0x40e427c90208083077c2478da903be2334136866f00821edc2fc8a09075e1674290861524de0f2c22f816900ea30e414f83ed109a04a46358c1880eb1edc30a926f00ea059409980ff020a044c57a82e280eb10dc03a8aeb0446036c058838f077d05a68168f5102d2412a1e5c5210d5a0f94099855701fd0a7e44889fa83bf24240ef826d802a29320efc0490cde0f0c1ae8937045208cc3e7804116f618042288c0b01ae2bcc3c6865b04da1b2c21386310802077c32c426d853e147c39341e583ca09b41cc43c78c223672136c2b5072611d45af859b02ca15e4277819883cb0f1c24783c707320f2c32f81e51b4a197c0f2826c879f1d8c12f41e58cde11e432081e50ab60fec2ae83e48797233482043c787320ebc20683c7001a494a1e3c235082a07121ccc7b5205e1ed46d18acb0f6a368c160801920090e3e237902a86f716cc2c842b5856a3aba128cbeb1b3d031e3b98b5f04a21d8c2ce80c686a33ab400b8da284eb2124336838d0732303c1a8824511da09d20dfc38f037d019e024806702110d56024866f06a9034611a85a480cf05cc1d9925309320bb42528067090a160406843558b161442149c00d253104de2c58293192e202c24685f70f3a176c217813708ba053c22641bf873e0b2c0df43398bf2176c2f1819086670594356880b16461232188c9930e450b0633787ce852f0ec402680070cde0c9c3de817305ca04d4381807118e20a5c1d24201864e080215ec6bd0a75087e10f891e85331af4216429195ba0b3a13ccda504db0064803424b8c0217e42c8421f8cde01341c68399048a296a108c5d50d521652099c175026609242b28956841f19bc02686ad0dfa21c42fc85d903210806024882702e62be42dc870318c101de03b835483cb204c356858503c907461d9827901be494a057c52b01ee02bc3b28afa81bf1b0429580df0f8106fe14c8a0c832f1b04170852b08fd063600883ad254105e61d880d882e30d3c0ac412b8fae001a094d0030f023d0a070c021205d02f601780b30179033e8db8b3e817b0b8454540b396da0b8433a879e805f00c401a802f012f198c00c8e26805f00ec0178abf0062025c3308663003200d47168069003a35a204bc097006200ec00c80350da638ca04bc0310032104c01d8031005e02cc05e805f003a025c16181bb04d201a43f68043175235f44138527119d02f6187817912b502ce01a8e1f18522d0c6c185b91b35025e01a86d31ad100c601890a7005e025c2fa800d14ea05c4018803b0166005c067809f0179033e017809708260b7a05ecb151e6102ce0178097006200ec2098b1505be38ca04bc031012e02cc05e8661215a01a400b8eca817b025c01880b3213e074c017803b08260ebc40d8615030e42c48b880171eca18ac27e8ecb00221f1421b925307fd02ce1348031012e005c2d68f26812f3894018c02f016629d43b9845f0a16033c05e803b012e04a401880e08253005c09440e1807613d453a850b0ee6117c2fa800d02e20ff420983af0ece005c1e3805f1d9a156c0b98a290319025e01780b30bea003453a850b0ee613d40b883fd019e02f401d8413002e038414581bf0bca223c25e88990972065c2ad805f099a072c1e782c515ce0aec0e48097025506fe41580e0831b2b9c1e740e1805e02f406780b3002e17d40068a750ee6176c22f850b09ea00ec209818d1d1a22947d186610ece269c070805e831b2c5401d40e182e20ff47d28e8d081a0f2c1e383cf0ab60dea059c0b3019e02f401d80e1002e04a414584130c2a1f34270818718b246dc410805f03a60aec2038ec515de318a070c0b3019e00bc0df80e10253104c331821f00d23b32070c03b0c2a46dc59f8413075e3b347b3801124a60a42059c0cf0166038441540b3819e06fc05980e18cc6198421040b3819e00bc01d82690c2a46dc05985ad167e3a32067c0e1019e02f401781d100761364094817114ea142c54a8a43111e19742e14129802e04a432e86610076063476280692139074607080cf017a00bc01d81d107fa29d43b9850b08be27d432e89ef21490746094865d0cc2005c3fd826c8253061c0e980171d8a19b40228c8a81c3038414680cf017a00bc01d81d109ea04a433080171ec2259c73e41d1817a07447ae881b002e198473e80691ec1074601781bf082e3b1a0dfc0170179038606780bd005e00ec0708f630166198400b826c81c30ebc5ed40cf805e104c16f80bd01c2033c14689a70cc2005c13485ad14d63c6a070c0bd0076074c067828d134e12c42f285ed0cba0c2444788b711a60aec5b486d7038e07245a283ed0ef207bc1f483e7071e142c52980be819f02f401782690b5a19b43fd8bd0817b00bc05e80cf0cc619846e38e2d061a1eaa067c0bd007618548c888a70fea46dc41d88f1231a03841458187019e3164137819f03960aec15e82c104960ccc0e38bc51b8e48cc2b4844f18c649ec22284d30e0e1e1c53940e1807600bc30a91b701662cfc6c140bd805e038405e418d89b20a2c20986f114a215ac469805f0092170a070cdbf0cba1fec2bd8ad11c4502f601d88a7231a464441d86150fea1d0c05e828b030e033c4c68c59033e09bc5e282bd0582092c1999233108e2d0c18840bd805e00ec33680b31ada269c3fd8d7e8167104c2dc8290805f00bc01d80b3017a))))) (q (q (q (ReplayFast.packedGroup 6 0x27c92483e908be0fb40ff91370ada083c86b899121a9083e58282bb0f9e19748d241ff805e23ac73041df80ea06440fd805f00f6292c0228b29160a0aec0688163209e077c041901c83bf017c0ef901683f723340c8cb29066a0b0403a807b046a011409c80730392071402f82bb039611240c884df01a2058c0fd89c3225207fc4c890cb0106443a0ffd113010643320fdc44903f627a4440913483f711245004191961e1ed480a9033206e0c3c3e384df206902d6594807500f6064452588cd00be02d413c90bb03bf2c1415d882d0ada0c3c20c88410a16058c924892305d902d603a819100f602d44668a4b04f243ec86084df005d064603a807b0582064419a804502722ea40398b1700be077c85e90b7190e42d20efcb0505760c3c022884102c603420c8c07b008a2ea4878801b1bd502d603a807b01b6292c4668279202640b405a9020808f011c5184171a2422aac6fd407580ea01ea073c0e72262197c897416d82da406203ac13901b201d209cc61f0f9d03962ea81fe80f70114594807b046a072415d835d038a072c3e7865d066a06ec13684df01ca017c09c819102e23e6486d898f208905c60208141006205c20c8c23506ba017c19a819103be3dc47c8802f1e95077e19a90e30f9e197411a835d066a263c14f9052832308d40e281cb0f9e19741ae8045008206445a18f951f2615b44c84191846a1f3c32e835d131e2f845a1820f21b104e6594807b104e09e2072c0450632039203dc1fb05820cd403d84df00be04e40c88f99131e436a0c8c82d03960cd42248045046a05044c78f811f3a3e343078f9a8283438486f8be1132104e60fd8b0505760cd4160844900be137c03d81410272263c7c28fa303223e8209cc139219505060fd8b0505760cd4160844900be137c0ef8247044a090c0a08f74848f137c4e18f891f16191c3e34243a34a08967ca89f31f4d01ee3da807a83bf077c32e87ce83bf01040fd82250582017c0ef856b008a08d426f882d03962a0c4c789912199089602082c100be077c2b58a83131e433a0efc2c100be077c2b684df041f011411a882d131e072c4c890d683f70b040fd4201910e430a0fdc045046a0cd458881730132129424285f90bb6079a0efc98f21b10646289841882e33e3416290d0828310947b64139a1d2439c4f48fca80f7077c819406b86de1952023c04708fa090c035807a826b006c6ec409d8c061d2463c406b813a01ac0e241298a6a0642020c7b5025201fc0209005025201fc3734041825219c432b8040825304a4247867101b60ebc020813506521b1c3368027240a080416481fb113a1bb413a82b8826b04a4338804116523ac482481352072119c1a88fb1078223ba09ac6710082036c5948351028104a63388041025204d4424850e826b04d43388041025216ec16841358ce201044248129826a06ec3388139025104d63388171026a04e406d841300be1984338804105a2256447982d7038e091c3c24201875e1cb20a0c04d0cde0f0c23a814082e304e415a8139026a036c020820f08ea0b440a0c35d05ae1e145fb8b6d0e9904e609a80db119a0dd402f8b0f02722d0c1714139840204d406d88cd00be2c3c0818375044a01045f3882705b6010409c895b101200646b58d371b5e05048e18795088a0c245018dad02e22c62112c8cd05fd08060208b29201504d606d8041071e06ec09a822504ba25dc16d8a2f0ad20b7c100425d864e1ef412e8248844b0104024832701b6233407242019cf608947a74135871e143c020882700920c9c100817318e2187409a834f11190e3e805804106a3012419382d711e6071c119887885bf28bc00e8a111d550b6e16d868884bb09541228af516562e52128c30913a1077e3da804116520d420b4c07f01b5052e22582de825305a4308404197ca010433687cf025104ce2b7813280831ed4020807f206104ce53b8aa12385042603f8066808304cc128813301b601040848b0f02da273c0ef805f0296005c6d2825d0731052e02f8eaf04ba0f52084c133021225d2096c62b0705042609980db0082273c32f838f029604b408483c70ada005c4ef8eaa825b0c3c2b6866f009a0d741e1822308be04b41e583d581e23ada0a5c04101b604cc4e7838f03be0c3c2b6866f009a0d741e1822308be04b457283af0eaa052c1e5c017073303c46d7414b9d6a052c75b438f808216f4099d01d209e197c06d8041119a017c0b68133053e04a60948da885c73d1c4ef9020853f0c3c58282bb083209c4285883d107e0fa4937895b07da3d1c3c0902082db00ec81c41338082036c466805f161e413c099840502d904ce187865f0ece04cc3aa8f4684f30114202809f14e907968e191f513a105b636982788267197c53a87670a1640f40b6802b207d04267a1801d1cf5010680e80db008204240f28da9002e04cc06d8041021207945f4803b0cc246448d68c630a16079c616871c83cb01240f2803b209e0a7c1718d6b1b42354426b842285c7005c759429f846a25b4136c82d0b5a077414841e5802a489a0efc3c702d3005c09941098082036c47181091b5104ce00c8ea682130424094c019201504260848da9002e3acc01d8049046a20b42068b2f013a117c2b48ab0821336c403a80171d71036e3da903080eb012408440418732079402083751e8e) (ReplayFast.packedGroup 6 0x23e0e4878516da04542fc854d14f500a60148be4809f03dc170878480570eb41494029805200ac77b403182c244aa015cbd7005300ac0148ed6805724fc014c04f011e00a401580b3017a02c405185c7075e06ec04980310cc60ef404e862513f23a240398e3a8127028c2e38f051d06251c4218367012629ac02f82bb0002201c38b8285061e03cc20c40bd805606ec0b48ee1061a3c12059c029017a3c1442182e109f500ae0b6802b0162197c33880a3013a18940bb84970d6e1cd4450894d14ba19441f38bfb128a0fb40e581dd050a1aac1b28676813b24542e383b5075e027474583bd00e638f2058c1bb02d23c2a015c16d0056028e03f803b1dfd00ae338802b0cbe02c431280b30a5a1cd44508ee114ba142c3288c63128a028c44740b3805e3b8427a882b1d0502c60dd80e702d23b82015c1bb1dde3c2c073802b006100a605980b1018e3ca426080291e4d031e03f8f0f0726117c1ae8223076a3ca426085eb1e3e30ec0c140b1816202ce23b8f22816335847738477018e2d7c483866f009a0d741c98233045211d479484c11e4e224c0c58aa3016606640b2855f0af216cc5d580d703de0e140e380ef057617442f681d31e31024e33482371086022415d8092811f023c0588017037605a470040b18296023e047804f0162005c23b8e208313005c71640b18d2e00a400b84c11c49023e058804f011d060e32f86151156263438b8a37050e0a2426884cf0d061a143dd867c811f15fc00b84771c42023c33783af1bc2387c2f384c110fa386c4068e1c811f0e4c22f835d0446077c30a88ab131a1f8451b828705121a0c34287bb0d4e1a9471384c10f2e1e640fd871709a2133c4c481830312023a0fdc5eb1bd1077e32f8e26816302c40ef830d01ce00ac0178bcc83bf02c40a541d18cbe198470440b1809e005c23b8e210cde0d741c9822308be389c058865f1c4a269c0c58e22833b1ae418e4191887a43aa0bbc02f1e0505b605e8f0282d300a4018414b817a2f32097c66b0b1e23740258a590275039e03f84f50c4e29d43b9876d14c1013e4a0804f17c9018e0208f4a809f2f64031804f01bf13bc33d4083802e386a027cbd900c6013c1ae8229046601dc2078bf7149a00540978c2280c72f6403f866d009e018c0a587fb0106037c7418f071dfe356c78084d903a60cfc48d87fd0589020e06f8083002e35d206fc14b0179020e145866d0ff6005c7028a6b016a269a031c04f17b201fc336806301063a047428e83122a3a2c4f780bc810719b40dd808313de037c04ec07f1e0e3b8448a8efe810701fc05e8d5b1dc23bfc3708f0080c72f64336804f00c6020c4f780170d39020e145809c80c7020c33689ef0376005c06f807f00c63772041c083013b005c05e8d748107005c03f8083007637f2041c5c714d617946ee890f1bc9018e6fe89151c09013e02780e700220eb4336806309ea1fec03985b9149a027415d80bd010639b2027c04f01ce0044336806309ea1fec2dc8a4d017a027415d8935010713d414680830bda005c0e98f00813b071c5a2846503dd020e1468a6b17a9018e0738063002229340b440638826039c0488bf10b72017c0418ef70cda0eb40318a910139018e2dc80630139020e1468a6b02da15ac00b808282db0a3453584eb1df105a66f68135802e3bc2073c09101ce2f645b589b3081e0d7403b8bf7026a05b40b48f2482db24547874135826a005c711816994720d741148233072619b4325841101ae148418d87890b8202fa09ac91513a5042600b8dfc81cf2f640dd80df8bd600c2051c2850bc9027600b8df6812301fc77b807f17ad020e6fa88fd1ab1019e03a804703a2011c03a80df1461011e023809100e9011e041807500fe027486790cd066a432c80a804713c6104c0338045046a104c02f856f0f6620b204ec09d066a020c023841302d2017c2b78a831715027609a808382da020c11a83350146011c209807500fe0ecc0e4809d105a0aec084807301ce072c162864722fd020e041816d82d201d402384130fce1f3c582817d01f6187452b416980ea0cd402384130211020e03a83b3046a0cd405180470826072415d810900be02740398169061e09c4041883d02c645c416c849882d3263c0b4409d8f9e187403a8335045e011c209823502120724022807f013a03440be80fb0b2e132a0b4c01b1b0503b61d986bb1029028e0b48074808f01d402382c100fe03b4869816d0f9a19740518235008a05da0b6c821051a25540ce4047808e01d403f87d9224903b63da902e808f011c0b68b2700e9011e076804702db01d403f8883221903b603a86bb01da0b0403a807f160a1f9c033846081db01d435d83b30c4a188c1608b05057601d403f810901da080432e807f141e006c1b1917e80eb178403a41418c0214f2073c341221902d62bd8e00814f28f488b409f8036375203dc041204d01d603a809f00f62464053805f01ce02d411a8045165220b40e584df225a00ec0a090da816b027c053807b165205b2053c8cd00f7027c03a807b0582017c19a8045165204e40398b0501ce2ea415d80d102c602d405390c50106442a053c8ab10e6469405340b581ce44748a391311cea30dc87f40a7a1b6029c868409f965202d40ef8075032207ec02f891900f6292c11a80450f9e20b432e81cb09be)) (q (ReplayFast.packedGroup 6 0x2dc0108299224902de06a803f00160ad401081ad021602dc32e80070c3610aa085c03f0016489c88c40d5933a035408582b50042007400c8e111a92379c26b843d15d219846b28e2900d237da085c021056a06b400c8e0d016e287427b80690af502de26c828f23221114195883b10c615ac05b40d5933a0ad406a80210c5e004c0858661224a452403484f682170eb400c801d1c2207b46b292531b2d03560d6828f056a18bc00989a309b2113c00c824304ae0b0c59b8851107a20dc3fa885501aa1b6436d83591006042a12bc3ad1c4a389c1b0857a8487136414787cd2322316422281ed107e218c05bc2bf04de02dc36d422d80fe08760108b7e83f3004c03f83b30485039e31780e683c3199c77b89b9223106b602a85a8831f24f402ac0550652063c1518b18831f0154363866d02fa0ca413c818f035a07843d68b770da9078622c8054835b1b1c336817d065225ac1408295035a1cba0c7c377004d05f614d887e813b027474f4159843a364a065c29d0b0d015602a80cb067e0a8c31686bd03022c6418f831301ae0be439c81450191032e02a82a316320c4c06582a31632060431686bd14fe05143c6860116ad04c6316801311722c042a783030299044e2fb85d9026209da086c327159d015602a84f681d3013456b866f05ce1ef4172821306f2035c55e82cb17290156074829d00aa0ad446689d7119a0784081c8a70c2a45848db893b06f903a6074829d01820154081818f003a0064394820f1a660ef46b4410381d20ad44d240e9853a030402a83b508ae0ad4249804515ae1b74086810302b216fc0fc804515ae1974224823d04fa2b0c04c831f042605f407480d70f520a54165827f0c421a844178473034606644638113060d07e64d18019115621cc0fc8e01076a087661a85c883f33fa41d5843d1a69078601082ec821b0a74060829d064e011456b8c7081d3032c14d87fe80ab0a74060805501d2004c4d480f5919a3062074c29d0182293402a40c18016086401f8ad70182185c4df8701040e05ac12c8336818300fc56b8219001610ac5548c270c3a0ae403c826301ae0c7c3f88373050501561b28055053a0b1415a80c101d22c5c2b091b081d3000456b829d064e31c460c40c19352091c60c4055856a0a740dd862f002603a410c803f0856145c1f18aa915ae18741cc82b900aa08740f0807901820c7c1d287f081d3004c31780f501d222e4559829b021a312c0f080d703f208e410741f9863e080c022820e821b0a7415a862f00260d4407a88b9037603a45a68257021a11241b1829b069e09dc00c822c81eb084c10b801303f20dbc06b8abb053a18bc00981f906de03d415a8c4b06a2099a0fcc62f002606ec0fc8b010a9e0bd4009862f075a09ea116cd9303da35d470289811c1107e600c80211be60ad43178013053a0d441b18217069e09dc6c9829501ea084c06b831f03f20b5407e822d089207b44ce43ab9fd200cc6cd42678426085c06b831f002618bc13382d50756040207ac867022a03d41eb43ab989e151c917427ba33209ea086c62f0cd20432116c22d04161ad438c869a84ef0c9c024813a821b081413b864d02190156304840300a907e630e821303f2035c16a828287330a6c009862f0856309c10c803f0c3a2d3413182b900f1043631783ad15360a5414d822d0cd2004c18f8a8f01ae084c10380e9008a12a434f810d090d0e4e00d8d70871f1e4430081e686fb008444a43758ada3fa204dc04301350dbe314829503c606da1b2c2b513450d8e3e9859086a3140c09283d6869f2ad455b83d68683229c3f791971ccd0cfe10981e115b50cde14a80d6857300f400589bf064e2b5c5548ca90fe20ae41b980d6863b3cc45538f20862318d44f540e78c8a1b1407388bc861b15a444541e980020f420b9c533187207a412f409b82e6245c241809a85ff135c47442ed84ea01bc171c74522510b7e713865f1c410b666aa801b1da10b4635780e309650b261d986c117110b1633290f48583118c23390ec8573084c0da8257040505ae1f18219007e185c30c862902d606c20bdc3a501ae05ec04c40a1801e037204cc045014227f404c41fb8c3e001a0a9c20b03f6081a072caf900861d6c0a980e50b210ad6010807f14390ac6861801f1da50a7e00e8d54853b27140078299848e13da149c43d12190a260ff8c18850f0064367412f865a04ba13cc76f0eed07fe00881ff09ed05d60ba8a4e84eb4434331912884db01fc107425d88ee083a123c045244d090e417820e845f007c88c42298bbe4922112c01d1ab5083e00e85668403008489441ff875a20ba0fdc2130646035a068c04501a10576592815c83df01d455c40b7866e02da017c193005d077e00483aa8053064c014406780ce023a023c047011d01d603a808e82bf16d40af41dd807e175a0e9c71314e9060e361842c82ef11ec356408f80520d4401482d711e6071c5a2878516da023c0f7416f8bf611720b6c68b1de505a622a827a82cb19bc14c408f85ae2b740e48b45038e08cc22a829110f209ec024829d011d052e91c816e81e7117c1be40ef8a6e3c0a073c4e70b1229a42ee83d2818f0c4439240bd80360ac2059c731032d02c600d801f1ac1028e1d886670c4502767888f2b10d63ba2049c01b1a9d00a6049802900363582049c01f0051) (q (ReplayFast.packedGroup 6 0x22401980b5004a198c4d041499cd601fc73a40899b7e197404b806f004a112419a823708d6052c5a3804901120d1c42187e903ae085c10281490986007c13a85eb1931052e012806f06ce1122085c097005a08dc1058b3b0d660ba2037c10b00de07440128dc70cbe074c6e0410b80de0134012865d00ea0d6c0f4802d046e078c12485fb08f62cec0a5406f83a2197401281e90216078c03f806f02bd078e026818f005a08dc1248b3b03c62bdc45983150f5107a601282de83a300cc05a825d03a2197c05a86cf03a2197c32e80971b81074632e8097004a07446e3403784d200da0e8c025134202d632e809703a202d40378dc1119a2a0205ac1e90cc6197404b80b51b7201a452041e98cba025c01280b51b8e01a410041d183a2197404b85070cbe00946fd80211b8d074601281d0812f023c11f8b29008d009632e81e9012e00940474239846a288204bc09703d208c6111822d83b22b62111c35b035a141210ec04d03f30ec4009800683d3025c2e78dbe83c7013435986a083a711dc0558c3c80ef1d843af875700ed0386020900c812f025c0e980e083c306b41d341d383a60d9c05a41d5991206ca0e9c09703a6076404480b483a7025c5a3865d06b606b40e98205042e02d41a380d683a708dc05a41ad86360c92070c0331b7d025e04b80b4804b011403a823f004a011a04bc1ad006a2f94034809701c106ae0d59056835b36fc0c7c335011d062e1c084c882e7007c6af406780ce2ca404740cb8c5e032a09fc03500661a0204bc097004200cc01a866117ca40c4034904c826337ac0ff8d82820711ec025858506fd037e00b8ebe81a7006c6de40cb829a22e2055c23d068602aa05fc01f1e1901de12486ad0cd61dc457b80be807310cc5c38430805304c401c84df005100e682e8037a14604c40928037007201dc065866d0d7e299c84280d31b7d032e3b189ad1b7e032c069d09b0aaa3d7a065d08307be3d6203bc039006e04c403b866d0d7e1fec5338dbf210a426c8528387103501de0c981250072032c0c780370022091c0924039806e04c4092818b00ee037c01c407796be19bc53381d3092900e64d690a52136206c6df4037824a04c40c98077027e00e40b990690326032c01b866d03a900de3e881930196040c38b88cb103e1fdc8548dbf1ebe15a4145882501a600dc3f1417380fe1334571897d05661cd431282fb073e2182081c193019642347ac828b09ae0f340b98fe8807341a431983af020601843e881930196292c842887d1cae0e1c01c41038fa226b40c98103019504fe0928077027e19b40d681e120c6419c7aa85551b6907860c980cb03ab3d7c3e88045148d06b683487d11496421472b8387123904fe0c9812500ee032c4d69069035a04fc6df41ad935a064c09280770196040c0c7d0a9210a158c7634103949642a484283bd1cad032e03f803b210101de09881250cde0ebc03b8831024a23340818a6d119a032a03bc131024a064c0c7840f00ee23342998c39101e1a320c7c125135a17140c781ad20ce41b440d8db4835b179c852418f824a04c464086b703aa17e428f8a09102d062e337818a8263064c023905d031e04c40178193008e42120d5c01f1d75063e0988193008e05de6df88cd0f1d057e19e81598a2a3afa0a1ca93212104c60c98047024b287c83c410796ba4182081c07f01cf19bc6dd80170a0e3b0a065c5e71b86005c76440958ad20dd2046c8cd136900ce4e280e7006501e60d5814c80ab198c0464033819600cc4ce40538c5a0aa40f181b280672714019803f0016489a019c019138a01540198c4b0c5a0ebc04a81031bc601e426b8c351c4e014c4618aae80f301fc2a28d40806700cc4e28055053a06ec44f80788067006402a89c50066040e331857b11ae389a019c9c5035a06ec14e8055020615c471284f7006619b4161829d115622a48d08c5910e6208c1848285020e28cc111821716c631c40e58b0102b100ce7138033089e10dc6328c3482070ebc31686b7187e14cc4fc876b08be1c8405a873710f6004c09882850dd20f5c21b8125083a116c43a8e2702e620ec4b08d9280f3002c3168219007e0f8c61382af169a098c03c40d5842e050a018c0311df902de01f800b01a9015614e858700aa150405b408381063c7202ac055016e039e337855880b719bc28389a480ab087402a84d9181a02dc337804d031e0a3c010805b01ce43ac7f0838b0fee2442073c0b700aa30340c7802100b6039c14e815f225243ac3a2810282bf19bc026832d1052163c34c8435066608e405f40e7896a0134875801d03c1016e14784d9016e0e541cd8437041a016c7f080b700260ec400e92531ded033618081b280ab01541168b6e80ab05dc4eb80b70cde015416480cd00424324893912905860cac3a2806f076d033633782c90c5201340f486c50b12039c1188331101610d40af8759019905de0bb8021223d05de4eb81770ce202dc0fc84db0042095c14788f9076a19bc02682590b12090a12cc4db224e0d547f082e30681095e02a8b6483f300840fc4243964e0cca0fcc1f921d505de5c680b700de083a085c57d02ed03561f18aa9056d02de06a800b007e02dc0858021244e4442085c055056a02dc06a800b004244b4869826b02161d5488688ad1fd1042e01f800b244e445205bc0d50016) (ReplayFast.packedGroup 6 0x1fc02683b1002e37dc6fd830f04ea04aa02bc1df0faa18a402b80831e1a005c7054083817e015c02681df03a21f5431686290cde020c50c883f03c6023c77a41e383be015c314862d0faa02fc04184d5002e07a46f840bf83be1f54316821503be015c0f187d50c5202fa02bc1df0faa18b402b83d90436007c0b6421b83c6085600f8f2480af077c3ea862d00ae0134316862f032a4464706831707ea15841714195809a19bc0ca818083bf00cc0ef821504360aac1799075006618b485284d505f236da179c033143d0aae10d81df042a00cc31690a50c5241dc0f1908e8437077c01986290436034c83b421b83be0854019907901e718641f78181054221a45c98437099a03cc40942158c5e077c019810683bf00cc0bb41dd8ade07920dac56b053905e68638e5d216a430c1f9830282eb12241f384af0fb9053e70282e91a91047e00b8d3d1bea2b1c6ed40a78536089c03e80a68233010c3ad40dd85de06d206ccb3d0ca502e61a68345124102b67b089d11ec902a608c80a9137a047c4e0403d91c602b401e800902ea036405c807501ba11a206cc17502f202b40a7803d0012077c31e80d9042a086c06b82f30556240c25f867f09fd03660ef817906760c442da8452817305d40a78009021e0c5418c80d7042a0e2453e80b903ba187c06c4315821e05d40a7803d0eb62fcc06b873300e505d61918174862329f4255833a85db135c176430789aa0a6a181c43d044d00960128440860300941b442fd804a0c72099c02502650bee012874683db00940f642f9804a1b8a17ac02511450bb60128c5685d300942a242e7804a2852171c02518d50b7e012852285af00945ac42d5804a2a320c3c025030d0b2e01289e88593009453b42c7804a0b1a162c0250e110afe0128b428573009436842b7804a4742159c02506550aa60129164854700942e442a1804a305a14ec02508890a6e0128ae88533009462c4295804a462a146c02523610a0e012916885030094562427f804a0ee213ec02512b109ee012919084f300944554275804a4602137c025083909b6012841e84d700943a94267804a45fa131c025234105ae2b48aad00a9030600580c1054205aa12cc025191506160128184816f030405b4243804a2c7a0eac28d03a9090601287cc83eb00943c141e3804a0f720e9c0691d8d05a60ed81f516a1023e047862d1e4a18bc30d8617000e06a40d78241038e24ac104415d811e18b47928f0f02ba078c047862f1dcd0576012808f0c5a3c94314862f0c2a49bc0a687a11dbd053626a850d0b96074a065c73d05d5032634380c91dee023c2d58c471e4a1a2c0129191235a28ac049c925012503265fc808f0b761a1c59280c901960a6c4b281db171e090c5a840cb85ae032c04781c70346049a065c08f164a06e445c81b3001e032c0b481c88197009404781db039616ec06482690576032c1d4849d1e1d032e0128f2502ba238477240c98d0e2c9435e82a304b2096c06580c9029a1bd460585b710d9096e3e187f907d1096615181db16a2182c0f88b1884af19e45cd848b0bf230cc43d424384b601aa120c02500fe3b545fe8ece844f0094933415d811e3bb40ae8ece841700944544201804a229a0f5c4d703d31c5c0c041e38e2a06020cad1b724de285a0c0c0250c29056601283a2829700943f640bd83d602f41368158817b02f403f808f164a06040ed862900d6052c1758549095a2d4c204414b94de154439e40bd80fe02f41078158817b089c047814b002618bc1ce82850d92065426681811e4a01fc05e8025062102f6012808f0296004c317839d0d9206542668285030202f20a5c1e302b2023c0c08f25029607a456682a10402172c012801b18d6136c6a742018f42052a0f4c1e305ae05620c0c08f079206020f1c07f0acd02ce4c3846905ba059a057c0b3015d075601291ce82b301fc0ac41d3804a356476f86e31de9052e03f8ef68287006c6b38d651abe14e46ab41358c0a3582097c033006a2f9207ec1d903a9037e11a8638819b10ac04b40c588ea213a05ac0fd020a2e8417e80cc8113265458d80d7059a2c6c0eb81c680df006c09a405988522dcc50240258cba009404b81e90462022201cc45d00710096012808900b202d40f4860d03a5016605a8089004a01bc02c847701bd016604481e9016a01648348693005208745f24059811202d40f1808900b202d402683b11ebe474c05a808903d21a4c014900a80b301640f480b50286022202cc0c5004a0ed40f480b50112013432e84d70d260e2c3ef814b00520384135812f1cae3f0402c801b086e005c83c8bcb1d8d052e0448025016a052a0f4c0b50cba02240f4810303c7052c0124103805a040c0f141e9804a006c0f480170c2507a6044865d0a0e0bb20e8c35b009a2b5c5928774805b025c0268237005a17a4085824915ee22cc592832e829711dc0e940ef84822d441a34089804a005c077814b016a00940448ec700d20742044c08903d20804077c0b5078a009432e87cf002e03ba0a5c08903d2052c10080250cba1f3c29442018cba0d9c11b835b168e1fa41a381ad01ae085c10241e98cba025c0a5c0b5078a00940a58ec700d2074e00d907883a3006c839414b802e009205ac01900490226012844900de09d4034801708d501be00d8025811200cc05a806f0e52)))) (q (q (ReplayFast.packedGroup 6 0x15c83c8023010e421201bc20d004642144d8907900ee19b44f787b1033a022c01787a5006d022e6d987a320b501c6024805700ee008c842855b0ad242a4036832d0f62054409d402980ea41e41d78049000e01dc04790a900da0cb4014855b027601c41a987b08053008c842907900ae00a40348ec70cd2022a047c023210a41e402b802900d23b1c33485690117005c1628db309da35b2043c3eb20f234e400b81d3005101d6011908500ea41a4193885b2152021c02b89b1007a28447af40878046421402b8569010e0b1c85282f11ebd01d683c802b0046216c03a8dbf002e3b1c042c32702ea2be408c848106f501de83c819300ae014c00982470fa1015e03a9090805b0c3c0994023804600b402b807580fe049202bc023005a2bc4073907480971aec27186f90a96131a016c02d009a012c064810300ee028a025c0570cde01d402587cf0269012e3378097010a012c05a40758cde015c3e7822f1e1d015e337809700fe141c05580b51e1d00b63378057012d008e01184b500ea00b402bc0ab00ad00b604584b500ea013433780cd017e040c060802d043605ea01cc1a3042e0d7c06b402d818212d403a80bf0206022c016808f01b219bc06681d9047200e2047c0c1096a01d405f81030cde0334045823f0156023a06cc0c1005a022c04140d383b20362060c4b5043a01d205fc4b5046201d201cc04d0cde0ccc776855b05ea3b7a016c02d096a02ac03a402d896a01d41ad866f076200b441780df046a068c10b835f14be070a016c4b500ea015c02680bf049200e4064802d0ec2028a01cc66f096a01d402b80cd016a0ed4045804d011e0ccc11185770ed21d742ad87af0072182415b85010e1e3c9205fc4b500ea01343378057019a0ed404583b1046e08cc047833308d215dc90385830eca00e43048128811712d403a804d0cde141c18b8a4d0026022c08b80b51dce06044648e86815708b410d408b8cde141c25a8075045a086c05a8e9c8047008c06083270cde013404584f321520604120880904f623c40558055169246dc184856d18ee308415b826b0a16133409190a50ef2058c35e8c4505b6041407f8273180d02ae02680c109e642a41009161011606048db893b04f623c40118313064e0c243378159099a13548528b9f0ada09ac3bc86bd037e287c7ab82a50dbe1bec32d86250e7e0c140a04023804605bc0c684b5017e00a423b80ab035502fe045853b0d7a0654852408b818241a40268ba90046022c06980bf1ebd034e23b866f137e043417288cd0706087a05fc04d09e642a47e0856d042219bc35e812d0a7623341848ec70482005c40491c31a71022e02684f3215219bc015808b1ca23d5c06986c3030614ec7de83090ada02fa069ce511b6e41f402684f32152008c0b784b50482208400b8ec7015641ec0698fbd0ada07943798309057a4292069c66f021a059410692512149022e015804d09e642a4120880902be006c6b68d39052e2e7c165856d1b8a022c8e140c182ee008e10e818f020e063c83c804d03be13cc85480c1004618a44fb801b1b8a0b2c0748d868047034c0ef83ef030a006c0c08b9309aa4294011800f1ad9077e0c68b9d031f01340c981f900a506360c68193149a004c0298107031a0ec402691d3031e006c1738d6c831f063452681930026014c83c418d84d205de25a816f005211dc055815e82df12d45f280ab14e203840c6805282d710f4937917115a60f6c13740e588f205d202cc03d01c9010e021805882a7042c0a9404b80fe012a09bc21302dd040e3338102805b199c016412f874e025a085c04903bd0326334810a817b04bc4d040898112063a056c0bd0191011e023846c8097012c09b40558cde11e432088bf1795014e83487d104ea05dc13f8247001e0ebc5968229048e003c1d78b2d00a639044d88bf51c8a01b40438e5a80a7091c0078069008a10f40b58a33040e0c241158055215201b40d68f5f087a135c5fa82f91f7e0c1c02990a480ab0ebc2b48055058e21d485291ad11e22ce41f080ac82d710f43368f5f09ae05ac8544177a0d21f440bb9085048e01a4070800905d2393a13ac7d104ea402a13fc8cd210909d613a88cd210a091c0d7800f075e2cb47af84d7075e481413f4275848e003c1d78b2d119a421413a90a50d7209fc26b8f5e84ff26c415c8fc1215205d422f8aae84eb13544d8827e845334e41768d6c843724c418c8504834306840e385ff0389085631d820084230a74852407b97ca01a403d40bf817e470a0f0c35b0cda07820bdc66f00ea0d6c111808f046a296c0bd41f186b62eb20f1c5e30451077e10b85a083a30a2c14c416f842e2eb2095cd7705f6384208ec2bf00bd03ce019805e817f201413c40b5846219bc05a843b0cde02d403f804d017e07641d3830903a2064c00f8017149a1f5c6e582751bed02d6026866f017e07641d3802d00ae10ac10e8085011e0f0c1ae8475023a07c40e0817f062e02d205fc1d106b602fc10b835f0721023e026866f011d02fe02b804d0cde051c1c281b2811f0ccc108881310e216bc0b74083803e2f2202bc08300ae077c3ea862f011e3b7c03f815c811f015c3178bc0810718bc0ef87d500ae007c773405783be1f543148057010603cc00f8f188107077c02b8a930c5a01fc0e887d503263f8477b807f144a) (ReplayFast.packedGroup 6 0x441c8828e6522020c3c0ee406b806e015c009802321e9014e01b80570026378a01bc03700ca015c005802300a638341738df280a73804028c2e91a8900de02b800100220144008800100ae002c016800f00d608d45a880530f9e07140e48b710c3a068c15d803704060c241b5832f0696137c0688a7f01f60fa41f68267039a0b8a029c06b00ca014c00d911880a7135c00d801100ae08d4005835b0046010c4e1828c809f00440008367005a015c029801100020d9c027406b802200041b38057002600b4007835b0046005c035822d0bd601c415d82dd00da035c0278285042e19e412b825b036618240e083a110da01ba038c0570026004400085eb045a0d9c0078023171e059c0e3874d0cf2095c12d838d042e069c0f1860902fe21b4503806f89420ea40f48f0e80db01b414c8ed480db3ca47818ed7019e28ea035c0170c090196008800106ce015c016806503b6014c3cf804e80cb015c009800f00463e3c032806b07263dda035c00f0046015c0058f8f00ca064c03681811c8649bc0b5843d15561f5a032c0570026003c7bc80570016003c1748e42809f015c00881db005a0d6c032806b009e1ac2029c05301f901b67c1801b1af10196008805706b6076c06a8290809f182425680ca805b00443ea80570c3600b400381a9038e013c31783670c52008c12b880f01f6021c1af80770576185c0d782090612002c316800f045a099c503894300fe095c2fd86790b26022c407404f802200b402b804f00a308b40f0404f802200b402b861b000e06a41af8077038e0aec30b81af04120c2400587d50c5218b4317800f004600c4503826702f20ac400d806e806300441168056805b015c008800100ca07cc047805100221f5409a802300221f54033803f00ae18bc008835b046e08cc06b807703fa07cc02480830526008c008805706b618a43ea862f00ea003c05d862d0c3200b42ad82a9099a00c402784c70ba61472018c2930ab609b4437916110ea20ec15484cd0c3218042d985b106ae0a14018804f803e025a018c3bb01f2062c01883f100d900c6071807102e225845a5402d8526015c317800f00221f54314862d0c32028403e8601022a013c26484cd0b6e0efc2e6885f10e60b5c0b0803121963f8c734802d1f09013e30085f7009e14d2050c2930c32132c04b801b00d9025e14980a680fb186428585090992007c88c807d116901460088057000201940f9808f046601dc0fe8237009200fc314862d0faa18bc007835b004601fc028867904ae021c2fd880f02fe164c045408f83b232240d8408b80fe186430b874d05c20292043c07f00221f540ae40778c32004402b835b164a05f406b40519fd218bc316807f0926115c31480bb0cf2095c0ad85fb02fe164c05480771a7e35d47028ddd09b6014203bc07f002e0572032c049007e015c00887d50c5e186430b800f06b6008c3f481c50392069410281ad06d6035c0be806500fe057403b8fe9002e01fc69f8dcd1aea377470482f71bf901de02486190c2e015c008835b0fd207240e281a5040a0dac06b817d00ca01fc31687d502ba072c01f862f0c5203dc04740658c32185c02b801106b61fa40e481c5034a08141b580d702fa06b418482bb007e18bc00780490c5218b43ea806500de01dc1498087107a09c400b82d8810f49bc00b8aab1e3101de00d90ea80df01bc6b88dc90566379a037c29300da363469e8dfb026635ca036c2a102e501960118e01004600443ea806e801f015c007807700460044044806500ce01fc5e6815c80cf01bc700406580ae003c008835b00ca00fc10c80890dde055403382a7059d019e02b821900220f8c0d886170bfa075a032c057001e0044033808900c9019e02b85ab00210196008805700ca012403384690f5e08cc0a9861f23a5019e032805700920282032c01100ae021c0328067001e0d6c011806d0116025c1c68217130e093c45c81b1172205740e5808f108a03c407b82e1009e01d40fe811104a61d0406381990f16055c1ab408f8c2e008c051808f0cf2095c2fd880f0b26029639d80a5057e2434174877c814b029473a8e711cbe392c0618e72814b0ba487e40a38c2e004402b835b046e200410281ad15c2304c2fd9238812f015c0078087011600441ad82ce811f0804429818124de023c792816d0286053476f408fa2e2007c08f408b872e043c0754089827220ba043c01100ae0d6c15382ad01ae08ec008406780ae003c1d9882f0162019a03bc0110166015a039c057002219a4077406780ce01b602b80110c3202ca033c07f00ae003c0088443076620bc03991d300920d6c011806709ca01b42b9826500eb115c05d81f705a101b603f806d1dee119c1608e691fc6046c89540738022015c00783b3105e02bc2218669046e20040448217130e081430c831b049a2314265407188ae399c6f98191014a254a036c27910e601fc25a828103223924477814880cf18bc3a7405780ce0042029c62901a62cf413082ea806f0d6c3ea8235021603f421f40299b9a42dc0fa8f6c8023287c03b8023210a015c008805f057e41e2008c05700ee41e40088be500a601a42dc80e0802341e41d78049000e01d4014801100e641a401b806d010d00de011908520f20ebc01480730092001c00890691362015c03882c7214a01d401b8087a152)) (q (ReplayFast.packedGroup 6 0x1ca459f80bc804f0124001803303762e5424d82210c3a04342b282e4804b000c107801580060054010c8cd1389005600189c5076a000c019802104f247840c091b7115e01a41238015004a380c704802700be025461084d51c0a0b6c17882511c0d009e0018033076a00841238015004e0602012c00300660ed40108247002a06048b8802500be009e19382f10e2a053a012c56b05923512010c00f00d2292c0f580048013008c0058003007200840148dcf1ba606048b880251b9a28442388569000a34ec5098009008a3552012c003053e008c00780551b9d00860018033001636a40018039004a08048c68021001200140e881bd1049008601c8003004a08048c681810fea00fc0198027000a00841458825033e0834016843700760bfc040402d8046072c14d822709ae0fb40958e13136e07ba013c003004a00d400b818122e200cc01e8027005a00dc1128045848e003a01bc2a301e500b6011805f1c2a102c6fe4027804a00f401c8003006a005c100918d086e0114013820d03aa066c01d81cb039e00b401b8e26805b08947028dff005a01747034027807e009c0404045807e07ea013c027041100ee0118e0c804b00940118003006600ec6fe805b001d00ee01d800e804b00e4022800f008e000c00e820b11aa09e48f08035076a3804337804d0bce015401281591ac635a460f8285099a0314504804b1ace0b0c3ca849f0e1612dc39588c113c9012e1d788310d6e252c61c402d804638241318309061e00b2023c00f0006007402280350072142c0238e031c12127c2998e06808f000c285803500aa358c6b4849f0a66359a022c00300a2271201cc003008a00d4023804b0072007400780691a6611c46b44039800600e402780468097011c01c80030096013e019803b1389012e0228003007e19a412c8413003a003c03482bf1a9e00f407940478086000c394825d0005010e0218002808b000c0198be5008701a44e24039801e000c03489ec806f09ec8d68b3f001d00c601181e704960e3a016c0591fd100a60198d9f006a3762013c349028d008e15a8002802308f4008823d008a289c40c40218586074200fc8f515f20464298837a803730540014017801e233427b8002801f003c50e800280272cac122401189220262007c0210005002e00c8002800f142c0234005800600cc0318035000a09ec8d68019000e02346bb8d83167e35d2003c37d000500160018019004201fc6b9400380ae000c0088005139a0d6c0038217059d001e008805706b6000c00289cd005a06e415782ce800b001400180890021001600d8023000a007c003800f13b2129c084801b001615bc141846713a9003e003801f000a002c011800f0aea062400b8bbb1b35003e003801f0046003c4968023000e0254007801f001623f449440078006015c008802d06b6012400380370372085c0098166801f007c00d800300ae0044221802d001e008c04a8027037206dc10b813703ae00e4018829d005100e61698126804f007c0138003006e001c01f828500460254005802905aa119c7fa877b1ced00de001802d00ae00440d080dc8053003c00585631265009e0118095001e0a747c7401f800a004402b80030886006c016800f00463c9400f81f1026e2a5c0dc80b705de0a1400380491e1e3c0c0138ea5036a3a32013c5691d0e38e43bd8e9c803f3c9405680431e1e09ec8d680ad1d0e136418682fd051e3b72002c01b0016000c02b8011088600b40078023000a001c0308049004e007c01480371e4a00e4021cf091e023b4c74183011dfd00e67878f25007239e47518e9b06023a4a01cc27b235a07b42b085a2806f110c01880171c1a2eec6c94031802e37f46e68d751bfe38141808e06805300c418580310052275401c80371f0a0afc79d4037925200dc28c403983da3f2a01bc301144500c67928f111e5a3b6478d83011d1100a613d91ad1c42005c04e401f803e0016001802d00ae004400281e103b232240db40278cda004402b835b0642009a00fc02d00c2006c0078a2d07b209ec00f91ad1e4a024c0b6401b80060ecc41780b10121004e16682dd01ad002e001802d0022015c1ad8669046e210c00581b907ee0812005c011046e1fa402b835b042e01cc06b4003805a003c00880570046002c0098043006e00c4001882d03660a140e382bb0036065c027401b80fe0a640bc801f05b1000e02b8001002200dc1b380130016008c001823500a5000e02b8013000600440ed8031000200dc03f80430016003c01182030612072415d818104ce05e404f801b005237240b58d3a800700c40258002806300c4008805706b600e2025c0310022015c1ad8b71055e2ed2001c003006e1aec02b80110062003c0b4804b032e2d3a025c03100ae003c016803700960454008835b00020d9c001816903661aec0f0807f0026002c01184a1160613a40a28203046a070403a81990a4a0402001c0370d76015c000801100620784001802d06b603b4097880d169e01e4103836d12a22c0a029c07f00ce06048b8807f0162047c77b4037806e010e000801100ae0d6c5928ad701ae08cc18f835f0346080a01bc03700ae0004008803103c100de029803700ae004c56f80530036004411a806b00ae0d6c0008367006e0194009800b09be010c03690b521720afc7e1406d9fae) (q (ReplayFast.packedGroup 5 0x262c002800e800f003c001801d0002002400588cd1aad000600b800f0002001600382bf004900060008007001a000c0ff8035003a090441f84c5000a0044741400d800600d400080090032052c09840018006001c0128001002e006400782bf1b99001e00380030012004c60c40078042000c00480131022003c00388cd002a006c001800d006a0a5412183090576008c00f402180062714001800d006a002400980070032362c60c85a704bd006e00d8013800627140018001002627b40108013000607fc003800d004e1adc315864d000a00743888186804f000c0ff801d0002000c38885d1042900863b180068027000c00b8033000e0f3c02f400d800e000c0198be5001a005c07983cf001d0036001803300122a22003c009000600cc00681ff00263eac01e80db0046000c01980092046000481580212042404c09f902d05862f940349027000e233a010c00300662f94072800e8027000c00681ff0026006e00480010035004e001800d0026009c0108014804f000c4e2803d005e039400181ff0012262a009c00900060a24006c0010006003400980191bad004e009800e802319a400088270021004e00680030066004c5f2804100d24142009c017001a000c0178f9305be381a006c00d004e008c000800b1b9d003600b800f0006009c0158013000200cc02f802d000606048db8001006a0eb400e800b0052355463182470a160034018402d80163732015c001000600cc5f280410086407a013c013000600cc00b802717ca010407980190056003c04d8daa804f000c01a82c300260eb400c802b001e005c0178fe91aea1ca4704803101360dc42858e03094620e2009c0010012000c0198019001e005c03d8013005e3722009c0091316000a000c0230002004c0018009178d004e000800f0006002407a8001000600244c5800f0da6000400188af00120482000c023001e000c45781ff002e009401680010c0617ec1fc85910056103400982771176009a009c03300be09f439440018046003c012802d0002091c0068003002e22bc0428013000600cc00b811c8027002c70040018056000c05e81ff002e00dc000801300760ce401c403b802e004c001848b007300cc02f92490a1631dc8db828711ca1ca2009c017000600cc0dd8327004e00e405c848b027a492407d8ca90c3a04341728255002500de011800303fe005c45781bb006e01244df802700720d8c05c834f04ed00e600181bb00920c9c01380b9022604f201bc99f057e1ca2016c00f004a01a4001801704f646b401640258046002c706401581e6000a004c00b001200ec0018015030246dc0128017005b) (ReplayFast.packedGroup 0 0x180330d02000c0048001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34867 : (runProg 6 (evenMask 217) (s34867,get4 s34867 0) p34867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h73 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s34867 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3437,Z7490,(R u65 Z20 65)⟩,⟨(R u85 Z1088 85),Z5185,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨Z1852,Z6058,Z1852,Z1852⟩,⟨(R u112 Z2477 112),(R (R (R Z6858 u54 54) u68 68) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z298,Z3680,Z7605,Z298⟩,⟨(R (R Z1305 u73 73) u81 81),Z5409,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2021,Z6362,Z2021,Z2021⟩,⟨Z2802,Z7043,Z2802,Z2802⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3880,(R (R Z7759 u54 54) u118 118),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1456 96),Z5720,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2184,Z6632,Z2184,Z2184⟩,⟨Z3005,Z7146,Z3005,Z3005⟩⟩,⟨⟨Z777,Z5002,Z777,Z777⟩,⟨(R u32 Z1628 32),Z5855,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2334,(R Z6762 u68 68),Z2334,Z2334⟩,⟨(R Z3180 u54 54),Z7258,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3496,Z7523,(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1147 u118 118),Z5253,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6128,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2518 113),(R (R (R Z6874 u54 54) u68 68) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3762,Z7622,(R Z352 u67 67)⟩,⟨Z1341,Z5508,Z1341,Z1341⟩,⟨(R u112 Z2061 112),(R (R Z6432 u54 54) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2839 u115 115),Z7079,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4732,Z7786,(R (R Z643 u5 5) u9 9)⟩,⟨Z1505,Z5749,Z1505,Z1505⟩,⟨(R u75 Z2224 75),(R (R Z6682 u54 54) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3046 u115 115),Z7162,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z920,Z5061,Z920,Z920⟩,⟨(R u96 Z1653 96),Z5872,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),(R Z6796 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3235,Z7288,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3564,Z7545,(R u65 Z227 65)⟩,⟨Z1192,Z5287,Z1192,Z1192⟩,⟨Z1946,Z6174,Z1946,Z1946⟩,⟨(R (R Z2652 u50 50) u51 51),Z6904,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z404 u68 68),Z3827,Z7696,(R Z404 u68 68)⟩,⟨Z1373,Z5586,Z1373,Z1373⟩,⟨Z2121,Z6520,Z2121,Z2121⟩,⟨(R u113 Z2933 113),Z7099,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z676,Z4848,(R (R Z7823 u54 54) u118 118),Z676⟩,⟨(R u32 Z1534 32),Z5785,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),(R Z6724 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3104,Z7201,Z3104,Z3104⟩⟩,⟨⟨Z967,Z5097,Z967,Z967⟩,⟨Z1749,(R Z5974 u68 68),Z1749,Z1749⟩,⟨(R u48 Z2402 48),(R Z6814 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7418 u54 54) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z281,Z3637,Z7588,Z281⟩,⟨(R u96 Z1242 96),Z5369,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1989,Z6224,Z1989,Z1989⟩,⟨(R u49 Z2693 49),(R (R Z6987 u54 54) u118 118),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z501,Z3860,Z7717,Z501⟩,⟨(R u75 Z1406 75),Z5679,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2164,(R (R Z6582 u54 54) u118 118),Z2164,Z2164⟩,⟨Z2984,Z7129,Z2984,Z2984⟩⟩,⟨⟨Z723,Z4900,Z723,Z723⟩,⟨(R u32 Z1578 32),Z5829,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2306,(R (R (R Z6743 u54 54) u68 68) u118 118),Z2306,Z2306⟩,⟨Z3144,Z7223,Z3144,Z3144⟩⟩,⟨⟨Z1028,Z5143,Z1028,Z1028⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z6012 u54 54) u68 68) u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2435 112),(R Z6842 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3388,(R (R Z7456 u54 54) u118 118),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3449,Z7494,(R u65 Z66 65)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5192,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨(R Z1866 u68 68),Z6080,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2481 112),(R Z6862 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z308,Z3701,Z7609,Z308⟩,⟨Z1312,Z5414,Z1312,Z1312⟩,⟨Z2026,(R (R Z6384 u54 54) u118 118),Z2026,Z2026⟩,⟨Z2816,Z7049,Z2816,Z2816⟩⟩,⟨⟨(R Z588 u11 11),Z4124,Z7765,(R Z588 u11 11)⟩,⟨Z1466,Z5730,Z1466,Z1466⟩,⟨Z2188,Z6644,Z2188,Z2188⟩,⟨(R (R Z3020 u51 51) u57 57),Z7150,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5014,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1636 32),Z5859,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2338,(R Z6782 u68 68),Z2338,Z2338⟩,⟨Z3191,Z7263,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3512,Z7528,(R u3 Z148 3)⟩,⟨(R u85 Z1175 85),Z5260,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1906,Z6140,Z1906,Z1906⟩,⟨(R u113 Z2552 113),(R Z6878 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z357,Z3767,(R (R Z7626 u54 54) u118 118),Z357⟩,⟨Z1348,Z5540,Z1348,Z1348⟩,⟨(R u112 Z2070 112),Z6440,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2864 u54 54),Z7084,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z648,Z4757,(R (R Z7790 u54 54) u118 118),Z648⟩,⟨(R u85 Z1510 85),Z5760,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u75 Z2230 75),Z6692,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3051 u115 115),(R (R Z7166 u54 54) u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z925,Z5066,Z925,Z925⟩,⟨(R u96 Z1657 96),Z5926,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6801 u54 54) u68 68) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3258,Z7400,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3596,Z7551,(R u85 (R u65 Z237 65) 85)⟩,⟨(R u32 Z1209 32),Z5298,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1954,Z6194,Z1954,Z1954⟩,⟨Z2671,Z6937,Z2671,Z2671⟩⟩,⟨⟨Z472,Z3831,(R (R Z7700 u54 54) u118 118),Z472⟩,⟨Z1388,Z5624,Z1388,Z1388⟩,⟨(R Z2134 u73 73),Z6536,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 Z2939 113),Z7104,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z694,Z4861,(R (R Z7843 u54 54) u118 118),Z694⟩,⟨(R u96 Z1548 96),Z5801,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),(R Z6728 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3109,Z7208,Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5105,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1756,(R Z5986 u68 68),Z1756,Z1756⟩,⟨(R u48 Z2407 48),(R Z6829 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3326,(R (R Z7439 u54 54) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z285,Z3649,(R (R Z7592 u54 54) u118 118),Z285⟩,⟨Z1254,Z5375,Z1254,Z1254⟩,⟨Z1996,Z6298,Z1996,Z1996⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7005,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z505,Z3864,Z7729,Z505⟩,⟨(R u32 Z1425 32),Z5692,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,Z6592,Z2168,Z2168⟩,⟨Z2988,Z7133,Z2988,Z2988⟩⟩,⟨⟨Z740,Z4910,Z740,Z740⟩,⟨(R u32 Z1582 32),Z5833,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2312,(R Z6747 u68 68),Z2312,Z2312⟩,⟨Z3150,Z7238,Z3150,Z3150⟩⟩,⟨⟨(R Z1038 u68 68),Z5147,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6020 u68 68),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),(R Z6846 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3395,(R (R Z7463 u54 54) u118 118),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3455,Z7500,(R u65 Z70 65)⟩,⟨(R Z1121 u54 54),Z5211,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1870 u68 68),Z6102,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2485 112),(R Z6866 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z340,Z3708,(R (R Z7613 u54 54) u118 118),Z340⟩,⟨Z1327,Z5459,Z1327,Z1327⟩,⟨(R u48 Z2039 48),Z6414,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2823,Z7069,Z2823,Z2823⟩⟩,⟨⟨(R u75 Z595 75),Z4236,Z7773,(R u75 Z595 75)⟩,⟨(R Z1490 u21 21),Z5740,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2201,Z6660,Z2201,Z2201⟩,⟨(R (R Z3025 u51 51) u57 57),Z7154,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5020,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1645 96),Z5863,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2342,(R Z6787 u68 68),Z2342,Z2342⟩,⟨(R Z3208 u118 118),Z7268,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z158,Z3531,(R (R Z7534 u54 54) u118 118),Z158⟩,⟨Z1181,Z5264,Z1181,Z1181⟩,⟨Z1920,(R (R Z6150 u54 54) u118 118),Z1920,Z1920⟩,⟨(R Z2574 u118 118),(R Z6882 u68 68),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z375,Z3774,Z7630,Z375⟩,⟨Z1353,Z5560,Z1353,Z1353⟩,⟨(R u112 Z2076 112),Z6448,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2890 u118 118),Z7088,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z659,Z4767,Z7802,Z659⟩,⟨(R u32 Z1520 32),Z5768,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2234 75),Z6712,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3077,Z7172,Z3077,Z3077⟩⟩,⟨⟨(R Z930 u81 81),Z5070,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5954 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2377 112),(R Z6805 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3262,Z7404,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z261,Z3616,Z7562,Z261⟩,⟨(R u32 Z1218 32),Z5306,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1968,Z6204,Z1968,Z1968⟩,⟨(R Z2675 u115 115),Z6962,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3848,Z7705,(R (R Z481 u2 2) u9 9)⟩,⟨(R u75 Z1396 75),Z5644,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2141,(R (R Z6550 u54 54) u118 118),Z2141,Z2141⟩,⟨Z2959,Z7119,Z2959,Z2959⟩⟩,⟨⟨Z703,Z4867,Z703,Z703⟩,⟨(R u96 Z1558 96),Z5816,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),(R Z6734 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3126 u57 57),Z7214,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z999,Z5117,Z999,Z999⟩,⟨Z1760,(R Z5994 u68 68),Z1760,Z1760⟩,⟨(R u48 Z2411 48),(R (R (R Z6834 u54 54) u68 68) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,Z7443,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z290,Z3663,Z7596,Z290⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5389,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2010,Z6324,Z2010,Z2010⟩,⟨Z2787,Z7018,Z2787,Z2787⟩⟩,⟨⟨(R Z509 u73 73),Z3870,Z7740,(R Z509 u73 73)⟩,⟨(R u32 Z1432 32),Z5700,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2172,Z6602,Z2172,Z2172⟩,⟨Z2992,Z7137,Z2992,Z2992⟩⟩,⟨⟨(R Z749 u11 11),Z4927,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1602 96),Z5843,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2326,(R Z6754 u68 68),Z2326,Z2326⟩,⟨Z3154,Z7244,Z3154,Z3154⟩⟩,⟨⟨(R u85 Z1070 85),Z5158,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1822,(R Z6028 u68 68),Z1822,Z1822⟩,⟨(R u48 Z2466 48),(R Z6850 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3415,Z7472,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3463,Z7515,(R u3 (R u1 Z91 1) 3)⟩,⟨(R u85 Z1127 85),Z5236,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1892 u33 33),Z6114,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2508 113),(R Z6870 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3758,Z7617,(R Z347 u67 67)⟩,⟨Z1337,Z5501,Z1337,Z1337⟩,⟨(R u48 Z2047 48),Z6422,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2834 u115 115),Z7075,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z621,Z4632,(R (R Z7777 u54 54) u118 118),Z621⟩,⟨(R u85 Z1500 85),Z5744,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2214 u11 11),(R (R Z6674 u54 54) u118 118),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3035,(R (R Z7158 u54 54) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5057,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5868,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2346,(R Z6791 u68 68),Z2346,Z2346⟩,⟨Z3226,Z7274,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R Z167 u2 2),Z3555,Z7539,(R Z167 u2 2)⟩,⟨(R u85 Z1188 85),Z5272,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1925,Z6160,Z1925,Z1925⟩,⟨Z2647,(R (R Z6896 u54 54) u118 118),Z2647,Z2647⟩⟩,⟨⟨Z382,Z3820,Z7690,Z382⟩,⟨Z1359,Z5565,Z1359,Z1359⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6508,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),Z7094,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z667 u73 73),Z4789,Z7813,(R Z667 u73 73)⟩,⟨(R u32 Z1530 32),Z5779,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2248 48),(R Z6718 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3093,(R (R Z7197 u54 54) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z934 u81 81),Z5083,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5960 u68 68),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2387 112),(R Z6810 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7410,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3620,Z7580,(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z5342,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1974 u118 118),Z6212,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2679 u115 115),Z6968,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z497,Z3855,Z7711,Z497⟩,⟨Z1401,Z5652,Z1401,Z1401⟩,⟨Z2146,Z6572,Z2146,Z2146⟩,⟨(R (R Z2970 u50 50) u57 57),Z7124,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z718,Z4878,Z718,Z718⟩,⟨(R u32 Z1573 32),Z5825,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),(R Z6739 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3133,Z7219,Z3133,Z3133⟩⟩,⟨⟨Z1017,Z5138,Z1017,Z1017⟩,⟨Z1765,(R Z6004 u68 68),Z1765,Z1765⟩,⟨(R u112 Z2431 112),(R Z6838 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3341,Z7452,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z294,Z3670,(R (R Z7600 u54 54) u118 118),Z294⟩,⟨Z1293,Z5394,Z1293,Z1293⟩,⟨Z2016,Z6336,Z2016,Z2016⟩,⟨Z2795,Z7038,Z2795,Z2795⟩⟩,⟨⟨(R u75 Z548 75),Z3876,Z7745,(R u75 Z548 75)⟩,⟨(R u96 Z1446 96),Z5707,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2179,(R (R Z6612 u54 54) u118 118),Z2179,Z2179⟩,⟨Z2996,Z7141,Z2996,Z2996⟩⟩,⟨⟨Z765,Z4969,Z765,Z765⟩,⟨(R u96 Z1606 96),Z5849,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2330,(R Z6758 u68 68),Z2330,Z2330⟩,⟨Z3158,(R (R Z7252 u54 54) u118 118),Z3158,Z3158⟩⟩,⟨⟨(R u85 Z1077 85),Z5173,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1845,Z6046,Z1845,Z1845⟩,⟨(R u112 Z2473 112),(R Z6854 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3432,(R (R Z7481 u54 54) u118 118),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3439,Z7491,(R u65 Z23 65)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5186,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1856,Z6064,Z1856,Z1856⟩,⟨(R u112 Z2478 112),(R Z6859 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z299,Z3688,Z7606,Z299⟩,⟨(R (R Z1306 u73 73) u81 81),Z5411,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2022,Z6366,Z2022,Z2022⟩,⟨(R Z2810 u51 51),Z7045,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z3881,(R (R Z7760 u54 54) u118 118),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1457 96),Z5724,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2185,(R (R Z6634 u54 54) u118 118),Z2185,Z2185⟩,⟨Z3006,(R (R Z7147 u54 54) u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5007,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),Z5856,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2335,(R Z6763 u68 68),Z2335,Z2335⟩,⟨Z3181,Z7259,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R (R u3 Z113 3) u11 11),Z3500,Z7524,(R (R u3 Z113 3) u11 11)⟩,⟨Z1148,Z5257,Z1148,Z1148⟩,⟨Z1899,Z6130,Z1899,Z1899⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R (R Z6875 u54 54) u68 68) u118 118),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z353,Z3763,(R (R Z7623 u54 54) u118 118),Z353⟩,⟨Z1342,Z5511,Z1342,Z1342⟩,⟨(R u112 Z2064 112),Z6434,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,Z7080,Z2840,Z2840⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4735,(R (R Z7787 u54 54) u118 118),(R (R Z644 u5 5) u9 9)⟩,⟨(R u85 Z1506 85),Z5752,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2226,(R (R Z6684 u54 54) u118 118),Z2226,Z2226⟩,⟨(R Z3047 u115 115),(R (R Z7163 u54 54) u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z921,Z5062,Z921,Z921⟩,⟨(R u96 Z1654 96),(R Z5875 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2360 48),(R Z6797 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3236,Z7289,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3566,(R (R Z7547 u54 54) u118 118),(R u65 Z231 65)⟩,⟨Z1193,Z5289,Z1193,Z1193⟩,⟨(R Z1948 u54 54),Z6182,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2668,(R (R Z6912 u54 54) u118 118),Z2668,Z2668⟩⟩,⟨⟨(R Z405 u68 68),Z3828,Z7697,(R Z405 u68 68)⟩,⟨Z1375,Z5595,Z1375,Z1375⟩,⟨Z2130,Z6524,Z2130,Z2130⟩,⟨(R u113 Z2934 113),Z7100,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z678,Z4849,(R (R Z7824 u54 54) u118 118),Z678⟩,⟨(R u32 Z1535 32),Z5787,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),(R Z6725 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,Z7202,Z3105,Z3105⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5101,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1750,(R Z5978 u68 68),Z1750,Z1750⟩,⟨(R u48 Z2403 48),(R Z6815 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7434,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z282,Z3639,Z7589,Z282⟩,⟨(R u96 Z1244 96),Z5370,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1990,Z6228,Z1990,Z1990⟩,⟨(R u49 Z2698 49),Z6991,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z502,Z3861,(R (R Z7723 u54 54) u118 118),Z502⟩,⟨Z1408,Z5681,Z1408,Z1408⟩,⟨Z2165,(R (R Z6584 u54 54) u118 118),Z2165,Z2165⟩,⟨Z2985,Z7130,Z2985,Z2985⟩⟩,⟨⟨Z724,Z4902,Z724,Z724⟩,⟨(R u32 Z1579 32),Z5830,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2308,(R Z6744 u68 68),Z2308,Z2308⟩,⟨Z3145,Z7224,Z3145,Z3145⟩⟩,⟨⟨Z1030,Z5144,Z1030,Z1030⟩,⟨Z1796,(R Z6014 u68 68),Z1796,Z1796⟩,⟨(R u112 Z2436 112),(R (R (R Z6843 u54 54) u68 68) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3392,Z7457,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3451,(R (R Z7496 u54 54) u118 118),(R u65 Z67 65)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5197,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨(R Z1867 u68 68),(R (R Z6084 u54 54) u118 118),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u112 Z2482 112),(R Z6863 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z309,Z3703,Z7610,Z309⟩,⟨Z1315,Z5416,Z1315,Z1315⟩,⟨Z2027,Z6388,Z2027,Z2027⟩,⟨Z2817,Z7050,Z2817,Z2817⟩⟩,⟨⟨(R Z590 u11 11),Z4148,Z7769,(R Z590 u11 11)⟩,⟨Z1476,Z5731,Z1476,Z1476⟩,⟨Z2189,Z6648,Z2189,Z2189⟩,⟨(R (R Z3021 u51 51) u57 57),Z7151,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5016,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1642 32),Z5860,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2339,(R Z6783 u68 68),Z2339,Z2339⟩,⟨Z3194,Z7264,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3514,Z7529,(R u3 Z149 3)⟩,⟨(R u85 Z1177 85),Z5261,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1912,Z6142,Z1912,Z1912⟩,⟨(R u113 Z2556 113),(R Z6879 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z359,Z3769,Z7627,Z359⟩,⟨Z1349,Z5541,Z1349,Z1349⟩,⟨(R u112 Z2071 112),Z6442,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2865,Z7085,Z2865,Z2865⟩⟩,⟨⟨Z653,Z4758,Z7793,Z653⟩,⟨Z1511,Z5764,Z1511,Z1511⟩,⟨(R u75 Z2231 75),Z6696,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3052,Z7167,Z3052,Z3052⟩⟩,⟨⟨Z926,Z5067,Z926,Z926⟩,⟨(R u96 Z1658 96),(R (R Z5934 u54 54) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2364 48),(R Z6802 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3259,Z7401,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3613,Z7556,(R u65 Z238 65)⟩,⟨(R u32 Z1212 32),Z5303,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1955,Z6196,Z1955,Z1955⟩,⟨Z2672,Z6939,Z2672,Z2672⟩⟩,⟨⟨Z475,Z3832,Z7701,Z475⟩,⟨(R u75 Z1389 75),Z5627,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R Z2135 u73 73),Z6544,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2942,Z7105,Z2942,Z2942⟩⟩,⟨⟨Z695,Z4863,(R (R Z7845 u54 54) u118 118),Z695⟩,⟨(R u96 Z1549 96),Z5811,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),(R Z6729 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3114,Z7211,Z3114,Z3114⟩⟩,⟨⟨Z989,Z5110,Z989,Z989⟩,⟨Z1757,(R Z5988 u68 68),Z1757,Z1757⟩,⟨(R u48 Z2408 48),(R Z6830 u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3328,Z7440,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z286,Z3654,Z7593,Z286⟩,⟨Z1255,Z5377,Z1255,Z1255⟩,⟨Z2002,Z6300,Z2002,Z2002⟩,⟨(R u113 Z2724 113),Z7008,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z506 u73 73),Z3866,(R (R Z7736 u54 54) u118 118),(R Z506 u73 73)⟩,⟨(R u32 Z1426 32),Z5694,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2169,Z6596,Z2169,Z2169⟩,⟨Z2989,Z7134,Z2989,Z2989⟩⟩,⟨⟨(R Z746 u11 11),Z4911,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1599 96),Z5834,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2313,(R Z6750 u68 68),Z2313,Z2313⟩,⟨Z3151,Z7239,Z3151,Z3151⟩⟩,⟨⟨(R Z1039 u68 68),Z5148,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6022 u68 68),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),(R Z6847 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3397,Z7466,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3456,Z7512,(R u65 Z71 65)⟩,⟨(R u85 Z1122 85),Z5217,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1871,Z6104,Z1871,Z1871⟩,⟨(R u112 Z2487 112),(R Z6867 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z341,Z3710,Z7614,Z341⟩,⟨Z1333,Z5464,Z1333,Z1333⟩,⟨(R u48 Z2041 48),Z6416,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2827,Z7071,Z2827,Z2827⟩⟩,⟨⟨(R u75 Z601 75),Z4512,Z7774,(R u75 Z601 75)⟩,⟨(R u85 Z1497 85),Z5741,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2203,Z6664,Z2203,Z2203⟩,⟨Z3028,Z7155,Z3028,Z3028⟩⟩,⟨⟨Z883,Z5028,Z883,Z883⟩,⟨(R u96 Z1646 96),Z5864,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2343,(R (R (R Z6788 u54 54) u68 68) u118 118),Z2343,Z2343⟩,⟨(R Z3210 u118 118),Z7270,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z159,Z3533,Z7535,Z159⟩,⟨(R u85 Z1185 85),Z5265,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1922,(R (R Z6152 u54 54) u118 118),Z1922,Z1922⟩,⟨Z2628,(R Z6883 u68 68),Z2628,Z2628⟩⟩,⟨⟨Z377,Z3793,Z7631,Z377⟩,⟨Z1354,Z5562,Z1354,Z1354⟩,⟨Z2079,Z6496,Z2079,Z2079⟩,⟨Z2891,(R (R Z7090 u54 54) u118 118),Z2891,Z2891⟩⟩,⟨⟨Z660,Z4773,(R (R Z7808 u54 54) u118 118),Z660⟩,⟨(R u32 Z1521 32),Z5770,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2235 75),(R Z6713 u68 68),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3078,Z7191,Z3078,Z3078⟩⟩,⟨⟨(R Z931 u81 81),Z5071,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5955 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2378 112),(R Z6807 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3264,(R (R Z7406 u54 54) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z262,Z3617,Z7563,Z262⟩,⟨(R u32 Z1221 32),Z5309,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1971 u118 118),Z6206,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2676 u115 115),Z6964,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3849,(R (R Z7707 u54 54) u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨Z1397,Z5645,Z1397,Z1397⟩,⟨Z2143,(R (R Z6552 u54 54) u118 118),Z2143,Z2143⟩,⟨Z2962,Z7120,Z2962,Z2962⟩⟩,⟨⟨Z704,Z4868,Z704,Z704⟩,⟨(R u96 Z1559 96),Z5820,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),(R Z6735 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3130 u57 57),Z7216,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1005,Z5122,Z1005,Z1005⟩,⟨Z1761,(R Z5996 u68 68),Z1761,Z1761⟩,⟨(R u112 Z2428 112),(R Z6835 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,Z7445,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z291,Z3665,Z7597,Z291⟩,⟨Z1281,Z5391,Z1281,Z1281⟩,⟨Z2013,Z6328,Z2013,Z2013⟩,⟨Z2789,Z7020,Z2789,Z2789⟩⟩,⟨⟨(R Z510 u73 73),Z3871,Z7741,(R Z510 u73 73)⟩,⟨(R u96 Z1440 96),Z5702,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,Z6604,Z2176,Z2176⟩,⟨Z2993,Z7138,Z2993,Z2993⟩⟩,⟨⟨(R u75 Z761 75),Z4932,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1603 96),Z5845,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2327,(R Z6755 u68 68),Z2327,Z2327⟩,⟨Z3155,Z7245,Z3155,Z3155⟩⟩,⟨⟨(R u85 Z1071 85),Z5160,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨(R u48 Z2467 48),(R (R (R Z6851 u54 54) u68 68) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3417,(R (R Z7474 u54 54) u118 118),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3488,Z7516,(R u3 (R u1 Z92 1) 3)⟩,⟨(R u85 Z1129 85),Z5237,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6118,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2509 113),(R Z6871 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3759,(R (R Z7618 u54 54) u118 118),(R Z348 u67 67)⟩,⟨Z1338,Z5502,Z1338,Z1338⟩,⟨(R u48 Z2048 48),Z6424,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2835 u115 115),Z7076,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z622,Z4644,Z7779,Z622⟩,⟨(R u85 Z1501 85),Z5745,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2217,(R (R Z6676 u54 54) u118 118),Z2217,Z2217⟩,⟨Z3037,Z7159,Z3037,Z3037⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5058,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5869,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2347,(R Z6792 u68 68),Z2347,Z2347⟩,⟨Z3228,Z7276,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3559,Z7542,(R u65 Z221 65)⟩,⟨(R u85 Z1189 85),Z5274,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1929,Z6161,Z1929,Z1929⟩,⟨Z2648,Z6897,Z2648,Z2648⟩⟩,⟨⟨(R Z400 u68 68),Z3821,(R (R Z7692 u54 54) u118 118),(R Z400 u68 68)⟩,⟨Z1360,Z5580,Z1360,Z1360⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6512,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),Z7096,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z669 u73 73),Z4803,Z7815,(R Z669 u73 73)⟩,⟨(R u32 Z1531 32),Z5780,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2249 48),(R Z6720 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3099,Z7198,Z3099,Z3099⟩⟩,⟨⟨Z936,Z5087,Z936,Z936⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5962 u68 68),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2388 112),(R Z6811 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7413,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3632,Z7582,(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),Z5362,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1975 u118 118),(R (R Z6214 u54 54) u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2680,Z6970,Z2680,Z2680⟩⟩,⟨⟨Z498,Z3856,Z7714,Z498⟩,⟨(R u75 Z1402 75),Z5658,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2156,Z6574,Z2156,Z2156⟩,⟨(R (R Z2971 u50 50) u57 57),Z7125,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z719,Z4880,Z719,Z719⟩,⟨(R u32 Z1574 32),Z5826,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,(R Z6740 u68 68),Z2295,Z2295⟩,⟨Z3139,Z7220,Z3139,Z3139⟩⟩,⟨⟨Z1019,Z5140,Z1019,Z1019⟩,⟨(R u3 Z1772 3),(R Z6006 u68 68),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2432 112),(R Z6839 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3357,Z7453,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z295,Z3672,Z7601,Z295⟩,⟨(R (R Z1301 u73 73) u81 81),Z5400,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2017,Z6340,Z2017,Z2017⟩,⟨Z2796,Z7039,Z2796,Z2796⟩⟩,⟨⟨(R u75 Z557 75),Z3877,Z7747,(R u75 Z557 75)⟩,⟨(R u96 Z1450 96),Z5712,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2180,Z6616,Z2180,Z2180⟩,⟨Z2997,Z7143,Z2997,Z2997⟩⟩,⟨⟨(R u75 Z767 75),Z4981,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1607 96),Z5851,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2331,(R (R (R Z6759 u54 54) u68 68) u118 118),Z2331,Z2331⟩,⟨Z3164,Z7253,Z3164,Z3164⟩⟩,⟨⟨(R u85 Z1078 85),Z5178,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z1846,Z6048,Z1846,Z1846⟩,⟨(R u112 Z2474 112),(R Z6855 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3433,(R (R Z7482 u54 54) u118 118),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3445,Z7492,(R u65 Z30 65)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5189,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1858,Z6076,Z1858,Z1858⟩,⟨(R u112 Z2479 112),(R Z6860 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z300,Z3697,(R (R Z7607 u54 54) u118 118),Z300⟩,⟨Z1307,Z5412,Z1307,Z1307⟩,⟨Z2024,Z6380,Z2024,Z2024⟩,⟨(R Z2813 u51 51),Z7046,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3885,(R (R Z7761 u54 54) u118 118),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1458 96),Z5726,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2186,(R (R Z6636 u54 54) u118 118),Z2186,Z2186⟩,⟨Z3009,Z7148,Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5012,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1631 32),Z5857,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2336,(R Z6779 u68 68),Z2336,Z2336⟩,⟨(R Z3182 u54 54),Z7261,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3506,Z7525,(R u3 Z146 3)⟩,⟨Z1167,Z5258,Z1167,Z1167⟩,⟨Z1900,Z6132,Z1900,Z1900⟩,⟨(R u113 Z2550 113),(R (R (R Z6876 u54 54) u68 68) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z354,Z3764,(R (R Z7624 u54 54) u118 118),Z354⟩,⟨Z1343,Z5513,Z1343,Z1343⟩,⟨(R u112 Z2065 112),Z6436,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2846,Z7081,Z2846,Z2846⟩⟩,⟨⟨Z646,Z4741,(R (R Z7788 u54 54) u118 118),Z646⟩,⟨(R u85 Z1507 85),Z5757,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u75 Z2228 75),(R (R Z6686 u54 54) u118 118),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3049 u115 115),(R (R Z7164 u54 54) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z922,Z5063,Z922,Z922⟩,⟨(R u96 Z1655 96),Z5883,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2361 48),(R Z6798 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3248,Z7291,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3572,Z7548,(R u85 (R u65 Z232 65) 85)⟩,⟨Z1199,Z5291,Z1199,Z1199⟩,⟨(R Z1950 u54 54),Z6184,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2669,Z6933,Z2669,Z2669⟩⟩,⟨⟨Z459,Z3829,Z7698,Z459⟩,⟨(R Z1381 u11 11),Z5597,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R Z2131 u73 73),Z6528,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 Z2936 113),Z7101,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z692,Z4854,(R (R Z7826 u54 54) u118 118),Z692⟩,⟨(R u96 Z1546 96),Z5788,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z6726 u54 54) u68 68) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3107,Z7205,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5103,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1751,(R Z5979 u68 68),Z1751,Z1751⟩,⟨(R u48 Z2404 48),(R Z6816 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3318,Z7435,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z283,Z3641,Z7590,Z283⟩,⟨(R u96 Z1245 96),Z5373,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1991,Z6232,Z1991,Z1991⟩,⟨(R u113 Z2718 113),(R (R Z6996 u54 54) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z503,Z3862,Z7727,Z503⟩,⟨(R u32 Z1419 32),Z5684,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2166,Z6588,Z2166,Z2166⟩,⟨Z2986,Z7131,Z2986,Z2986⟩⟩,⟨⟨Z738,Z4903,Z738,Z738⟩,⟨(R u32 Z1580 32),Z5831,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2310,(R Z6745 u68 68),Z2310,Z2310⟩,⟨Z3146,Z7225,Z3146,Z3146⟩⟩,⟨⟨(R Z1036 u68 68),Z5145,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1812 u115 115),(R Z6016 u68 68),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2437 112),(R Z6844 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,Z7459,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3452,Z7497,(R u65 Z68 65)⟩,⟨Z1095,Z5198,Z1095,Z1095⟩,⟨(R Z1868 u68 68),Z6092,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u112 Z2483 112),(R (R (R Z6864 u54 54) u68 68) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z310,Z3704,Z7611,Z310⟩,⟨Z1316,Z5417,Z1316,Z1316⟩,⟨Z2028,Z6392,Z2028,Z2028⟩,⟨Z2821,Z7052,Z2821,Z2821⟩⟩,⟨⟨Z591,Z4172,(R (R Z7771 u54 54) u118 118),Z591⟩,⟨Z1482,Z5733,Z1482,Z1482⟩,⟨Z2192,Z6652,Z2192,Z2192⟩,⟨(R (R Z3023 u51 51) u57 57),Z7152,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5017,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1643 96),Z5861,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2340,(R Z6784 u68 68),Z2340,Z2340⟩,⟨(R Z3206 u118 118),Z7265,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3527,Z7530,(R u3 Z150 3)⟩,⟨(R u85 Z1178 85),Z5262,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1918,Z6144,Z1918,Z1918⟩,⟨(R u113 Z2557 113),(R Z6880 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z360,Z3771,Z7628,Z360⟩,⟨Z1350,Z5543,Z1350,Z1350⟩,⟨(R u112 Z2073 112),Z6444,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2866 u54 54),Z7086,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z654,Z4761,(R (R Z7798 u54 54) u118 118),Z654⟩,⟨(R u85 Z1512 85),Z5765,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2232,Z6700,Z2232,Z2232⟩,⟨Z3054,Z7168,Z3054,Z3054⟩⟩,⟨⟨Z927,Z5068,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5951,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2375 112),(R Z6803 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,Z7402,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3614,(R (R Z7557 u54 54) u118 118),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1215 32),Z5304,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1957,Z6198,Z1957,Z1957⟩,⟨Z2673,(R (R Z6941 u54 54) u118 118),Z2673,Z2673⟩⟩,⟨⟨Z478,Z3842,Z7703,Z478⟩,⟨(R u75 Z1394 75),Z5634,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2136,Z6546,Z2136,Z2136⟩,⟨Z2946,Z7106,Z2946,Z2946⟩⟩,⟨⟨Z697,Z4865,Z7851,Z697⟩,⟨(R u96 Z1556 96),Z5813,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),(R Z6730 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3115,Z7212,Z3115,Z3115⟩⟩,⟨⟨Z992,Z5114,Z992,Z992⟩,⟨Z1758,(R Z5990 u68 68),Z1758,Z1758⟩,⟨(R u48 Z2409 48),(R Z6831 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,Z7441,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z287,Z3660,Z7594,Z287⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5380,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2004,Z6310,Z2004,Z2004⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7013,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R Z507 u73 73),Z3868,Z7737,(R Z507 u73 73)⟩,⟨(R u32 Z1430 32),Z5696,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z6598,Z2170,Z2170⟩,⟨Z2990,Z7135,Z2990,Z2990⟩⟩,⟨⟨(R Z747 u11 11),Z4916,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1600 96),Z5836,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,(R Z6751 u68 68),Z2314,Z2314⟩,⟨Z3152,Z7240,Z3152,Z3152⟩⟩,⟨⟨(R Z1040 u68 68),Z5150,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1818,(R Z6024 u68 68),Z1818,Z1818⟩,⟨(R u48 Z2461 48),(R Z6848 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3399,Z7467,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3460,Z7513,(R Z87 u68 68)⟩,⟨(R u85 Z1124 85),Z5224,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1873,Z6110,Z1873,Z1873⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6868 u68 68),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z342,Z3716,Z7615,Z342⟩,⟨Z1335,Z5480,Z1335,Z1335⟩,⟨(R u48 Z2044 48),Z6418,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2828,Z7072,Z2828,Z2828⟩⟩,⟨⟨(R Z617 u68 68),Z4536,Z7775,(R Z617 u68 68)⟩,⟨Z1498,Z5742,Z1498,Z1498⟩,⟨Z2206,Z6668,Z2206,Z2206⟩,⟨Z3031,Z7156,Z3031,Z3031⟩⟩,⟨⟨Z894,Z5053,Z894,Z894⟩,⟨(R u96 Z1647 96),Z5865,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2344,(R Z6789 u68 68),Z2344,Z2344⟩,⟨Z3222,Z7271,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z160,Z3536,Z7537,Z160⟩,⟨(R u85 Z1186 85),Z5266,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1923,Z6156,Z1923,Z1923⟩,⟨Z2645,Z6888,Z2645,Z2645⟩⟩,⟨⟨Z378,Z3794,Z7688,Z378⟩,⟨Z1355,Z5563,Z1355,Z1355⟩,⟨Z2083,Z6500,Z2083,Z2083⟩,⟨(R Z2892 u118 118),Z7092,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z665 u73 73),Z4774,(R (R Z7810 u54 54) u118 118),(R Z665 u73 73)⟩,⟨(R u32 Z1522 32),Z5771,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2236,(R Z6716 u68 68),Z2236,Z2236⟩,⟨Z3080,Z7193,Z3080,Z3080⟩⟩,⟨⟨(R Z932 u81 81),Z5072,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1712,(R Z5956 u68 68),Z1712,Z1712⟩,⟨(R u112 Z2385 112),(R Z6808 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7407,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z263,Z3618,Z7578,Z263⟩,⟨(R u96 Z1229 96),Z5312,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1972,Z6208,Z1972,Z1972⟩,⟨(R Z2677 u115 115),Z6965,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3852,Z7708,(R (R Z484 u2 2) u9 9)⟩,⟨(R u75 Z1398 75),Z5646,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2144,Z6558,Z2144,Z2144⟩,⟨Z2965,Z7121,Z2965,Z2965⟩⟩,⟨⟨Z714,Z4869,Z714,Z714⟩,⟨(R u96 Z1560 96),Z5823,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),(R Z6737 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3131 u57 57),Z7217,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1015,Z5127,Z1015,Z1015⟩,⟨Z1762,(R Z5998 u68 68),Z1762,Z1762⟩,⟨(R u112 Z2429 112),(R Z6836 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3339,Z7446,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z292,Z3666,Z7598,Z292⟩,⟨Z1284,Z5392,Z1284,Z1284⟩,⟨Z2014,(R (R Z6330 u54 54) u118 118),Z2014,Z2014⟩,⟨Z2790,Z7021,Z2790,Z2790⟩⟩,⟨⟨(R u75 Z544 75),Z3874,(R (R Z7743 u54 54) u118 118),(R u75 Z544 75)⟩,⟨(R u96 Z1444 96),Z5704,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2177,Z6606,Z2177,Z2177⟩,⟨Z2994,Z7139,Z2994,Z2994⟩⟩,⟨⟨(R u75 Z762 75),Z4942,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1604 96),Z5846,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2328,(R Z6756 u68 68),Z2328,Z2328⟩,⟨Z3156,Z7246,Z3156,Z3156⟩⟩,⟨⟨(R u85 Z1072 85),Z5164,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1834,Z6034,Z1834,Z1834⟩,⟨(R u48 Z2471 48),(R Z6852 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3418,(R (R Z7479 u54 54) u118 118),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3493,(R (R Z7517 u54 54) u118 118),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1133,Z5242,Z1133,Z1133⟩,⟨(R (R Z1894 u5 5) u33 33),Z6120,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2515 113),(R Z6872 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3760,Z7619,(R Z349 u67 67)⟩,⟨Z1339,Z5503,Z1339,Z1339⟩,⟨(R u48 Z2050 48),Z6428,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2836 u115 115),(R (R Z7077 u54 54) u118 118),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z628,Z4648,Z7781,Z628⟩,⟨Z1502,Z5746,Z1502,Z1502⟩,⟨(R u75 Z2219 75),(R (R Z6678 u54 54) u118 118),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3041,Z7160,Z3041,Z3041⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5059,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5870,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2349 48),(R Z6793 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3229,Z7277,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3560,Z7543,(R u65 Z225 65)⟩,⟨(R u85 Z1190 85),Z5280,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1931,Z6164,Z1931,Z1931⟩,⟨(R (R Z2649 u50 50) u51 51),Z6898,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z401 u68 68),Z3822,Z7693,(R Z401 u68 68)⟩,⟨Z1364,Z5581,Z1364,Z1364⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6514 u54 54) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2928 113),Z7097,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z670 u73 73),Z4812,Z7816,(R Z670 u73 73)⟩,⟨(R u32 Z1532 32),Z5783,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),(R Z6722 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3101,Z7199,Z3101,Z3101⟩⟩,⟨⟨(R u3 Z944 3),Z5091,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5964 u68 68),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R Z6812 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7414,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z276,Z3633,(R (R Z7583 u54 54) u118 118),Z276⟩,⟨(R u96 Z1238 96),Z5363,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1976 u118 118),(R (R Z6216 u54 54) u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2681,Z6983,Z2681,Z2681⟩⟩,⟨⟨Z499,Z3858,Z7715,Z499⟩,⟨(R u75 Z1403 75),Z5661,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2159,Z6578,Z2159,Z2159⟩,⟨Z2978,Z7127,Z2978,Z2978⟩⟩,⟨⟨Z720,Z4882,Z720,Z720⟩,⟨(R u32 Z1575 32),Z5827,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2303,(R Z6741 u68 68),Z2303,Z2303⟩,⟨Z3141,Z7221,Z3141,Z3141⟩⟩,⟨⟨Z1022,Z5141,Z1022,Z1022⟩,⟨(R u3 Z1774 3),(R Z6008 u68 68),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2433 112),(R Z6840 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3375,Z7454,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z296,Z3675,Z7603,Z296⟩,⟨(R Z1302 u81 81),Z5402,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2019,Z6344,Z2019,Z2019⟩,⟨Z2797,Z7040,Z2797,Z2797⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3878,(R (R Z7749 u54 54) u118 118),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1451 96),Z5713,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2182,Z6624,Z2182,Z2182⟩,⟨Z2998,Z7144,Z2998,Z2998⟩⟩,⟨⟨(R u75 Z768 75),Z4992,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1608 96),Z5852,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2332,(R Z6760 u68 68),Z2332,Z2332⟩,⟨Z3165,Z7255,Z3165,Z3165⟩⟩,⟨⟨(R u85 Z1082 85),Z5183,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1847,Z6050,Z1847,Z1847⟩,⟨(R u112 Z2475 112),(R Z6856 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3434,Z7485,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3447,Z7493,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5191,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z1865,Z6078,Z1865,Z1865⟩,⟨(R u112 Z2480 112),(R Z6861 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u3 Z305 3),Z3699,Z7608,(R u3 Z305 3)⟩,⟨Z1309,Z5413,Z1309,Z1309⟩,⟨Z2025,(R (R Z6382 u54 54) u118 118),Z2025,Z2025⟩,⟨Z2815,(R (R Z7048 u54 54) u118 118),Z2815,Z2815⟩⟩,⟨⟨Z565,Z3886,(R (R Z7762 u54 54) u118 118),Z565⟩,⟨Z1463,Z5727,Z1463,Z1463⟩,⟨Z2187,Z6640,Z2187,Z2187⟩,⟨Z3018,Z7149,Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5013,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1632 32),Z5858,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2337,(R Z6780 u68 68),Z2337,Z2337⟩,⟨(R Z3184 u54 54),Z7262,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3510,Z7527,(R u3 Z147 3)⟩,⟨Z1173,Z5259,Z1173,Z1173⟩,⟨Z1901,Z6136,Z1901,Z1901⟩,⟨(R u113 Z2551 113),(R (R (R Z6877 u54 54) u68 68) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z356,Z3765,(R (R Z7625 u54 54) u118 118),Z356⟩,⟨Z1347,Z5537,Z1347,Z1347⟩,⟨(R u112 Z2067 112),Z6438,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2847,Z7082,Z2847,Z2847⟩⟩,⟨⟨Z647,Z4751,(R (R Z7789 u54 54) u118 118),Z647⟩,⟨(R u85 Z1509 85),Z5758,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2229,(R (R Z6688 u54 54) u118 118),Z2229,Z2229⟩,⟨(R Z3050 u115 115),(R (R Z7165 u54 54) u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z923,Z5065,Z923,Z923⟩,⟨(R u96 Z1656 96),Z5887,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2362 48),(R Z6799 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3252,Z7292,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3591,Z7549,(R u65 Z233 65)⟩,⟨(R u32 Z1203 32),Z5293,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1951,Z6190,Z1951,Z1951⟩,⟨Z2670,Z6935,Z2670,Z2670⟩⟩,⟨⟨Z471,Z3830,Z7699,Z471⟩,⟨(R Z1383 u11 11),Z5603,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2133 u73 73),Z6534,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u113 Z2937 113),(R (R Z7102 u54 54) u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z693,Z4859,Z7829,Z693⟩,⟨(R u96 Z1547 96),Z5797,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),(R Z6727 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3108,Z7207,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5104,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1753,(R Z5980 u68 68),Z1753,Z1753⟩,⟨(R u48 Z2405 48),(R Z6817 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3322,Z7437,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z284,Z3644,Z7591,Z284⟩,⟨(R u96 Z1247 96),Z5374,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1993,Z6294,Z1993,Z1993⟩,⟨(R u113 Z2719 113),(R (R Z7004 u54 54) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,Z3863,Z7728,Z504⟩,⟨(R u32 Z1420 32),Z5686,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z6590,Z2167,Z2167⟩,⟨Z2987,(R (R Z7132 u54 54) u118 118),Z2987,Z2987⟩⟩,⟨⟨Z739,Z4904,Z739,Z739⟩,⟨(R u32 Z1581 32),Z5832,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2311,(R Z6746 u68 68),Z2311,Z2311⟩,⟨Z3147,Z7226,Z3147,Z3147⟩⟩,⟨⟨Z1037,Z5146,Z1037,Z1037⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6018 u68 68),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2456 48),(R Z6845 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3394,Z7460,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3454,Z7498,(R u65 Z69 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5203,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z1869 u68 68),Z6096,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2484 112),(R Z6865 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z324 u5 5),Z3706,Z7612,(R Z324 u5 5)⟩,⟨Z1317,Z5453,Z1317,Z1317⟩,⟨Z2029,Z6408,Z2029,Z2029⟩,⟨Z2822,Z7068,Z2822,Z2822⟩⟩,⟨⟨(R u75 Z594 75),Z4212,Z7772,(R u75 Z594 75)⟩,⟨Z1485,Z5738,Z1485,Z1485⟩,⟨Z2197,(R (R Z6656 u54 54) u118 118),Z2197,Z2197⟩,⟨(R Z3024 u51 51),(R (R Z7153 u54 54) u118 118),(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5019,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1644 96),Z5862,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2341,(R Z6786 u68 68),Z2341,Z2341⟩,⟨Z3207,(R (R Z7267 u54 54) u118 118),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3528,Z7531,(R u3 Z151 3)⟩,⟨Z1180,Z5263,Z1180,Z1180⟩,⟨Z1919,Z6148,Z1919,Z1919⟩,⟨(R u113 Z2558 113),(R Z6881 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z374,Z3773,Z7629,Z374⟩,⟨Z1351,Z5558,Z1351,Z1351⟩,⟨(R u112 Z2074 112),Z6446,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2888 u118 118),Z7087,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z658,Z4763,Z7799,Z658⟩,⟨Z1515,Z5767,Z1515,Z1515⟩,⟨(R u75 Z2233 75),Z6710,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3075,Z7169,Z3075,Z3075⟩⟩,⟨⟨Z928,Z5069,Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5953 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2376 112),(R Z6804 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3261,Z7403,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z247,Z3615,(R (R Z7560 u54 54) u118 118),Z247⟩,⟨(R u32 Z1216 32),Z5305,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1959,Z6200,Z1959,Z1959⟩,⟨Z2674,Z6946,Z2674,Z2674⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3847,Z7704,(R (R Z480 u2 2) u9 9)⟩,⟨Z1395,Z5637,Z1395,Z1395⟩,⟨Z2138,Z6548,Z2138,Z2138⟩,⟨Z2958,Z7118,Z2958,Z2958⟩⟩,⟨⟨Z702,Z4866,Z702,Z702⟩,⟨(R u96 Z1557 96),Z5815,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),(R Z6731 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3121,Z7213,Z3121,Z3121⟩⟩,⟨⟨Z993,Z5116,Z993,Z993⟩,⟨Z1759,(R Z5992 u68 68),Z1759,Z1759⟩,⟨(R u48 Z2410 48),(R Z6832 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,Z7442,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z289,Z3661,Z7595,Z289⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5381,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2009,Z6320,Z2009,Z2009⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (R Z7017 u54 54) u118 118),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R Z508 u73 73),Z3869,Z7738,(R Z508 u73 73)⟩,⟨(R u32 Z1431 32),Z5697,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2171,Z6600,Z2171,Z2171⟩,⟨Z2991,Z7136,Z2991,Z2991⟩⟩,⟨⟨Z748,Z4926,Z748,Z748⟩,⟨(R u96 Z1601 96),Z5837,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2315,(R Z6753 u68 68),Z2315,Z2315⟩,⟨Z3153,Z7241,Z3153,Z3153⟩⟩,⟨⟨(R Z1041 u68 68),Z5152,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1821,(R Z6026 u68 68),Z1821,Z1821⟩,⟨(R u48 Z2465 48),(R Z6849 u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3412,(R (R Z7469 u54 54) u118 118),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3462,Z7514,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u85 Z1126 85),Z5230,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1879,Z6112,Z1879,Z1879⟩,⟨(R u113 Z2507 113),(R (R (R Z6869 u54 54) u68 68) u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z346,Z3756,Z7616,Z346⟩,⟨Z1336,Z5489,Z1336,Z1336⟩,⟨(R u48 Z2045 48),Z6420,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2833,Z7073,Z2833,Z2833⟩⟩,⟨⟨Z618,Z4620,Z7776,Z618⟩,⟨Z1499,Z5743,Z1499,Z1499⟩,⟨(R Z2211 u11 11),Z6672,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3032,Z7157,Z3032,Z3032⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5056,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1648 96),Z5867,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2345,(R Z6790 u68 68),Z2345,Z2345⟩,⟨Z3225,(R (R Z7273 u54 54) u118 118),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z161,Z3553,Z7538,Z161⟩,⟨(R u85 Z1187 85),Z5267,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1924,Z6158,Z1924,Z1924⟩,⟨Z2646,Z6894,Z2646,Z2646⟩⟩,⟨⟨Z379,Z3800,Z7689,Z379⟩,⟨Z1356,Z5564,Z1356,Z1356⟩,⟨Z2084,Z6504,Z2084,Z2084⟩,⟨(R u113 Z2921 113),Z7093,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z666 u73 73),Z4779,(R (R Z7811 u54 54) u118 118),(R Z666 u73 73)⟩,⟨(R u32 Z1523 32),Z5778,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),(R Z6717 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3081,Z7195,Z3081,Z3081⟩⟩,⟨⟨(R Z933 u81 81),Z5078,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1723,(R Z5958 u68 68),Z1723,Z1723⟩,⟨(R u112 Z2386 112),(R Z6809 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7409,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z267,Z3619,Z7579,Z267⟩,⟨(R u96 Z1232 96),Z5337,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1973 u118 118),Z6210,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2678 u115 115),(R (R Z6966 u54 54) u118 118),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z496,Z3854,Z7710,Z496⟩,⟨(R u75 Z1400 75),Z5649,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2145,Z6560,Z2145,Z2145⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7123 u54 54) u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z716,Z4875,Z716,Z716⟩,⟨Z1570,Z5824,Z1570,Z1570⟩,⟨(R u112 Z2286 112),(R Z6738 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3132,Z7218,Z3132,Z3132⟩⟩,⟨⟨Z1016,Z5137,Z1016,Z1016⟩,⟨Z1763,(R Z6002 u68 68),Z1763,Z1763⟩,⟨(R u112 Z2430 112),(R Z6837 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3340,(R (R Z7448 u54 54) u118 118),Z3340,Z3340⟩⟩⟩,⟨⟨⟨Z293,Z3668,Z7599,Z293⟩,⟨Z1287,Z5393,Z1287,Z1287⟩,⟨Z2015,(R (R Z6332 u54 54) u118 118),Z2015,Z2015⟩,⟨Z2791,(R (R Z7027 u54 54) u118 118),Z2791,Z2791⟩⟩,⟨⟨(R u75 Z545 75),Z3875,Z7744,(R u75 Z545 75)⟩,⟨(R u96 Z1445 96),Z5706,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2178,Z6608,Z2178,Z2178⟩,⟨Z2995,(R (R Z7140 u54 54) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u75 Z763 75),Z4956,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1605 96),Z5847,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2329,(R Z6757 u68 68),Z2329,Z2329⟩,⟨Z3157,Z7248,Z3157,Z3157⟩⟩,⟨⟨(R u85 Z1076 85),Z5167,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1844,Z6036,Z1844,Z1844⟩,⟨(R u112 Z2472 112),(R Z6853 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3420,(R (R Z7480 u54 54) u118 118),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3495,Z7518,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1138,Z5247,Z1138,Z1138⟩,⟨(R (R Z1896 u5 5) u33 33),Z6126,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2516 113),(R Z6873 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3761,Z7621,(R Z351 u67 67)⟩,⟨Z1340,Z5505,Z1340,Z1340⟩,⟨(R u112 Z2058 112),(R (R Z6430 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2838 u115 115),Z7078,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z634,Z4720,(R (R Z7782 u54 54) u118 118),Z634⟩,⟨(R u85 Z1503 85),Z5747,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2223,(R (R Z6680 u54 54) u118 118),Z2223,Z2223⟩,⟨Z3044,Z7161,Z3044,Z3044⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5060,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5871,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),(R Z6795 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3234,(R (R Z7284 u54 54) u118 118),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3561,Z7544,(R u85 (R u65 Z226 65) 85)⟩,⟨Z1191,Z5284,Z1191,Z1191⟩,⟨(R Z1945 u54 54),Z6168,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6900,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z403,Z3823,Z7694,Z403⟩,⟨Z1371,Z5583,Z1371,Z1371⟩,⟨Z2110,(R (R Z6516 u54 54) u118 118),Z2110,Z2110⟩,⟨(R u113 Z2930 113),Z7098,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z671,Z4828,Z7817,Z671⟩,⟨(R u32 Z1533 32),Z5784,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),(R Z6723 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3103,Z7200,Z3103,Z3103⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5092,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5970 u68 68),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2399,(R (R (R Z6813 u54 54) u68 68) u118 118),Z2399,Z2399⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7417,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z277,Z3635,Z7585,Z277⟩,⟨(R u96 Z1241 96),Z5368,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1977,Z6220,Z1977,Z1977⟩,⟨(R u49 Z2692 49),Z6985,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z500,Z3859,Z7716,Z500⟩,⟨Z1404,Z5671,Z1404,Z1404⟩,⟨Z2162,Z6580,Z2162,Z2162⟩,⟨Z2979,Z7128,Z2979,Z2979⟩⟩,⟨⟨Z721,Z4897,Z721,Z721⟩,⟨(R u32 Z1576 32),Z5828,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2305,(R Z6742 u68 68),Z2305,Z2305⟩,⟨Z3143,(R (R Z7222 u54 54) u118 118),Z3143,Z3143⟩⟩,⟨⟨Z1024,Z5142,Z1024,Z1024⟩,⟨(R u3 Z1783 3),(R (R (R Z6010 u54 54) u68 68) u118 118),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2434 112),(R Z6841 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3380,Z7455,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z297,Z3677,Z7604,Z297⟩,⟨(R (R Z1304 u73 73) u81 81),Z5407,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2020,Z6348,Z2020,Z2020⟩,⟨Z2801,Z7042,Z2801,Z2801⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3879,Z7753,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1452 96),Z5714,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2183,Z6628,Z2183,Z2183⟩,⟨Z2999,Z7145,Z2999,Z2999⟩⟩,⟨⟨Z774,Z5001,Z774,Z774⟩,⟨(R u32 Z1627 32),Z5854,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2333,(R Z6761 u68 68),Z2333,Z2333⟩,⟨(R Z3179 u54 54),Z7256,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u85 Z1083 85),Z5184,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1850,Z6052,Z1850,Z1850⟩,⟨(R u112 Z2476 112),(R Z6857 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3436,Z7488,Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34867 ok34867)
