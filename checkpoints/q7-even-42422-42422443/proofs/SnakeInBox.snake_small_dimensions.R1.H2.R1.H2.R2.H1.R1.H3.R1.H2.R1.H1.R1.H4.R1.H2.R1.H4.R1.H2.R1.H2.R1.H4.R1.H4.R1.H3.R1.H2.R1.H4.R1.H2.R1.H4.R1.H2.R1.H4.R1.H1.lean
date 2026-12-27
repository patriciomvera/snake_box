import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s35902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 6936777489418304241676) (lf 57349)) (node (lf 1319067) (lf 107215269396544) (lf 1062968272872112202) (lf 1319067)) (node (lf 127008023109831) (lf 9297996778346138517550) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501005) (lf 105014769303590) (lf 8389501005) (lf 8389501005))) (node (node (lf 5033287691) (lf 3539287) (lf 81370840236052) (lf 5033287691)) (node (lf 164933992267788) (lf 7379481334988652527632) (lf 164933992267788) (lf 164933992267788)) (node (lf 130305886822541) (lf 7600923349557583544374) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549875) (lf 14966128696) (lf 16980549875) (lf 16980549875))) (node (node (lf 1319057) (lf 107214597963811) (lf 972875387455815722) (lf 1319057)) (node (lf 93696104730989123407757334) (lf 7527055291976643887128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 9150503904843137646664) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084845) (lf 1062964968028889170) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428896601853558792) (lf 878301994572759086) (lf 118760543928376) (lf 10330428896601853558792)) (node (lf 103916399665309) (lf 6862999529118679597084) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925349) (lf 12818645000) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 97863514603528) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3391803) (lf 7453331359479384997900) (lf 1597575)) (node (lf 2214830105) (lf 1117004865827602467) (lf 2214830105) (lf 2214830105)) (node (lf 14564270277) (lf 8043708253324154880046) (lf 14564270277) (lf 14564270277)) (node (lf 909359) (lf 12818645030) (lf 909359) (lf 909359))) (node (node (lf 1946263563) (lf 3260771) (lf 7748524305053594992660) (lf 1946263563)) (node (lf 1466419) (lf 7379517363785671557136) (lf 1466419) (lf 1466419)) (node (lf 13893214353) (lf 1116992771199860790) (lf 13893214353) (lf 13893214353)) (node (lf 7986896983) (lf 122610043551804) (lf 7986896983) (lf 7986896983))) (node (node (lf 1220629) (lf 918841536031588368) (lf 891806191687614506) (lf 1220629)) (node (lf 11511056563710617616408) (lf 7379517368183718068248) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14564270233) (lf 1117004865827766348) (lf 14564270233) (lf 14564270233)) (node (lf 16980549821) (lf 129757338239080) (lf 16980549821) (lf 16980549821))) (node (node (lf 3959644171) (lf 878301994975412276) (lf 7453367414664683094076) (lf 3959644171)) (node (lf 516143) (lf 7084387479601361141788) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 76972189745164) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 118759872757768) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 9002920912068589207564) (lf 13221666949)) (node (lf 864779649611399312) (lf 136352529055840) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 113813212455051) (lf 7084387492795500675124) (lf 113813212455051) (lf 113813212455051)) (node (lf 202318730346600) (lf 105014769811498) (lf 202318730346600) (lf 202318730346600))) (node (node (lf 918820095555379338) (lf 3424627) (lf 891806189405683750) (lf 918820095555379338)) (node (lf 837769598330101906) (lf 9298023783451228373008) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 12470512453668770955282) (lf 918836585008037946) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 1062957277017636932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339658901) (lf 878301993096364056) (lf 9002857882564526833714) (lf 99516339658901)) (node (lf 138001394393259) (lf 9150449835259330035736) (lf 138001394393259) (lf 138001394393259)) (node (lf 2072795) (lf 14965792824) (lf 2072795) (lf 2072795)) (node (lf 2105583) (lf 76972793364488) (lf 2105583) (lf 2105583))) (node (node (lf 85835946946058649289785356) (lf 837769590745808950) (lf 1098997068951617596) (lf 85835946946058649289785356)) (node (lf 581699) (lf 900805693824106524) (lf 581699) (lf 581699)) (node (lf 135255904018630) (lf 1062926485121916940) (lf 135255904018630) (lf 135255904018630)) (node (lf 3490073) (lf 129756868476936) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3391821) (lf 1098959680723795988) (lf 13745036271621)) (node (lf 7181131819) (lf 9297843639466133225488) (lf 7181131819) (lf 7181131819)) (node (lf 1495254455082893324) (lf 9150503893848021368884) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16846315699) (lf 122608163455032) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 3391869) (lf 1098981670956531750) (lf 11745222795)) (node (lf 12685058227) (lf 9298275985030361579536) (lf 12685058227) (lf 12685058227)) (node (lf 16443449541) (lf 9150503900445091135552) (lf 16443449541) (lf 16443449541)) (node (lf 8389615707) (lf 1004418179181199434) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 864776894657355804) (lf 1098976173398753330) (lf 5838921751)) (node (lf 4094124061) (lf 9150566928849641881624) (lf 4094124061) (lf 4094124061)) (node (lf 1827031) (lf 4228317192) (lf 1827031) (lf 1827031)) (node (lf 1056889) (lf 14495825928) (lf 1056889) (lf 1056889))) (node (node (lf 10537312397) (lf 981891933633462330) (lf 8707809066472044118084) (lf 10537312397)) (node (lf 15369609413) (lf 7527082325669036064814) (lf 15369609413) (lf 15369609413)) (node (lf 7181262891) (lf 891794096455729172) (lf 7181262891) (lf 7181262891)) (node (lf 3260711) (lf 9002677717688710758412) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548869) (lf 3309875) (lf 9002812825677532119052) (lf 548869)) (node (lf 1826977) (lf 918844288233209928) (lf 118761349513298) (lf 1826977)) (node (lf 8486430125394151096454) (lf 7896071250339426730030) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127639757) (lf 12818251814) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10403029131) (lf 3490139) (lf 7453331363877431509012) (lf 10403029131)) (node (lf 25841409253391) (lf 9297942718657935556624) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 9298023804341949300790) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028021) (lf 134155384815672) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3422724115) (lf 119859854393379) (lf 909820588183715882) (lf 3422724115)) (node (lf 1107989974220161174) (lf 9297942723055982067736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571270) (lf 981894676372734024) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419772) (lf 1099000918718709842) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 119307817394325) (lf 900827139535339566) (lf 118760812396600) (lf 119307817394325)) (node (lf 139101174472885) (lf 7600869292068403839004) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990887) (lf 129749620613128) (lf 1990887) (lf 1990887)) (node (lf 3416479) (lf 107756703383560) (lf 3416479) (lf 3416479)))) (node (node (node (lf 873778601320824964) (lf 3522875) (lf 9002857861673805905932) (lf 873778601320824964)) (node (lf 2214797329) (lf 963883583041880142) (lf 2214797329) (lf 2214797329)) (node (lf 58829174317131) (lf 963865984212058158) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943823) (lf 134153237332006) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 3211625) (lf 909808495569223700) (lf 42333143965709)) (node (lf 63225878454323) (lf 7084387473004291375120) (lf 63225878454323) (lf 63225878454323)) (node (lf 113263389507728) (lf 7527136375461634375738) (lf 113263389507728) (lf 113263389507728)) (node (lf 16712130791) (lf 891820484734795844) (lf 16712130791) (lf 16712130791))) (node (node (lf 83417800140907063963435012) (lf 79171279937552) (lf 1062942977796407338) (lf 83417800140907063963435012)) (node (lf 11511308769138242387992) (lf 9150404799263056248856) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1794139) (lf 1117005965339394126) (lf 1794139) (lf 1794139)) (node (lf 1056887) (lf 1099008059235991647) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 878307492533633076) (lf 8707746011679214305340) (lf 10537361547)) (node (lf 1564847) (lf 837755299040804892) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 882782499154460684) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 909834881834975240) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 1098997065730392076) (lf 2617319431)) (node (lf 1482885) (lf 5756068777307456864272) (lf 1482885) (lf 1482885)) (node (lf 8043708269824413548682) (lf 7379562419573154644020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255348851) (lf 1098971775352168490) (lf 8255348851) (lf 8255348851))) (node (node (lf 1140973579) (lf 3309941) (lf 1062947375842476070) (lf 1140973579)) (node (lf 1089973376620322962) (lf 9298059812248247402512) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1777875) (lf 9298276008120105762874) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164280) (lf 1098986069003329604) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12147957909) (lf 918817891967852568) (lf 8707746006181656166450) (lf 12147957909)) (node (lf 9224227824150620029098) (lf 900803494800850968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980336797) (lf 105012755791880) (lf 16980336797) (lf 16980336797)) (node (lf 2056431) (lf 801722100888010760) (lf 2056431) (lf 2056431))) (node (node (lf 10478020865789331144716) (lf 918841538581725238) (lf 7453376426261984362564) (lf 10478020865789331144716)) (node (lf 1630403) (lf 9150503880653881835548) (lf 1630403) (lf 1630403)) (node (lf 7047258185) (lf 122605478920212) (lf 7047258185) (lf 7047258185)) (node (lf 3440925) (lf 1099008059235991560) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9739988966106397196292) (lf 3440975) (lf 765693307493105684) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 6862891436130552741904) (lf 129204361715851) (lf 129204361715851)) (node (lf 15906480331) (lf 963869282746941492) (lf 15906480331) (lf 15906480331)) (node (lf 68727597867123) (lf 108864469516344) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892968591) (lf 3506557) (lf 1098986069003108390) (lf 13892968591)) (node (lf 16443154611) (lf 7084252369413516525592) (lf 16443154611) (lf 16443154611)) (node (lf 1613973) (lf 9150512907644345892928) (lf 1613973) (lf 1613973)) (node (lf 8255266907) (lf 122609103339594) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429659287) (lf 918820090991108124) (lf 909830483788398648) (lf 14429659287)) (node (lf 35738221977629) (lf 6641611578635998052380) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337444088922144) (lf 122608163454984) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056833) (lf 882798990016725000) (lf 1056833) (lf 1056833))) (node (node (lf 270363) (lf 900825483422728227) (lf 1062957271447568452) (lf 270363)) (node (lf 56630151028807) (lf 9297969756748374245422) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906726059) (lf 945860935041040404) (lf 15906726059) (lf 15906726059)) (node (lf 3195179) (lf 846753699786440716) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 909804095509299212) (lf 286739)) (node (lf 1826971) (lf 1135017070347386952) (lf 1099008065946943596) (lf 1826971)) (node (lf 57729259987013) (lf 7527172397661583638574) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233612) (lf 107764957872166) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13624270987) (lf 3408225) (lf 9002857866071852417044) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 7379508356586416799760) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879339945998) (lf 9150485880549023481910) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664461493) (lf 891816086688284732) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570453523) (lf 878297594512916496) (lf 1098971775351849002) (lf 5570453523)) (node (lf 66524279136309) (lf 7379508360984463310872) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 7896134317226884448332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498824900668) (lf 129756869156972) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 118757524684948) (lf 981891932828155950) (lf 1062964968028782648) (lf 118757524684948)) (node (lf 1135012671898730676) (lf 9297969746852769595420) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1990851) (lf 134155384815624) (lf 1990851) (lf 1990851)) (node (lf 3383707) (lf 14495973384) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 882782499758440460) (lf 4630585349)) (node (lf 6509830161) (lf 1135020368882270286) (lf 6509830161) (lf 6509830161)) (node (lf 50033081278475) (lf 1135002771931267118) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 1004406082405629994) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 1062968269248233492) (lf 81000833945388945089052676)) (node (lf 92487031301390908245950482) (lf 9150422809263519252496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 9150449853951027707962) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1004413780731969604) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 1134986279256612880) (lf 882803388063350834) (lf 10182836931262867980292)) (node (lf 67623924949035) (lf 9150422813661565763608) (lf 67623924949035) (lf 67623924949035)) (node (lf 12765570287405265141786) (lf 1117010363385905238) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1007727) (lf 765688905285599240) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 963877534721294388) (lf 8707755018878469062716) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 7527136358968959959068) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 945832893937762316) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 1098986069003108360) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 765693303332323348) (lf 4764917767)) (node (lf 56628540137479) (lf 6862873421732043227152) (lf 56628540137479) (lf 56628540137479)) (node (lf 1679437) (lf 8043645206227906461748) (lf 1679437) (lf 1679437)) (node (lf 8255332403) (lf 1004410480989077554) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154239499) (lf 3408249) (lf 14495973414) (lf 3154239499)) (node (lf 33538661834773) (lf 927820694518611984) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728709) (lf 8043681241621995257920) (lf 1728709) (lf 1728709)) (node (lf 141303956283609) (lf 118760544919622) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6641530511650192507012) (lf 981891931351760920) (lf 972888582132416562) (lf 6641530511650192507012)) (node (lf 1548349) (lf 9150503878454858579992) (lf 1548349) (lf 1548349)) (node (lf 16980222109) (lf 81370235961352) (lf 16980222109) (lf 16980222109)) (node (lf 2023647) (lf 891794094777597960) (lf 2023647) (lf 2023647))) (node (node (lf 103914386186381) (lf 107214598307894) (lf 8707755023276515573828) (lf 103914386186381)) (node (lf 55530505183301) (lf 9298122869240100470812) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925227) (lf 81368088772628) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 6936642381429482881036) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205143287027277830) (lf 3162451) (lf 972875385979420692) (lf 9740205143287027277830)) (node (lf 128655344099466) (lf 7600761199080276983824) (lf 128655344099466) (lf 128655344099466)) (node (lf 130305886871693) (lf 1116991671688233012) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724936103172250681444) (lf 115461539381304) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 18143082815497) (lf 3408255) (lf 129756868476966) (lf 18143082815497)) (node (lf 16443154581) (lf 702645111196188696) (lf 16443154581) (lf 16443154581)) (node (lf 1761367) (lf 9298122889031309770816) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 1099000918181838922) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 981891931620196380) (lf 1062952873400696888) (lf 14429905047)) (node (lf 68723839311901) (lf 7379481341585722294300) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 108858027065352) (lf 942181) (lf 942181)) (node (lf 17249018049) (lf 1062942977795899400) (lf 17249018049) (lf 17249018049))) (node (node (lf 221207) (lf 918839882200670272) (lf 9002920943954426413126) (lf 221207)) (node (lf 47834057990151) (lf 7896026214343152943150) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 118757188689940) (lf 15772246187) (lf 15772246187)) (node (lf 3440941) (lf 1062926485121449996) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 1062926485121597452) (lf 1204357)) (node (lf 1564815) (lf 981896882039767116) (lf 1564815) (lf 1564815)) (node (lf 1477237857281687620) (lf 9298059828740921819182) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1957999) (lf 122609103093798) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 882786897804951572) (lf 7453250302387237781643)) (node (lf 1581231) (lf 810727104206766096) (lf 1581231) (lf 1581231)) (node (lf 16040714439) (lf 9298077847537477845046) (lf 16040714439) (lf 16040714439)) (node (lf 8121147507) (lf 945860937725395004) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 864770297587589136) (lf 7453367404769078444074) (lf 12013707411)) (node (lf 35737953542169) (lf 9150395792063801491480) (lf 35737953542169) (lf 35737953542169)) (node (lf 136903762043081) (lf 963882476886474828) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224719085) (lf 134154915053663) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959660571) (lf 1116999921649516590) (lf 129749620686904) (lf 3959660571)) (node (lf 1564735) (lf 7527091322972686172188) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 105012756004876) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 882808885621522440) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 8707754992490189996044) (lf 10000375941)) (node (lf 12953329821) (lf 1135024766928781398) (lf 12953329821) (lf 12953329821)) (node (lf 99740291179273090748661770) (lf 7527091336166825705524) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395038999380072) (lf 945860936517435434) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 112710479093893) (lf 3457393) (lf 9003074038853966594068) (lf 112710479093893)) (node (lf 133602945179827) (lf 7600923328666862616592) (lf 133602945179827) (lf 133602945179827)) (node (lf 63228026183699) (lf 900822186498523194) (lf 63228026183699) (lf 63228026183699)) (node (lf 2039929) (lf 122610043617348) (lf 2039929) (lf 2039929))) (node (node (lf 10268876947) (lf 783709901133471768) (lf 1098976173398360114) (lf 10268876947)) (node (lf 103916399648939) (lf 7600923333064909127704) (lf 103916399648939) (lf 103916399648939)) (node (lf 14698569883) (lf 9298276025712291807322) (lf 14698569883) (lf 14698569883)) (node (lf 909407) (lf 882782497342062600) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 107214464090164) (lf 9002920938456868274236) (lf 1286173)) (node (lf 17248559293) (lf 864776896805077020) (lf 17248559293) (lf 17248559293)) (node (lf 7986798631) (lf 105012756545548) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 118760812396552) (lf 3326229) (lf 3326229)))) (node (node (node (lf 108861718642823) (lf 3244363) (lf 882786895388786708) (lf 108861718642823)) (node (lf 1400875) (lf 7600743184681767469072) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 7527172400960118521908) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 1062954527366152242) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 3539321) (lf 891816085010481190) (lf 5301985295)) (node (lf 64325524332597) (lf 9298122862643030704144) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443400341) (lf 7600977398250670227520) (lf 16443400341) (lf 16443400341)) (node (lf 136905708437720) (lf 1062958370959122502) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3691192343) (lf 878297595318222876) (lf 945853785262669874) (lf 3691192343)) (node (lf 68723839311931) (lf 9298086838244058185752) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 105014769303560) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 1098959680723648520) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914654638229) (lf 900827140340645946) (lf 909834883848290372) (lf 103914654638229)) (node (lf 11953940559313576148996) (lf 9298275991627431346204) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960523) (lf 1004406080929234964) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 7748299120674179547148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1812045835) (lf 3359063) (lf 846758097833099284) (lf 1812045835)) (node (lf 7315218445) (lf 9297861653864642740240) (lf 7315218445) (lf 7315218445)) (node (lf 1941709) (lf 837769592691966006) (lf 1941709) (lf 1941709)) (node (lf 13724936101522781798452) (lf 14496292920) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1224996691971768328) (lf 107212047671312) (lf 801734195918815274) (lf 1224996691971768328)) (node (lf 31339772698647) (lf 6715398552731947221016) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 1135012667535917120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 115461539561554) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143619751945) (lf 1116999920441557020) (lf 118760409694264) (lf 18143619751945)) (node (lf 8389107741) (lf 783712103512260636) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 122609640030216) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 882803388063301640) (lf 3195139) (lf 3195139))) (node (node (lf 516119) (lf 927848738507571264) (lf 1098987168515031110) (lf 516119)) (node (lf 98531217821732469624815622) (lf 7084387489496965791790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893035) (lf 1062954525352886292) (lf 893035) (lf 893035)) (node (lf 3408175) (lf 972870987395973132) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 7231925394598193938444) (lf 90117)) (node (lf 1319063) (lf 1116999922857476160) (lf 1062960569982451786) (lf 1319063)) (node (lf 127007486173319) (lf 7379562416274619760686) (lf 127007486173319) (lf 127007486173319)) (node (lf 1024109) (lf 122606955348006) (lf 1024109) (lf 1024109))) (node (node (lf 5033385995) (lf 3359067) (lf 1062930883168108564) (lf 5033385995)) (node (lf 1351139265865924620) (lf 7527055287578597376016) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 15906480269) (lf 8043645207327418089526) (lf 15906480269) (lf 15906480269)) (node (lf 139104664576181) (lf 129755190755384) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1204243) (lf 107215269134371) (lf 9002812842170206535722) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 7895990173451506008088) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 9298077857433082495048) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558125) (lf 1062972121699680338) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345598984) (lf 878304193596047406) (lf 108858631045176) (lf 10330428900450345598984)) (node (lf 139100906021045) (lf 7084360458003596869660) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990885) (lf 6980100104) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 1062947375842476040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3440955) (lf 972880883000770572) (lf 1204363)) (node (lf 2214830097) (lf 1117004870861127756) (lf 2214830097) (lf 2214830097)) (node (lf 118760746303684) (lf 927837187193028654) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960527) (lf 14966128678) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944059559941) (lf 3309923) (lf 891794097059708948) (lf 15944059559941)) (node (lf 32439284441139) (lf 819734303461523472) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893181585) (lf 1135007169977778230) (lf 13893181585) (lf 13893181585)) (node (lf 7986798679) (lf 105015977771068) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944596496403) (lf 927848735286345744) (lf 972888581595545642) (lf 15944596496403)) (node (lf 11511308769138242404404) (lf 7527091320773662916632) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 16711884953) (lf 1135019264605683788) (lf 16711884953) (lf 16711884953)) (node (lf 16980484285) (lf 134153237332072) (lf 16980484285) (lf 16980484285))) (node (node (lf 6107127819) (lf 878304193998700596) (lf 7748515319844572790844) (lf 6107127819)) (node (lf 1581247) (lf 7379535384781250838556) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 122604942196748) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 103361072824328) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1613957) (lf 3293509) (lf 945832894541742092) (lf 1613957)) (node (lf 319523) (lf 138546787385411) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 7379535397975390371892) (lf 129207314800843) (lf 129207314800843)) (node (lf 202318730330216) (lf 122606955855914) (lf 202318730330216) (lf 202318730330216))) (node (node (lf 918820095354028164) (lf 3178869) (lf 97860293378086) (lf 918820095354028164)) (node (lf 1089973376620331187) (lf 7527172381168909221904) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14698602707) (lf 9298077849736501100602) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259515496) (lf 1062957271447494724) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537345173) (lf 878304192119652376) (lf 7305793456577180106802) (lf 10537345173)) (node (lf 102816351084699) (lf 9298023787849274884120) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794205) (lf 14497079391) (lf 1794205) (lf 1794205)) (node (lf 2105567) (lf 1062926485121237000) (lf 2105567) (lf 2105567))) (node (node (lf 10477894764999764770828) (lf 878304194132918326) (lf 1062952873401057340) (lf 10477894764999764770828)) (node (lf 614467) (lf 9150485866255372320796) (lf 614467) (lf 614467)) (node (lf 8121032807) (lf 1098983321835044876) (lf 8121032807) (lf 8121032807)) (node (lf 3522841) (lf 134154915053576) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133315338245) (lf 3490125) (lf 6567806583544469602324) (lf 40133315338245)) (node (lf 90068884532267569981440010) (lf 6420169578360718196752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495254455082844172) (lf 9298077846437966217268) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16309182643) (lf 107764957872184) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 3416479) (lf 909834881834975270) (lf 13892706443)) (node (lf 103915996995733) (lf 6420169582758764707864) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564237461) (lf 9298077853035035983936) (lf 14564237461) (lf 14564237461)) (node (lf 8389615675) (lf 118760813355082) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893331) (lf 864776894858919964) (lf 9003074055346641010738) (lf 10268893331)) (node (lf 8389107771) (lf 1116976278525444120) (lf 8389107771) (lf 8389107771)) (node (lf 1827023) (lf 12818251784) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 129749620146184) (lf 8658034785) (lf 8658034785))) (node (node (lf 12684861589) (lf 107214866743354) (lf 118760409989188) (lf 12684861589)) (node (lf 8412634141899923931268) (lf 7600869301964008489006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 1004411578487455764) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 765688905285812236) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3326259) (lf 846753699786588172) (lf 155655)) (node (lf 1269911) (lf 981894683016511560) (lf 1062964968028962898) (lf 1269911)) (node (lf 8486466154191170060422) (lf 864786792409727022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590605) (lf 14965735462) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 3539291) (lf 972880883537641492) (lf 11476770955)) (node (lf 61026049777679) (lf 6715425569931664982032) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 7527172402059630149686) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712114405) (lf 882810542942093372) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570207763) (lf 136352529055779) (lf 118758664765482) (lf 5570207763)) (node (lf 135252682399894) (lf 6715425574329711493144) (lf 135252682399894) (lf 135252682399894)) (node (lf 8191327264458147414166) (lf 1117002666804510792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025499227619388) (lf 14497079400) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 87971199107220) (lf 918841538044854318) (lf 1062960569982206008) (lf 87971199107220)) (node (lf 139101174472861) (lf 8043591149838238384156) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892547) (lf 129757338238984) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 108856349229064) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3350935) (lf 7305793435686459179020) (lf 1089541)) (node (lf 4362346521) (lf 981897981551394894) (lf 4362346521) (lf 4362346521)) (node (lf 58829979623499) (lf 9298122879135705120814) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943791) (lf 134155384815654) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167521805) (lf 3260777) (lf 8707773011286746021908) (lf 5167521805)) (node (lf 63225878437907) (lf 7379535378184181071888) (lf 63225878437907) (lf 63225878437907)) (node (lf 13826097296) (lf 7600923351756606799930) (lf 13826097296) (lf 13826097296)) (node (lf 16712130775) (lf 909834881834975295) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182728842672787832836) (lf 107212048171024) (lf 1098971775352242218) (lf 10182728842672787832836)) (node (lf 1531963) (lf 9297978751853001097240) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 1135020364117311566) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 1099008066416705644) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 900827139937992756) (lf 9002893916859104002108) (lf 12550643867)) (node (lf 1581121) (lf 9150422815860589019164) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 891789698409218060) (lf 2007269) (lf 2007269)) (node (lf 3490065) (lf 118760409694216) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 1062926485121990668) (lf 4764803079)) (node (lf 1876149) (lf 6420151563962208682000) (lf 1876149) (lf 1876149)) (node (lf 8634004080183119200394) (lf 7527136372163099492404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679251) (lf 122607492333618) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973575) (lf 3342709) (lf 1098976173398310950) (lf 1140973575)) (node (lf 1482805) (lf 918813495263854608) (lf 1482805) (lf 1482805)) (node (lf 14564352197) (lf 7527172407557188288576) (lf 14564352197) (lf 14564352197)) (node (lf 13872528070710259417144) (lf 1099000917779185732) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537312389) (lf 918841536568459288) (lf 9002893911361545863218) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 9150485864056349065240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2072781) (lf 76972189384712) (lf 2072781) (lf 2072781)) (node (lf 2056415) (lf 81367618715656) (lf 2056415) (lf 2056415))) (node (node (lf 10478020867438799912972) (lf 927848737836482614) (lf 7748524331441874059332) (lf 10478020867438799912972)) (node (lf 1663171) (lf 927827291588378652) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 860280997248581652) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473693) (lf 666609713215078412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760533807327459983364) (lf 3457359) (lf 801722101290909716) (lf 79791760533807327459983364)) (node (lf 102266259726474) (lf 7084252365015470014480) (lf 102266259726474) (lf 102266259726474)) (node (lf 13758980237) (lf 9150548929844295155764) (lf 13758980237) (lf 13758980237)) (node (lf 68727329415221) (lf 122608834625592) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 118760812396582) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 7526974227183351070744) (lf 134702322573461) (lf 134702322573461)) (node (lf 2007189) (lf 9298086860234290741312) (lf 2007189) (lf 2007189)) (node (lf 8255135803) (lf 1062960575552520266) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 918841536836894748) (lf 945859281344233528) (lf 12282159251)) (node (lf 68723839311925) (lf 6715398554930970476572) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585337444088922144) (lf 107764957872136) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657838145) (lf 891806189405683720) (lf 8657838145) (lf 8657838145))) (node (node (lf 270359) (lf 900825483422752832) (lf 1098986069003403332) (lf 270359)) (node (lf 43435608825863) (lf 6863008546213539004462) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040943819) (lf 945837291984273428) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 882782497342275596) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 945832893065134092) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 927853678659469347) (lf 1099008059235991656) (lf 1237135)) (node (lf 40136939708425) (lf 8043681231726390607918) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554371817676) (lf 107758515421222) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 11476885643) (lf 3440993) (lf 7305793440084505690132) (lf 11476885643)) (node (lf 11745452175) (lf 7527082309176361648144) (lf 11745452175) (lf 11745452175)) (node (lf 12322920488879339913230) (lf 9298059833138968330294) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549813) (lf 1004411581171810364) (lf 16980549813) (lf 16980549813))) (node (node (lf 82814444134824463330082835) (lf 878300893047848976) (lf 972880885014036522) (lf 82814444134824463330082835)) (node (lf 35737953558553) (lf 7527082313574408159256) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384969) (lf 8043708269816829296716) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245757) (lf 129756868477023) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 118757994471574) (lf 107214061436974) (lf 14496366648) (lf 118757994471574)) (node (lf 1135012671898730652) (lf 6863008536317934354460) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1089999768121016514) (lf 860268902083624972) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3178761) (lf 6979780616) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 8707745985290935238668) (lf 1409392645)) (node (lf 6510092321) (lf 981902379597906006) (lf 6510092321) (lf 6510092321)) (node (lf 58829979607051) (lf 9298276001523035996206) (lf 58829979607051) (lf 58829979607051)) (node (lf 1076488969238724782) (lf 882810541734133802) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112709673787531) (lf 3375473) (lf 1098997066267262996) (lf 112709673787531)) (node (lf 92487031319405306755432466) (lf 9297996761853464100880) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63228026216531) (lf 9298023806540972556346) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 945863686705791044) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931263069331460) (lf 1135014318145765392) (lf 118759201636402) (lf 10182836931263069331460)) (node (lf 94902964506261946789871642) (lf 9297996766251510611992) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12765696389844703002650) (lf 1135024762163822678) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007711) (lf 801717702841434120) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 981891933230809140) (lf 972888582803505212) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 7600923335263932383260) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 118760074739724) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 118760543928328) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 801722100888158228) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 7084234350616960499728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928551710789) (lf 864790090944610356) (lf 59928551710789) (lf 59928551710789)) (node (lf 7718199347) (lf 118760075051058) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 3424633) (lf 129749620293670) (lf 5301723147)) (node (lf 64325524299827) (lf 9150512881256066826256) (lf 64325524299827) (lf 64325524299827)) (node (lf 2007251) (lf 900825485033406528) (lf 2007251) (lf 2007251)) (node (lf 1153058410315284696) (lf 118760544133190) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1237015) (lf 107212585041944) (lf 909824988243640370) (lf 1237015)) (node (lf 35738222026805) (lf 9298077831044803428376) (lf 35738222026805) (lf 35738222026805)) (node (lf 138553096503452) (lf 122605478772744) (lf 138553096503452) (lf 138553096503452)) (node (lf 2023615) (lf 909808493555515400) (lf 2023615) (lf 2023615))) (node (node (lf 10537361549) (lf 1116999922186387510) (lf 9002902928456405270596) (lf 10537361549)) (node (lf 11953940561512800755778) (lf 981870487116922908) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449976939) (lf 105013293023252) (lf 7449976939) (lf 7449976939)) (node (lf 3408159) (lf 7231790286609372577804) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205143287027277828) (lf 3195219) (lf 801722104512135188) (lf 9740205143287027277828)) (node (lf 1053944579064422538) (lf 7895909104260166680592) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1679557) (lf 1135006070466150452) (lf 1679557) (lf 1679557)) (node (lf 112434676557187077582389300) (lf 122609640030264) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224988445433233416) (lf 3473791) (lf 129749620686886) (lf 1224988445433233416)) (node (lf 1098981675319574676) (lf 9150287705672744402968) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426781003847) (lf 981890278326222912) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315739) (lf 118761350226002) (lf 16846315739) (lf 16846315739))) (node (node (lf 7896026202252887867526) (lf 85768349704220) (lf 1098981670956531768) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 7527055294175667142684) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 111057050353672) (lf 876647) (lf 876647)) (node (lf 141304157634752) (lf 1098971775351734280) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 221199) (lf 918841539252813888) (lf 118760544206918) (lf 221199)) (node (lf 98531217821735768226848834) (lf 819750796135940142) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9224444023324234301610) (lf 122610043224084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457325) (lf 1098955282677284876) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1098955282677432332) (lf 1597573)) (node (lf 1826959) (lf 112156629106723) (lf 1826959) (lf 1826959)) (node (lf 13490512069) (lf 918829987938271278) (lf 13490512069) (lf 13490512069)) (node (lf 909419) (lf 122609640030246) (lf 909419) (lf 909419))) (node (node (lf 1155085) (lf 3539297) (lf 8707745989688981749780) (lf 1155085)) (node (lf 1433745) (lf 9150395787665754980368) (lf 1433745) (lf 1433745)) (node (lf 13893165199) (lf 927841585239539766) (lf 13893165199) (lf 13893165199)) (node (lf 8121147495) (lf 1004418178241675324) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 864770297789153296) (lf 972885283060613162) (lf 12013723795)) (node (lf 66524816023605) (lf 9297969744653746339864) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441666201) (lf 9150548943038434689100) (lf 119311441666201) (lf 119311441666201)) (node (lf 17249050861) (lf 134155385634932) (lf 17249050861) (lf 17249050861))) (node (node (lf 6107144219) (lf 1135002771930857507) (lf 134148204068920) (lf 6107144219)) (node (lf 532543) (lf 819740900531290140) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 122604942049292) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 891816085010481160) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3178821) (lf 972888579582279692) (lf 1155205)) (node (lf 10805780625) (lf 119859854442586) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233316286277107722) (lf 819754094670823476) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395038999380072) (lf 118760074985514) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 702640716170477700) (lf 3482023) (lf 93462246801446) (lf 702640716170477700)) (node (lf 102816485367955) (lf 7896071233846752313360) (lf 102816485367955) (lf 102816485367955)) (node (lf 12470512453668972421186) (lf 9150485882748046737466) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528440393833) (lf 107764958167108) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312403) (lf 783709902542848024) (lf 7231970451485188653106) (lf 10537312403)) (node (lf 103916399648923) (lf 7896071238244798824472) (lf 103916399648923) (lf 103916399648923)) (node (lf 16846119115) (lf 1135043453861691488) (lf 16846119115) (lf 16846119115)) (node (lf 115457138689183988937637950) (lf 891789696731021320) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944730714125) (lf 1116991671687872547) (lf 945859282820808764) (lf 15944730714125)) (node (lf 1153027620231151776) (lf 9150449837458353291292) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 76972794044428) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 1062960569982205960) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271623) (lf 3260747) (lf 118757188222996) (lf 13745036271623)) (node (lf 3959808043) (lf 8043465042451602014224) (lf 3959808043) (lf 3959808043)) (node (lf 1495254455082893380) (lf 900818887963639860) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16443662515) (lf 1062972119552196658) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 3187075) (lf 118759872757798) (lf 9731956875)) (node (lf 64325255864341) (lf 981863890047156240) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777861) (lf 7896125303430559924288) (lf 1777861) (lf 1777861)) (node (lf 140754200477912) (lf 1062972120894373958) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5838675991) (lf 878300893853155356) (lf 118759202029618) (lf 5838675991)) (node (lf 4094124085) (lf 9150548914451132366872) (lf 4094124085) (lf 4094124085)) (node (lf 778327) (lf 122606955347976) (lf 778327) (lf 778327)) (node (lf 1056893) (lf 93461307244552) (lf 1056893) (lf 1056893))) (node (node (lf 103914654638221) (lf 918841538850160698) (lf 8707773037675025088580) (lf 103914654638221)) (node (lf 11953940561512599404548) (lf 6715425586424339398702) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960491) (lf 882810540257738772) (lf 7449960491) (lf 7449960491)) (node (lf 3522847) (lf 972858892767887372) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2885787659) (lf 3408215) (lf 882786895388934164) (lf 2885787659)) (node (lf 7315365901) (lf 6641611572038928285712) (lf 7315365901) (lf 7315365901)) (node (lf 1679501) (lf 9150422830154240180278) (lf 1679501) (lf 1679501)) (node (lf 13724936103172250566708) (lf 14967046200) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1187983) (lf 107212584542232) (lf 6936777505910978658346) (lf 1187983)) (node (lf 30239992635415) (lf 6862972505321892069400) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248573974) (lf 9298276011418640646208) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 115455701016658) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 1134992876326117404) (lf 107759119401016) (lf 31337759285257)) (node (lf 106115557187765) (lf 9150368772665060474908) (lf 106115557187765) (lf 106115557187765)) (node (lf 942115) (lf 14497079304) (lf 942115) (lf 942115)) (node (lf 3219847) (lf 891810587452260360) (lf 3219847) (lf 3219847))) (node (node (lf 516111) (lf 963877535526600768) (lf 9003074066341757288518) (lf 516111)) (node (lf 98531217821735768159698950) (lf 7527109347266800336942) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478797) (lf 1062972117538930708) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440943) (lf 8707628891700623392780) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3195187) (lf 801717706465624076) (lf 155653)) (node (lf 1319055) (lf 1135014321366990912) (lf 1098989367538286666) (lf 1319055)) (node (lf 8486466157489772093634) (lf 7527136368864564609070) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 893005) (lf 105015306240038) (lf 893005) (lf 893005))) (node (node (lf 5033517067) (lf 3391835) (lf 1098959680723943444) (lf 5033517067)) (node (lf 164933992415244) (lf 783705506442493968) (lf 164933992415244) (lf 164933992415244)) (node (lf 1695823) (lf 864791190456238134) (lf 1695823) (lf 1695823)) (node (lf 139104933028069) (lf 129757338239032) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1543675923) (lf 112163272884259) (lf 846770192461004842) (lf 1543675923)) (node (lf 104465887019158) (lf 783709904489005080) (lf 104465887019158) (lf 104465887019158)) (node (lf 135804116164807) (lf 927851480844189768) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 1098993770618060882) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345582600) (lf 878307492130979886) (lf 1062958370958917688) (lf 10330428900450345582600)) (node (lf 139100906021021) (lf 7379508363183486566428) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 14966128648) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 1098976173398310920) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3473723) (lf 846753702739410956) (lf 1597579)) (node (lf 4362346525) (lf 1135019264605519907) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 9150512897748741242926) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 129755190755366) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140957189) (lf 3342691) (lf 8707754996888236507156) (lf 1140957189)) (node (lf 63225610018867) (lf 9150404794865009737744) (lf 63225610018867) (lf 63225610018867)) (node (lf 13758963857) (lf 9298276005921082507318) (lf 13758963857) (lf 13758963857)) (node (lf 7986667575) (lf 1062954528037240892) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944596496389) (lf 963877532305375248) (lf 118758665158698) (lf 15944596496389)) (node (lf 11511308765289750364184) (lf 7600878297068635340824) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 136903761928345) (lf 9298276018015710412876) (lf 136903761928345) (lf 136903761928345)) (node (lf 9445872513900345131196) (lf 134148204068959) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107389979) (lf 864790088797028387) (lf 972885284268572732) (lf 6107389979)) (node (lf 1564859) (lf 7527109337371195686940) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 860290892316508172) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 1062952873400696840) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1105927) (lf 3342661) (lf 118756651892748) (lf 1105927)) (node (lf 352291) (lf 138551552344160) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 837768493180338228) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 1062954526829281322) (lf 1990771) (lf 1990771))) (node (node (lf 918820095555379332) (lf 3195253) (lf 846774590507466790) (lf 918820095555379332)) (node (lf 1089971177462849682) (lf 900799096754339856) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14430134419) (lf 1116994970223116346) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943288) (lf 1062972120760156228) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516071190661) (lf 878307490654584856) (lf 7453367409167124955186) (lf 99516071190661)) (node (lf 138001260109995) (lf 7527172385566955733016) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980336845) (lf 14966128703) (lf 16980336845) (lf 16980336845)) (node (lf 2105535) (lf 1098955282677071880) (lf 2105535) (lf 2105535))) (node (node (lf 10478020867438799962132) (lf 878307492667850806) (lf 1098981670956892220) (lf 10478020867438799962132)) (node (lf 680003) (lf 9298059818845317169180) (lf 680003) (lf 680003)) (node (lf 66527500755017) (lf 1098955282677751820) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375389) (lf 129749620686856) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852209157) (lf 3359055) (lf 765693304271880212) (lf 40133852209157)) (node (lf 102816082649227) (lf 6641530507245635469328) (lf 102816082649227) (lf 102816082649227)) (node (lf 13758980293) (lf 927840485727911988) (lf 13758980293) (lf 13758980293)) (node (lf 9224480056519836713138) (lf 107758515421240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 3441021) (lf 107759119400998) (lf 11745222791)) (node (lf 134702859460787) (lf 6641530511643681980440) (lf 134702859460787) (lf 134702859460787)) (node (lf 16443449493) (lf 7896134310629814681664) (lf 16443449493) (lf 16443449493)) (node (lf 8255332443) (lf 118760812568650) (lf 8255332443) (lf 8255332443))) (node (node (lf 10268893319) (lf 878307490923020316) (lf 882808885621522488) (lf 10268893319)) (node (lf 68723570860061) (lf 1134990677303361560) (lf 68723570860061) (lf 68723570860061)) (node (lf 193522637217886) (lf 14965735432) (lf 193522637217886) (lf 193522637217886)) (node (lf 8658034753) (lf 801734195516096520) (lf 8658034753) (lf 8658034753))) (node (node (lf 12684861581) (lf 1116999922454822970) (lf 1062968272469459012) (lf 12684861581)) (node (lf 1630279) (lf 810743596881182766) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 909808494965243924) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 801717702841647116) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286727) (lf 3424565) (lf 882782497342423052) (lf 286727)) (node (lf 1269903) (lf 109964249792584) (lf 129756868477032) (lf 1269903)) (node (lf 8486466157489704943750) (lf 9150449847353957941294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413930598604) (lf 105015977410598) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624254603) (lf 3318163) (lf 846758100785922068) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 6862999522521609830416) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879339946054) (lf 7896107283534492270646) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16712114357) (lf 882808887433527356) (lf 16712114357) (lf 16712114357))) (node (node (lf 3422773267) (lf 878285499884830736) (lf 93465468141610) (lf 3422773267)) (node (lf 35737953558581) (lf 6862999526919656341528) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 1135017065582428232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227553852) (lf 14496366687) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 972865490711134356) (lf 927848737299611694) (lf 118761349333048) (lf 972865490711134356)) (node (lf 139100905971869) (lf 810733701276532764) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990891) (lf 134153237331976) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 111055640920072) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3375425) (lf 7453367388276404027404) (lf 872488965)) (node (lf 6509830169) (lf 113262784675918) (lf 6509830169) (lf 6509830169)) (node (lf 50032947060747) (lf 981880382721572910) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040911055) (lf 105014769418282) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143932933) (lf 3309929) (lf 9002920916466635718676) (lf 42333143932933)) (node (lf 92484965266054652776169490) (lf 7600896307069098344464) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13826064528) (lf 8043645209526441345082) (lf 13826064528) (lf 13826064528)) (node (lf 16712130743) (lf 909834889686761540) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931263069331474) (lf 1116999919636250640) (lf 9003074050948594499626) (lf 10182836931263069331474)) (node (lf 33539064487979) (lf 7084387477402337886232) (lf 33539064487979) (lf 33539064487979)) (node (lf 50033349713947) (lf 9298276019115222040654) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056863) (lf 666609712007053320) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 918841538447507508) (lf 7453376421863937851452) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 9297996768450533867548) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876165) (lf 909804096918732812) (lf 1876165) (lf 1876165)) (node (lf 3522833) (lf 107759119400968) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 1098955282677825548) (lf 2617368583)) (node (lf 1876101) (lf 6641512492847125954576) (lf 1876101) (lf 1876101)) (node (lf 8634058123378647646346) (lf 7600923348458071916596) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679219) (lf 1004406082942500914) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 3252619) (lf 103358120001574) (lf 3154255887)) (node (lf 31339638579221) (lf 9150503874056812068880) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443449555) (lf 7600959383852160712768) (lf 16443449555) (lf 16443449555)) (node (lf 13872528070710125199416) (lf 909835982755938374) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12147990677) (lf 927848735823216664) (lf 972886383109128242) (lf 12147990677)) (node (lf 9224227824150619963546) (lf 9298059816646293913624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1679517) (lf 122604941836296) (lf 1679517) (lf 1679517)) (node (lf 2056383) (lf 846758097832804360) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 963877534855512118) (lf 972886384317087812) (lf 86322065875085)) (node (lf 1728707) (lf 9298086840443081441308) (lf 1728707) (lf 1728707)) (node (lf 8121032777) (lf 1004396185324437524) (lf 8121032777) (lf 8121032777)) (node (lf 3490077) (lf 6567707499954620760076) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205138888510980100) (lf 3490127) (lf 6936777493816350752788) (lf 9740205138888510980100)) (node (lf 128655344124075) (lf 7379400270195359711248) (lf 128655344124075) (lf 128655344124075)) (node (lf 15906480331) (lf 981883681256456244) (lf 15906480331) (lf 15906480331)) (node (lf 68727597867109) (lf 111063492804664) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1187857) (lf 3359103) (lf 1062964968028782630) (lf 1187857)) (node (lf 12685058197) (lf 7600761203478323494936) (lf 12685058197) (lf 12685058197)) (node (lf 16443285653) (lf 963875879816708160) (lf 16443285653) (lf 16443285653)) (node (lf 16980599027) (lf 1062960569982378058) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 927848736091652124) (lf 118759872757816) (lf 14429642899)) (node (lf 4362575901) (lf 6862972507520915324956) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 107758515421192) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 118758664650760) (lf 17249050873) (lf 17249050873))) (node (node (lf 270351) (lf 900827140743299136) (lf 9003074065242245660740) (lf 270351)) (node (lf 56630687899719) (lf 7084369475098456277038) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943787) (lf 1004418175557320724) (lf 16040943787) (lf 16040943787)) (node (lf 3326251) (lf 118756651352076) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 118756651499532) (lf 1106053)) (node (lf 1564823) (lf 927853686511222860) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 900815589428756526) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598604) (lf 122608700391462) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624369291) (lf 3473761) (lf 7453367392674450538516) (lf 13624369291)) (node (lf 16040452267) (lf 7600869285471334072336) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 918834385984782390) (lf 13893198023) (lf 13893198023)) (node (lf 9298276040563618513076) (lf 909830485197799484) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10134659219) (lf 878301992559493136) (lf 9002857878166480322602) (lf 10134659219)) (node (lf 66524816023607) (lf 7600869289869380583448) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885015) (lf 927853679867445324) (lf 16711885015) (lf 16711885015)) (node (lf 16980599021) (lf 129757339123820) (lf 16980599021) (lf 16980599021))) (node (node (lf 118757994471572) (lf 1116988373152940067) (lf 129756868476984) (lf 118757994471572)) (node (lf 1135011022429913244) (lf 7084369465202851627036) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876069) (lf 666609717040283660) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 129749620293640) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 9002893890470824935436) (lf 4630618117)) (node (lf 10805813401) (lf 117660831187030) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233317385855918146) (lf 7084369478396991160372) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449976937) (lf 882798991828877354) (lf 7449976937) (lf 7449976937))) (node (node (lf 112710479093899) (lf 3408241) (lf 1062930883168501780) (lf 112710479093899)) (node (lf 102816619602099) (lf 7379562399781945344016) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618214931) (lf 7527172404258653405242) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 945863680263340100) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 702645107102547992) (lf 97863514652722) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 7379562404179991855128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844702937114) (lf 1117012562409160794) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 974959) (lf 76969572139016) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 98962489376803) (lf 909830485801779260) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 7896071240443822080028) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 118756651819020) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 1062958370958917640) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 81367618863124) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 7379382255796850196496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 9150449850652492824628) (lf 42336231399437) (lf 42336231399437)) (node (lf 111830139851395719213236274) (lf 105015306682418) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3154239495) (lf 3449251) (lf 134148203675686) (lf 3154239495)) (node (lf 64324987412501) (lf 9298086833846011674640) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728661) (lf 9150485886046581620800) (lf 1728661) (lf 1728661)) (node (lf 140754200477940) (lf 108858631249990) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1677910035) (lf 1116999920173121560) (lf 9002920932959310135346) (lf 1677910035)) (node (lf 4362575931) (lf 927825092565123096) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 12818104328) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 81370839941128) (lf 1958111) (lf 1958111))) (node (node (lf 12684861595) (lf 1135014320695902262) (lf 7748542345840383574084) (lf 12684861595)) (node (lf 11953832472922519257092) (lf 1116978477548699676) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315742795) (lf 122605479067668) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 7305577262904345001996) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1138699) (lf 3227987) (lf 8707664924895688933396) (lf 1138699)) (node (lf 4093992973) (lf 702640713149677584) (lf 4093992973) (lf 4093992973)) (node (lf 15906480325) (lf 9298276004821570879540) (lf 15906480325) (lf 15906480325)) (node (lf 13724936103172250681396) (lf 14496030776) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1224996691971784716) (lf 3506559) (lf 134148204068902) (lf 1224996691971784716)) (node (lf 1499191) (lf 9297861658262689251352) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 9150566950839874437184) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315707) (lf 118761349439570) (lf 16846315707) (lf 16846315707))) (node (node (lf 1253401) (lf 85768349966364) (lf 891820483057057848) (lf 1253401)) (node (lf 8389107765) (lf 7600842270470639566876) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 122609103093768) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 97860293378056) (lf 3162371) (lf 3162371))) (node (node (lf 516123) (lf 927847081589604387) (lf 1062968272603676742) (lf 516123)) (node (lf 98530627489893313900199942) (lf 9150404811357684154414) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 105013293416468) (lf 1941613) (lf 1941613)) (node (lf 3506477) (lf 6567806579146423091212) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138823) (lf 3326265) (lf 7231970430594467725324) (lf 1138823)) (node (lf 8191210140627507527822) (lf 112156629106755) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119310502125765) (lf 9150503890549486485550) (lf 119310502125765) (lf 119310502125765)) (node (lf 909415) (lf 14496292902) (lf 909415) (lf 909415))) (node (node (lf 15944059559947) (lf 3162467) (lf 9002893894868871446548) (lf 15944059559947)) (node (lf 1581201) (lf 9297969740255699828752) (lf 1581201) (lf 1581201)) (node (lf 8781650092016033906830) (lf 9150512902146787754038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 118760075132988) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 878307490117713936) (lf 882798992432857130) (lf 12013756563)) (node (lf 66524279119897) (lf 6863008534118911098904) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043033) (lf 981896875395989580) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249050813) (lf 129755190755432) (lf 17249050813) (lf 17249050813))) (node (node (lf 3959644179) (lf 1135002771931029550) (lf 1099008059235991608) (lf 3959644179)) (node (lf 516155) (lf 9150404801462079504412) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 765688908842614796) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 909830483788398600) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 909804097522712588) (lf 13221601413)) (node (lf 12953329817) (lf 1117012567442522202) (lf 12953329817) (lf 12953329817)) (node (lf 99740291233317385788735498) (lf 9150404814656219037748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317522370664) (lf 118758665084970) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7526974222789667537028) (lf 3506545) (lf 846770192460890150) (lf 7526974222789667537028)) (node (lf 133603213615283) (lf 864770299735310352) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470404365078690807826) (lf 9298059835337991585850) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440295481) (lf 107759119622212) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12147925139) (lf 878297595049787416) (lf 972880885550907442) (lf 12147925139)) (node (lf 138001394393267) (lf 8043645190834743672856) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 122605479125012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 909804095508938760) (lf 2105595) (lf 2105595))) (node (node (lf 33537051025429) (lf 1116991671687995444) (lf 118759873118268) (lf 33537051025429)) (node (lf 1597507) (lf 9298023790048298139676) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 122604942589964) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 1062964968028782600) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133315338247) (lf 3293515) (lf 81370840088596) (lf 40133315338247)) (node (lf 3154468875) (lf 684626314640162832) (lf 3154468875) (lf 3154468875)) (node (lf 1495237412451287052) (lf 9298059832039456702516) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577880275) (lf 1099000916571226162) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 3219847) (lf 103361072824358) (lf 9731956871)) (node (lf 64325524299797) (lf 1116971880478933008) (lf 64325524299797) (lf 64325524299797)) (node (lf 2007257) (lf 8043699256020504772672) (lf 2007257) (lf 2007257)) (node (lf 140754200461528) (lf 1098987168514957382) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5838659603) (lf 878301993364799516) (lf 1098997068280528946) (lf 5838659603)) (node (lf 33539064504349) (lf 9298122867041077215256) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 105015306240008) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 3758407688) (lf 8658067553) (lf 8658067553))) (node (node (lf 12684894365) (lf 927848738104918074) (lf 9002920942854914785348) (lf 12684894365)) (node (lf 13758963909) (lf 7084360467899201519662) (lf 13758963909) (lf 13758963909)) (node (lf 8255266891) (lf 882786897200971796) (lf 8255266891) (lf 8255266891)) (node (lf 3162407) (lf 666609717644263436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033271307) (lf 3424599) (lf 909808493555810324) (lf 5033271307)) (node (lf 164930771042316) (lf 6715398548333900709904) (lf 164930771042316) (lf 164930771042316)) (node (lf 15906480269) (lf 7379562420672666271798) (lf 15906480269) (lf 15906480269)) (node (lf 139104933028083) (lf 6979838008) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805715085) (lf 107212852977692) (lf 7231925411090868355114) (lf 10805715085)) (node (lf 65424633258023) (lf 7084333434206809341976) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038389123694614) (lf 8043699260418551283784) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298289549712696230074) (lf 122609640210514) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330320810210796666888) (lf 1135014318951071772) (lf 1062957271447273528) (lf 10330320810210796666888)) (node (lf 106115557187741) (lf 9297942725255005323292) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 14496292872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 945853783786012680) (lf 3227907) (lf 3227907))) (node (node (lf 778255) (lf 981891934036115520) (lf 945866979402203210) (lf 778255)) (node (lf 118211393167559) (lf 837765194645454894) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501029) (lf 1098983322371915796) (lf 8389501029) (lf 8389501029)) (node (lf 3457327) (lf 9002776796880513089548) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286725) (lf 3277107) (lf 8707664920497642422284) (lf 286725)) (node (lf 1564833) (lf 918844280247222307) (lf 9003074068540780544074) (lf 1564833)) (node (lf 7896134315035445444742) (lf 7600923345159537033262) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 122607492284454) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 3440987) (lf 7231970434992514236436) (lf 9597722763)) (node (lf 1433647) (lf 9150368766067990708240) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 9150449851752004452406) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980582645) (lf 134153237332024) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111379) (lf 117660831105059) (lf 882798990016839722) (lf 1812111379)) (node (lf 135252682399922) (lf 9150368770466037219352) (lf 135252682399922) (lf 135252682399922)) (node (lf 135804116066455) (lf 963880277863219272) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619436) (lf 1098993765584724050) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 119307280507029) (lf 900815587818102830) (lf 945866977925742648) (lf 119307280507029)) (node (lf 106115557138589) (lf 7527082315773431414812) (lf 106115557138589) (lf 106115557138589)) (node (lf 1925351) (lf 129755190755336) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 103358120001544) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3506491) (lf 8707709956493916209164) (lf 1597587)) (node (lf 6509830173) (lf 1135019269370642508) (lf 6509830173) (lf 6509830173)) (node (lf 50033081294923) (lf 9298086850338686091310) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 129757338239014) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946296333) (lf 3178857) (lf 972888580119150612) (lf 1946296333)) (node (lf 32439150206995) (lf 9297978747454954586128) (lf 32439150206995) (lf 32439150206995)) (node (lf 13826097352) (lf 7379562422871689527354) (lf 13826097352) (lf 13826097352)) (node (lf 16712130803) (lf 1099000917242314812) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004497941) (lf 981891930814890000) (lf 1062968270724628522) (lf 29139004497941)) (node (lf 11511308769138242404376) (lf 819738701508034584) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1117012018962432152) (lf 981897974907617358) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1056891) (lf 134155384815720) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 864790088998453300) (lf 882808888037507132) (lf 10537361555)) (node (lf 1564855) (lf 7600896313666168111132) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 882810539720867852) (lf 1941733) (lf 1941733)) (node (lf 3440913) (lf 1098981670956531720) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1062968268711362572) (lf 1006706695)) (node (lf 417827) (lf 1135043458626453624) (lf 417827) (lf 417827)) (node (lf 8634058124478226456770) (lf 9297996781644673400884) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986913395) (lf 1062972119015325738) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 3277173) (lf 882803388063301670) (lf 1171471)) (node (lf 1089973376486105234) (lf 9150485859658302554128) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8929206034056095482002) (lf 1135009369001033786) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 1098986074036666436) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876933) (lf 900827138058944536) (lf 882803390479368242) (lf 10268876933)) (node (lf 7010609527555859234970) (lf 7896107267041817853976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14698520733) (lf 129757338239039) (lf 14698520733) (lf 14698520733)) (node (lf 2056439) (lf 765693303332175880) (lf 2056439) (lf 2056439))) (node (node (lf 10478020867438799962124) (lf 900827140072210486) (lf 9003074060844199149628) (lf 10478020867438799962124)) (node (lf 1614019) (lf 918820092333621276) (lf 1614019) (lf 1614019)) (node (lf 8121032805) (lf 105013292875796) (lf 8121032805) (lf 8121032805)) (node (lf 3391773) (lf 134148204068872) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 972870987932844052) (lf 40133852274697)) (node (lf 129205167055019) (lf 6715317483540607893520) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679563) (lf 9298086853637220974644) (lf 1679563) (lf 1679563)) (node (lf 2007157) (lf 122608700391480) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 3473789) (lf 1062957271447273510) (lf 13892706439)) (node (lf 12148170901) (lf 6715317487938654404632) (lf 12148170901) (lf 12148170901)) (node (lf 2007237) (lf 927847082797678656) (lf 2007237) (lf 2007237)) (node (lf 8255332411) (lf 111057654505546) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282175639) (lf 900827138327379996) (lf 891816085010481208) (lf 12282175639)) (node (lf 4362575925) (lf 9298275989428408090648) (lf 4362575925) (lf 4362575925)) (node (lf 1585337444088922144) (lf 105015977410568) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056865) (lf 93462246801416) (lf 1056865) (lf 1056865))) (node (node (lf 6936696433977169445004) (lf 1135014320964337722) (lf 1098997069488488516) (lf 6936696433977169445004)) (node (lf 47834058006599) (lf 9150395804158429397038) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726091) (lf 1004413777510744084) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 76969572352012) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 891789696731381772) (lf 155659)) (node (lf 1564827) (lf 1117002671837872200) (lf 134154915053672) (lf 1564827)) (node (lf 1646665) (lf 9298023799943902789678) (lf 1646665) (lf 1646665)) (node (lf 138554371817700) (lf 122608163455014) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476787339) (lf 3375457) (lf 8707709960891962720276) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 7084360451406527102992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322848423038629232654) (lf 900819987475267638) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980549861) (lf 1004410481660166204) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570256915) (lf 878287698908119056) (lf 1062942977796014122) (lf 5570256915)) (node (lf 31339772813337) (lf 7084360455804573614104) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 9298276015816687157320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347516) (lf 14967046248) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 972865490711134356) (lf 963877534318641198) (lf 115455700910136) (lf 972865490711134356)) (node (lf 864795044787683484) (lf 9150395794262824747036) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925315) (lf 134148203995144) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 115454224302088) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 972885281047347212) (lf 1409359877)) (node (lf 4362346513) (lf 1117005970372755534) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 1116988373153349678) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 122606955462698) (lf 16040911023) (lf 16040911023))) (node (node (lf 5167620109) (lf 3342697) (lf 118757188763668) (lf 5167620109)) (node (lf 92487031319406406334308386) (lf 837748701971038224) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13691846800) (lf 864793389479493690) (lf 13691846800) (lf 13691846800)) (node (lf 16577880247) (lf 909834883244310596) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836929063844724740) (lf 1134986279256350736) (lf 846774590507515954) (lf 10182836929063844724740)) (node (lf 32439015923739) (lf 837753100017549336) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002698) (lf 981902372954128470) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007735) (lf 76968364179464) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 927848737702264884) (lf 891816087292264508) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 7379562406379015110684) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 945860934504169484) (lf 1892455) (lf 1892455)) (node (lf 3522835) (lf 1062957271447273480) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 9003074034455920082956) (lf 4764852231)) (node (lf 15302295684) (lf 6715299469142098378768) (lf 15302295684) (lf 15302295684)) (node (lf 8634058124478159274122) (lf 7896071253637961613364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 882810542271004722) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301739535) (lf 3375481) (lf 107756703383590) (lf 5301739535)) (node (lf 64325255864371) (lf 9298077826646756917264) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564352149) (lf 7896107289032050409536) (lf 14564352149) (lf 14564352149)) (node (lf 136905775554777) (lf 945864779774967878) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12147925125) (lf 963877532842246168) (lf 891810589734125618) (lf 12147925125)) (node (lf 9224227823600260169882) (lf 918817893310365720) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2072733) (lf 105013292728328) (lf 2072733) (lf 2072733)) (node (lf 2023663) (lf 882786895388639240) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 981891933365026870) (lf 891820485338775620) (lf 103914386186389)) (node (lf 1613893) (lf 963856088607408156) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 1004400583371014164) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522845) (lf 666609714423037964) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205143286557491204) (lf 3539279) (lf 7231925398996240449556) (lf 9740205143286557491204)) (node (lf 128654538793098) (lf 7526974222785304559632) (lf 128654538793098) (lf 128654538793098)) (node (lf 13758980237) (lf 9298140896832749518900) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867061) (lf 122609103093816) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 3383707) (lf 1098993765584617510) (lf 9346855575561)) (node (lf 16443220149) (lf 7895909108658213191704) (lf 16443220149) (lf 16443220149)) (node (lf 1098997070428668052) (lf 9150548936441364922432) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980599019) (lf 1098989367538212938) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 103361072824376) (lf 12282159239)) (node (lf 8389140541) (lf 7084333436405832597532) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 122608700391432) (lf 876645) (lf 876645)) (node (lf 17249050817) (lf 93465468026888) (lf 17249050817) (lf 17249050817))) (node (node (lf 778273) (lf 918839882200645667) (lf 7748542346939895201862) (lf 778273)) (node (lf 56630687948871) (lf 7379517380278345973806) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 118760074805268) (lf 16846250155) (lf 16846250155)) (node (lf 3391789) (lf 76972793577484) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 76972793724940) (lf 1138821)) (node (lf 1826967) (lf 963882483530252364) (lf 1826967) (lf 1826967)) (node (lf 57729259970569) (lf 9150485876150976970798) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554371768524) (lf 122608834625574) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13624500363) (lf 3490145) (lf 7748515297854340235284) (lf 13624500363)) (node (lf 1071961176664260750) (lf 8043591143241168617488) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040714443) (lf 9150503894947532996662) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 1004413780195098684) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 878304191582781456) (lf 7305793452179133595690) (lf 10403094675)) (node (lf 66524279136281) (lf 810731502253277208) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564384921) (lf 9298086866831360507980) (lf 14564384921) (lf 14564384921)) (node (lf 16980598973) (lf 134154915668084) (lf 16980598973) (lf 16980598973))) (node (node (lf 1269787) (lf 1116988373153112110) (lf 134154915053624) (lf 1269787)) (node (lf 1135012671898681500) (lf 7379517370382741323804) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7315726437) (lf 1004384090159480844) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 134148203675656) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 891789699013197836) (lf 4630683653)) (node (lf 10805813393) (lf 1117010368419266646) (lf 10805813393) (lf 10805813393)) (node (lf 99739700883462732043010058) (lf 7379517383576880857140) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8657936489) (lf 909820589593149482) (lf 8657936489) (lf 8657936489))) (node (node (lf 112710479126669) (lf 3441009) (lf 1098959680724336660) (lf 112710479126669)) (node (lf 100617462112403) (lf 7527136352371890192400) (lf 100617462112403) (lf 100617462112403)) (node (lf 63227757748243) (lf 8043681238323460374586) (lf 63227757748243) (lf 63227757748243)) (node (lf 9150697582724241866934) (lf 118760409915460) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 1062947375842525234) (lf 99516071190675)) (node (lf 94905178124558541550600218) (lf 7527136356769936703512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14698569931) (lf 1135026961187078234) (lf 14698569931) (lf 14698569931)) (node (lf 974911) (lf 846753699786227720) (lf 974911) (lf 974911))) (node (node (lf 8043618171440365453450) (lf 98962489499700) (lf 8707773033276978577468) (lf 8043618171440365453450)) (node (lf 12953559201) (lf 8043645193033766928412) (lf 12953559201) (lf 12953559201)) (node (lf 7449927719) (lf 122610043158540) (lf 7449927719) (lf 7449927719)) (node (lf 3293461) (lf 1098987168514752520) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 846758097832951828) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 7526956208386795044880) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551710733) (lf 9298023803242437673012) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 122607492726834) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723143) (lf 3506553) (lf 882808885621522470) (lf 5301723143)) (node (lf 33538930286613) (lf 963849491537641488) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443400389) (lf 9298059838636526469184) (lf 16443400389) (lf 16443400389)) (node (lf 1153058410315284696) (lf 122608834904134) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1677910023) (lf 1135014318682636312) (lf 972892980178993202) (lf 1677910023)) (node (lf 35738222026781) (lf 9150512885654113337368) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 14965587976) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 1062930883167813640) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 878307492936286266) (lf 972888583340376132) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 1134992876326617116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742763) (lf 860290892853379092) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 7453151215494289850380) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006739467) (lf 3277139) (lf 9002812830075578630164) (lf 1006739467)) (node (lf 7315365931) (lf 9150287701274697891856) (lf 7315365931) (lf 7315365931)) (node (lf 13758931085) (lf 8043618185729653817398) (lf 13758931085) (lf 13758931085)) (node (lf 13724918087124272316468) (lf 14497079352) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1224996691971784712) (lf 3539327) (lf 1099008059235991590) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 6641611576436974796824) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003799) (lf 1116998268757999680) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846250203) (lf 122610043732050) (lf 16846250203) (lf 16846250203))) (node (node (lf 13745439023113) (lf 107212853477404) (lf 909834881834975288) (lf 13745439023113)) (node (lf 68723570810909) (lf 8043564128240474112028) (lf 68723570810909) (lf 68723570810909)) (node (lf 843811) (lf 115455096930312) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 846774590507466760) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 927847081589628992) (lf 1062958370959196230) (lf 188431)) (node (lf 98531217785703672605851654) (lf 9297978763947629002798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742797) (lf 122605479460884) (lf 7315742797) (lf 7315742797)) (node (lf 3359023) (lf 765688906225369100) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 7305757406889440149516) (lf 1204359)) (node (lf 1318945) (lf 112163273048140) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 9298077843139431333934) (lf 14564270279) (lf 14564270279)) (node (lf 909391) (lf 14967046182) (lf 909391) (lf 909391))) (node (node (lf 1140957195) (lf 3195235) (lf 7453376399873705295892) (lf 1140957195)) (node (lf 12886327440) (lf 7084369458605781860368) (lf 12886327440) (lf 12886327440)) (node (lf 13893214409) (lf 963870382258569270) (lf 13893214409) (lf 13893214409)) (node (lf 8121147447) (lf 118759873044540) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 900827137522073616) (lf 8707746001783609655338) (lf 14161436819)) (node (lf 66524816023577) (lf 7084369463003828371480) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885001) (lf 9150566957436944203852) (lf 16711885001) (lf 16711885001)) (node (lf 16980549869) (lf 129749620686943) (lf 16980549869) (lf 16980549869))) (node (node (lf 6107127827) (lf 1135014320159031342) (lf 7305793462074738245692) (lf 6107127827)) (node (lf 516151) (lf 9297978754052024352796) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 105012756152332) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 945859281344233480) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3227973) (lf 8707773006888699510796) (lf 1220741)) (node (lf 12953329809) (lf 1135026965952036954) (lf 12953329809) (lf 12953329809)) (node (lf 129206509478091) (lf 9297978767246163886132) (lf 129206509478091) (lf 129206509478091)) (node (lf 202318730346604) (lf 122610043404330) (lf 202318730346604) (lf 202318730346604))) (node (node (lf 918813498284261508) (lf 3539313) (lf 882798990016725030) (lf 918813498284261508)) (node (lf 133603213631667) (lf 9150449830861283524624) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512451469747699730) (lf 8043699252721969889338) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 70926621122665) (lf 122608700686404) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 86321931657349) (lf 878300893584719896) (lf 8707709977384637136946) (lf 86321931657349)) (node (lf 103916399583387) (lf 864774697781821464) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794253) (lf 14965792806) (lf 1794253) (lf 1794253)) (node (lf 2105591) (lf 118756651139080) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 1135014320561684532) (lf 1062968271932588092) (lf 33537050976269)) (node (lf 565315) (lf 7527172387765978988572) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1062954524816015372) (lf 16577781959) (lf 16577781959)) (node (lf 3473689) (lf 14496366600) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852209159) (lf 3342667) (lf 1062930883167961108) (lf 40133852209159)) (node (lf 7181033515) (lf 9150269686876188377104) (lf 7181033515) (lf 7181033515)) (node (lf 12249124496039062568972) (lf 918833286473154612) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577880243) (lf 105015977410616) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 3375485) (lf 1062952873400696870) (lf 13892722831)) (node (lf 11363716799950966136852) (lf 1134986279256850448) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1777813) (lf 918839883542921280) (lf 1777813) (lf 1777813)) (node (lf 2056315) (lf 945866978798223434) (lf 2056315) (lf 2056315))) (node (node (lf 5838659591) (lf 878304192388087836) (lf 1062947375842918450) (lf 5838659591)) (node (lf 68723570860085) (lf 981868288093667352) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 122607492284424) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 103358119854088) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386137229) (lf 963877535123947578) (lf 945863680867319876) (lf 103914386137229)) (node (lf 13490495621) (lf 7379508373079091216430) (lf 13490495621) (lf 13490495621)) (node (lf 8255266859) (lf 1004410478975811604) (lf 8255266859) (lf 8255266859)) (node (lf 3211559) (lf 8707529812508821061644) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885804043) (lf 3490135) (lf 118757188370452) (lf 2885804043)) (node (lf 164933992415274) (lf 6862972500923845558288) (lf 164933992415274) (lf 164933992415274)) (node (lf 13758931085) (lf 7527136373262611120182) (lf 13758931085) (lf 13758931085)) (node (lf 136905641320629) (lf 12818645048) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187981) (lf 107214463729699) (lf 7305712387385840779306) (lf 1187981)) (node (lf 93696104730989123407855638) (lf 7379481339386699038744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 918844281589432392) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 1062964973599031378) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345598996) (lf 878300895061114926) (lf 1098986069003108408) (lf 10330428900450345598996)) (node (lf 139101174472891) (lf 6715425576528734748700) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892581) (lf 14967046152) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 118759201587208) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 105559559266368) (lf 118760812642378) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 9150422825756193669166) (lf 113812943986823) (lf 113812943986823)) (node (lf 893029) (lf 1099000914557960212) (lf 893029) (lf 893029)) (node (lf 3506479) (lf 801717703244398604) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p35902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c0308788a2331ddc4234ff3800e00042da82548f1300ac2b98789078e16b41f184e9005a00bc2108fda9fcb211c462c8db114d1e26018802d0adf15bc7f545738ae61e220fdc1b901da21740fd487782d2087242ec02b08f6031240ec787103921262eb85d52231201640b83248fd3229c46187ea8f8b1dfc43b41fb83f61f143f48804903316cc1fb47e9805616b412782cb00c200b40178fcb1fce0bc417382ed1fe63f947f485990c9a1b0433b8007000a1fa2403c77b11512016018802d1fd51fae2e785750ce11fa646188c50eee1dec401881905660d5c19447c583f603b43c481b90056031423b803121c91e260168fee8f071dfc40343218ef621220fdc0cd00c6018406780ed03f606e43c485b50002001c12a87df0ef6215c01883210056031405d808b011a11dc22880090006446423e84390baa447a190c5b50012000400382550fc61e0c42783f70fbe1dec42b88050fba1ddc4538817005615bc2d6824f0b5a0f1c016802f0056002400183211faa106c1f1845108ca11d47eb8fdf0f23175421c4321859616d417382f105da1e34814901b2012001c00282f706420d5c156478d8b32173c36084e3202915be00080070b6a09543ee8777114e00c4016802f00563f4c8068791049e0b2c2b782f10f1a47523c8c5950b56173c3c6c6c120691e2e42c88cd10e91e26018802b0ae6031405d808b08ee44722b9c02d006200bc0158007000a00042b9923905963f741789017209a15e617b864d04a60ac43ef88dd100915be7e982e720050aa646e87de854b16b42d391e884c311dc1f141fb819a018c0f981ed005a00bc003800104c20a942da82550fba1f7c3bb877b114e1fa444f81fb0ade175c2ed85cf0ec218fc45a87890f8e070a0fdc0cd03f607cc0f6802d005e0024003800304c60d840e087c50f961e443c6881f0fe60cd414286e70b2e15f2152c261019a001c00082a504aa1f7c3bd87e9113e06e406680ed006200b4017802b000e000c154836104c617842b980c5246a02ea2b9d23724710aa60dc80cd01da07ec0f981ed006200b4017802b0012001c00181c10f8a1f2c3c8878d103e1fcc14285d704c60cd4373857d0b2a0aa412742a584c206e406680cf01da001c00185730b5e16ec152836104c61fac3c1885d006200b4017802b0f1615e491bd00505ce3f722bcc02b0012000c91b80c4854b16ec2d78261037215e4152523b919210e48e7c78310b91e2e91c824f018a02ec2c185850b5a00740118ebb239e42648a38151244e0b1435a8169061515e60768031005a00bc01582a98552031423b91a705da4262154d005204a0b8c7ee42a581da00c4016802f005648e406280bb003a008c012824f0b5a473c84c91e302a2145c9134261854a0334031806103e607b4016802f0012001c00082a904aa1f743ef87770ef6205c453889f0af20cb413081c10f161f1c3e587890f1a20bc46887f324760a142cb857d0b9e1a64326923d8ec21b1a2bcc8050fd2001c0028003056615e4131478b85520004066800704aa1f743bb8817054a06e403080ed03e607b4018802d005e00ac0e087c70f1220bc3c5923b83f607b417b91d506421d941d942a9819a16d40dc80cf01da00c4016802b000e000415488570ef61f7c12982f70f17405c062847722f50aa62dd85b50ae600c4016802b0012000c154878b246f114405d8439246b023423b91d8a3ab001c00082f7064a0f84129480d91b61f723c5c031005a00ac00480030552114421c903108ca40f21f0c7dd11b6205a16fc5ad23b10aa6062923720620f1c1f19037083e4112152c0cd03e607b4016802f000e000c000837303821f2c3c687f3050a175c15282530fbe1dec3f4826306620aa400080cd000e094c3ef877b113e1f743bb88a7005a0dcc01781f303da07043e5878d0fe60a14031923b05be165c193c5b50b9d0b7e00080cd000e094c3ee87770fbe1dec42b8873113e1f8c3c1884f2476205c0168373005e07cc0f681c10f961e343f982850f921e2c40687c70f1220bc3e2879110f20b2c0dc806300c2033c07681fd03f607dc00483e123aa15f41fb859d05be0c9c91e83b30e5213ea8eac0ed019e06e416583e1005a0dcc01781f303da07043e2879110f207f40fb8009000a16e42dd923487c300c4016802f005600240019239018a02ec228808d0872093c1f0909523ae133c8ea523b805a0dcc01781f303da07043e2879111da0b2c0158009000e48ec2be8595049d48f60048005097d48ee0fe81fb0b6e16e43b0873a854b00b41b9802f03e607b40e087cb0f1a1fcc14285d70f921e2c40687c70f1222d43e2879111da0334003800300020bf417b82a505460b7c131859d0fce1fa43bb877b11861f7c12a85b50b6e48ec32087610ce148ee0fe81fb0e061c0439d5239849e48de2d69030a46b13ec25f523381f21ea644a861791761ea2309c6170b02184a918c16f02d600a2917c16502c600a2916c0cd01ed48ae40f88ef11bd48a61cd83b2963f48a4915831d06222c7a915d229190e0c3c5a0522986360c3418c8b28a44f102c24f840ca44b0464911c65b05894886910918b08b245da910c45708aa45f290ec3cb078e48748db921f88b2468290ec45708aa46a290dc411082e3eca90cc7450e7a06ac1a5521786320c6c4aa43d5877e0f5290ac2330761) (ReplayFast.packedGroup 6 0x173a948c62f0c56164a913d2270aa52efe56180a7177d473694891e3082a4732913d22708454a4620b841323e54a3e56e80a717a93f6e80a817b1fb54a36187831116a130f620b859b07b12c6658f8b19251a30d418f8c3ca51b0c4c18b8c5496332c7c58c8b0b062a2c3a945c03f02a14a263a3873d0db54a1e01a83daa50b0804105818c87b7167c1ed4843911a210a941c2010416064a940c5ab0d291ede44687b6a4ff00ec127527d908a1ee641587b8a4f7161c2c486fca4f318841d080cd051d49de3ad86e10c021c3431f927591c2238c45a43b38eba0e6c119836f076549ce31086030c7d49c63af83b08ad3155c3b38568a4df49ac3d8526d8792158c2b0840ca4d7236c40141958c06181469141918322080c0ca5269823e131a17fc39f05fd499e3bf883ca4770e6c91d526580620f5a931c3c900aa03a42065261811a112292fc1ad0352112292ec82d24b723bc3fb52598aae15a40e1925791221f1e47187c6a4ab08f4377c16903251bb69208864818b1bbc37685928183030400b80c4a4a707cc07a5251833614d2927c6210c814936046844ca497155c119923b0ad2492641a88979132225a91dc233076948de0b38e11847a064a46ec6eb034a0cd2454c663023e0b12423c2d5021204c23cac5bb00a60fe23bfc8dd0f291b7636e91928ef703fc05f477790760f6236ec77f0b2a16ac8cb8f911c22211c8c485a7232a16b48bc84170786114c1eb883b0eee227441e877b1152434412185b5247619a42e74261907a1dec45482608db31b7439f86d88fbb0794061477fa492169c8ca8f910b5a45e420b8e11108e46241e1859508a60f5c41d8777113a1f742d591970b06092c3bf90d10b86012412b923b05ea193491b82c52265492612190d08eff16547c88e11108e46241e185ad22f2105c2d3919508a60f5c420877f118e20f43bd88a90b561fac8cb4e1180624922423ce110b0a160442383bf078245e48c08465092a112a423c847249316b48bc50a78c9a44ca423ce111f22105c924883b0eee211c2c28581249614fc853844aa49738442c2858108ce1132924c59507b1491e88c883aa48b09e488543d3877e0f4a91dc3c30baa15f291bc64b0c9a463408f9132a44b06e409851d5877e0f6a576c7050cf11f9e57687e6a14f121424a91810b66012c1fb50a58efe231c33c505b8d6a05c41844ff38b060b847eac339058d384604b808d2216405413c85a72329215642a8aed91b620ea462c5a1006e0f6a42ec10b0261215e35a81710a19212611381ff0ace1f44477888e8fcb0f14325810b09811ed645887b48fbf00f41f147918f82226446b478f8bd2164c01282708f1b0e7c0ac869f06021b2c40788ef119d15ce04580ba85bf0f2c2f88097089509862ba85ce83f70f1c23b842107c5045e08b81150439002606380ed019e018403180cd03f60024130802f05be11dc01580c5005616b4127802b078e05341f1841b0ae615e62a786128ae7417c92290a485bf00c4017878d05be15cc23e909a8ae700c40158573049e0b2c17882e708fa15e22b9c0310ae51e360158031017e022c062802f246e376c84d85a7049e184c308838d0bc60a5c14f876f04720eea3c4c80311b6230a2bcd1ed22fa452487386c123a915ce2ca85ab0b4e47b48be86c121ce16d47f9856f8b9e0bae46287dc85bf00c41528031005e00ac84c85790fc909862b7857304c211d401585ad049e00b40178fdf05e23fc43c6904e84c315bc1e3802b0b5a0f8c20d802d005e09847ea92451f950986015856f0b5a093c018802d029a05245718aeb15da0ea43188563093a109422f88630f1e1fd41408259052d0026066806300c2033c07680c700121e220ebc5630c6212720e6c2eb244900260178261001213a423b802b0b5a0f1c1f180bf011a0734210905a839b07342ea81d6839b10848534009806200bc0048003039a0b7c228846b212a175421c88570ef61f7c7f9905885bf00c4017802b017e022c04690951092075c82c41df82ce062a0ebc00900063fcc3ef877b10ae181421c41cd806200ac0e6824f05960b9c17682f10012000c91b845103ae11442cb800900060b7c86b90cf218e1c14360846b0c9a48ec87141cd8b5600c40048003039a48dc22881d788d647742ea843910ae1dec3ef8ff321d107360158031246e0b7c42e81cd03be075c05a87910ac6127c2c28e1121ae433c10e82d9245e092c58847918b0a385470890d7219e087416c922f04962c5216fc4510b2e002400185b51fe61f743ef87770ef6229c42b85cf0d8211ac3c8917684c300bc01582df248e0f1c2d6826105be13a4923c031005e4264018802b0fcb1f9412782f123d51f962d591ea85bf00bc01582df078e16b43f2826184c2417420d924521451f9627482de8f0f1e1c3f252458012001c00085bb04aa0fdc921c7e3109f223442742df806200bc015909905be15e612782e722f600ac12782cb000e001400091470af2439216fc02f0062426491b84510012000c2c1846b22f60b7c2ea843910ae1dec3ef90e5000e000412982f505ee451c08c82e7058948de01581e101891e26066878908e648da920c8ef116548fe3ef88dd10ad48ee33985d5247548e646d88548f1b16d47f987dd0eee229c3c6523780c601842b7c031005a15bc2b9523585e2447e2d5824e8f13)) (q (ReplayFast.packedGroup 6 0x1bac19b5355834a14d29a9c16706154d46137834ea69f1d743039300a69b4cec914534b8ebe48a29a4c61f09214d1e3708534a667089c99953418882026298bc75b26824bd2395c6e311c2188412d88b324b6207c98b828e8c87496c147463d8c861cac31e5345844e15aa9a1c225267d4d064488895118222e499e533f8ed248a299ec70d0e6218fa99dc7ab10694ce69148285266f1fcc41953358ed648a2999d2f524ae071a998c7750f6204ba997c8970ffd4cb60678490a657185c07b5329a62a1902993c8b90c814c960cc81c6a64702340615321838e495c2b5531f906e22fa98ec77510754c6e057860505094c663e08834a62f07cc19b53158ad64c4e44b88bca4a3494407b531190ca1e8a987c62705214c363dc87d8a6171a940b0841309f51f2e30b87caa6131f1442053078dc214ca982c47b01814c0e1098192a60315ac97fc70d25fb230444852fba5ea4be63d480f6a5ef0ec4970c8352593225c2b552bb90861f5a951c89f111d4a7e3c2888ea50f08c40559233a46615aa939c7810fad49c63f98284a4a7494c0e3526583fe228292cc0f50c7e49463d688bea4971684970522d87fa143a90ac6e1111930f606780f691ef1d742b548f5866e20a444d48f38e16167438647778b421dda478c223259123be1e592ba9093155c42447eb8b321faa476c4152545238e11392588fd316643f448e18eb649ca3c6c3170f19236e1cd924a91ab116494348cd806230f2463c3a1253d22ee1cd927087b70efc1ed4899877e4992446c55924a120661e08818908f00dc42342ad848e0ab21dac39b07690a3e1d0828e84c70914131443d878610f2444c22f24590fce1e083f287f30f041fc4301873e0c0212bc24304ad0956121825484a7090c129429187420a4221cc3c308710c0e1cf8302851b0e8414642b3848e0aca157c247055d20e61cd921487630e6c1d843af87360eba1d6c39b07590f5e1df83d6897f0f1425f43f587820fd21fbc3c107ed0fee1e083fa89770f1425d44bd878a12f2298c5590a6114d62ac853489231574248452f8ab214ba3e8c8390fa1044e41c8112906f20e441b4829907220a240ac8391029200641c88008f8720e43e147ad90721eb20ffc89903fd1f3644c87cc90c72264431486d913221b2415c89911111eae44c87aa8f8322643e040139056004a3d0c82b0f411e76415879c901720ac4054781911a1e0245cc8bb117121ae45d886a8ffb22ec3fe47f391761fca32ac8d50ca921f646a887c90a7235442948c191c62382442c8e31109218647188609043238c41047ef91c61fba44fc8ef113d1e164778784910723bc441487991de21e2432c8ef10c9207e477881e901f23bc40748b19162231a40dc8b11035216646688588f3f23343cf47db91b61f6a3bac8db0ee921c646d88708e7723cc39d48a591ee1cea451c8f10e75228647a873a913f23b439d4655918219522bec8a10af9227644f857c8fb722742be47d9914a15f23ebc8a30af907fe3ec81fe8fab1f5c0ff47d18fb607fa3d7c7d503fd1e163e881fe82271ebc08940138f0a004a3c0c78100251df63be80128ef31de400947758eea004a199c39d06650cd61ce8334866f0e7419b45338ab214ca27cc55b09f113f62ad84fc89f7156c27d448f8aba123a246c55d0919124e2ae8492886f0f0c21b443b878610ea21ac3c3086913061e284c08acb155c2b245678466159a1a4c3a506914a961d192a4a54f0e9495352f5846215a291dc76b2475497e1e5925ea4c30f2c93052698cc649a2926c3cb249923161df88c491bb0e7446e479587821e523efc3c70fbd07ee01e81fa852f0ea414b449d8ac612721f1c3c707c5113e1e5844e88930f2c22444478796111a183c3a7060d0c2e1d3830a869f0e941a74347874a0d1a263c3cd098d102e1e4840a8a231584288450f8ac2143a286c5610a190c161d3830486130e9c184440d87921032204c3c9081110161e48404880f0f24203444b8796112a226c3cb089914262b085088a17158428543bb87460eea29ec55f0a79215e2b08856a0b70e9c82d52f382fe4bc644987bd91aa1ef2977c1f303814bb60a1818ca1773f9c869827921751f4e3e981fea5d700dc1ec52e9826249f41ec52e78b121a52401c80311b6230c33b52e5902621fe44c887e9023235440852e38356079a970c67725bf0f6496ec84311914b6e08492c0a5b31edc46452d781ca038401443d9877e0f622b3c5570ed6159a96ac22506ae4b4e0cc81c4a5a3089c44d81c50f9f20e43e752cf838a09ec0e152cd84664ae2965c23b03150d263788348a593029c92981c28ad7155c2b552c7874e059c18252c59126234e46a88d2a587114c22c9040a5830efc01b812f24fa0f6295fc3cd078e13ba5d5d2a917760d545d552bd96820d5459852bb8846125420652b98aae1dac2b392b7a49248a295ac3cb0be2164a959c0390ae50d2e1d2834aa5630804105818a8fdb20ac3f652af8412085c0c552ad859200a413281b106990ac612382b0a55708d40c552a986c20db465852a78de20d2a952c76f07754a8e2d9804b0b9e01bc456c8ad0f3722343cd52a18476064a920c3a3047a0e241dd47f7a4821fda94fc0cd05210d361d2834ca53b0e94378834ca53717c404b8270a533154425752978eb219bc38552958b560ba412752938b36) (q (ReplayFast.packedGroup 6 0xc4ca53c12f25b219da586c5ad24fd0d5e1ab8dc729523834a538215074a081c1d18d55031638240bd8b0f06aa2c32a54c357042a1d1410383a70ea60e8ca51818b1c122c6439086d4a94f0e941d382dd05a238a470294a58cb60b0a88fc5a724fd0d5e01f835727ae38921abd4a5223e38a41d383a5280a38143a68745074617d4a538e0d0e4a0b4c3828c5717220d5c62354a7a94a0e941d1838ea94b447c1d383a5280a381401f83a9049e16042d3826d1c4a38040f185f51c521d341d287451c1a1c941698705065a311a88fc03f223d0d665c18b8106b22e42a51c3a507460e42a50c08b04d5527e2e689baa93b10542d9949b80960fe2a4cc4110b664a4aa4bc653022212faa4ac8b10ced524e3268676a5cb4b9427d54918c4218faa47c39d0dc6227aa46c76926c708bc9b14c43970a31741b28c42a77f19849df548b8dc61c32a44c0a90446071aa43c5a90fbd521634e86c2a78703649e1457d8f8a15f20c6c1690319520e383948191d251fe44b8564a8fb4f8c383540b8462033ca05856aa8f70124018806f24ce0f52a3cc15b28ef1d8ca3ac22d28e705fc3de88930ad551c63b686870dad500e3ae9402a8df036c06e8028a6774cec1da546d83321b8c19a546b8ed626f2a34c2312725519e3528161060151961bc825b274d518e0ad869d09f151864088822a8bf11f430948eb86ca23aaa2ec8151135516e9188029056e0c22a2cc61f0c7d515e113819b2641515618b81590d3e0c02a29c6030e2151460b88510a89f1b84980544d845a060aa25c69d0d8d51260d381e6a4034804823845523c94d5e0cd9356a88f05340f354458ec64e261169388a88706ac1c081e6a73f1d7c370939ea8830e940d5821ca87f06ac1a652e180ce4b82a1ec7672877180ca08543984724a929a0c0e326814fee0b093faa86f0d5412d9358a86b0b9c9dc5433866e50c491453358466096c1aa86eb034a4cd419b9431904220baa17d3e707ad50b692e828e95370e1454d542b84664cd2a14c1ab254d509e1868aa4a84b08bc93c876924b620b41da54018dd650029fac33727ea071a635c89f18d5494e11187ab0f9a494aa11c8f728431ea407a541f8816127263ac767046231d2a0ec139028e00a2a0dd3cd01e95066118938101ed505e0248256a82b019c0c154138bde09c2a08c6e10e19503e0b58304a81b033492888e0a8171244a04c86b1129501e15188dca80b0464160450f82e2143aa01c56b25fa1c2a980c75d2601500612d927927e60cda9ffc25b24f14ff60fb80f6a7f71a9417f53f9803e05429fbc75b0446180c9cac0a724b121a69ca88688f9f1f3c0e353f58f9a209a9f9c8210ff123ae0cc86e311d6071a98bc603262d4fc602485b524e54fbe01c80baa7db201c44e53eb8986215a0cec19d06694fa63d08844a7cf173c9f2c80710794de69bc83b4a7830e949e053e3a5fa15aa9f0c36d27494f7e3de883107694f762df840aa7b712c427753d982ce063a9ebc5a7049d4f5643e8892a7a709641a653d18f524eba9e7c88511214e9691481c70f9a20d29c9c0cf01e931d630f80cf24b131c630093b698ab21e4447856a971f066463a49bb98e226ec5c78233053a3152630c7f70c7d2e3e5c78c6118e21d9c4dd856b112a22e430293930c7d2e3e6388b8f04664f3c62a4b8f971e31c263ac36527492e3e5c793cf18e94b860ac8182971f4b845c793cf18aa0db499a52e18ece4b829e7c29d13754f3630b87d4a75b22144334c6b916618fa5f3c7a701ed2a6e0d5929c937b08c42b549bb953631c45f393ad18c212ac257863101d2103c242860501561d9c11889bd13764bd494388931122225443e88610c2e22e4230846301ea18fc31e84250062166c0fb80c90e6a186c30e849d07ca0ff463584fd07b220ec91c87db096610f2942c23502864a140f353ada75a31c29ddc85507b14eb65f38a9b04624eb414c8c7598ea31525f3ca9b27962f9a437c621019a21bc43287ad100222cc9dd53cb8ece08c49e4d2f5278f1884066888f112a496c30b88b9277749e49dd80f4a73b1d7c1b7939c98eb154495c836f18e94f1621393c38c4e12429e0c6f506964efe32f8756a77b189c14753bb84f218fa9dcc03f049d4ede066862124b14d2e1b8934aa76b4c4407a53b38c2e4ebe06680f4a75b2e3c54d8c71275a31541b693aea763096493c53af953631c411192b8a75b088c14c8be7014e4eae06680f52753185c44a92f4a74f06649d2c6e3066d4e8e2f4826c90ef158443b53a18ebe4e7e914870d118220ba9cec22f01564d8a9cdc13f026a00a29ccc25b066d4e5e43688a0a72b21f427d53938c420a6c5f353918fde0a129c7c06701ed4e360a18190a62b4c5431f538b8462019c9c4c56b25e2060a9c3c76725fe4bd29b0c6050c424d829c2c0a726fd4e0e1a89332a6c31da49b047a78f7a1e9a919c06724654e063d4856aa6ff033412d80f524f2496c3d1537d8426062a9bdc6eb084e14d29bcd31903054dde918830aa6eb036424953738446029c06686210eb64dc63019258a6df1bec29e5333844e029c97a9333112a07cc30b80f4a6db0f9c9b5c6a526d3058427d532d8c3e4cb29b3c0cf0926105432053658b060b129b1d229267603d29b0d34326bf4c7c31f535d8f7a05fa9adc7c70fa523ae38687cf8f9e23aa9acc1a526af) (ReplayFast.packedGroup 6 0x3c3aaa7c2cb223d553622a91d4aa971624162550b89aa37da95ed2bd1089113e2af8563012e17c42274e818cb60b1a721c4692a1513d62338e4289e70b6c740448789ea13cc244848724c9552600e80baaa8f106c1f155458f3e114c774554389ba3c3aaa0c0d301ae1dd2a9fc4df1e1d54f6a968ebeaa7716ac93f553986720e42a9bc5610abe544aa9ac5610abe158c20284070b0e0074227553386720e3aa98c12f25b34b6433c552baa563a043a185610ea254b475f8f0f09be132426e8df71dfa3c9c36a810b0b420b6c293952f881e4b02a96c4db1e1d54ae78784df255d390e2af856324c20b7ca858dbd1c8609e47905529842e0824290819297a3180c5e853bd81b24ef2a93c03f246954960a093b8aa4749f4095542d81b2189ca1655218216192c939551f83c203023cfc55f0ac64984a858dbd08b23c823cbc79f0f2d547699383b4aa371d9c97a9519a6261902a8bc769075d4c9e9938832aa2b04649455513879a49a2a88c5a72771543e2d3950d85da4ee2a85c55f0ac654262f38446aa0f1d7438855058df606d41a646518ca21b8c1595503a58a15aaa80c383254d49be084864d05aa04bc93782b2a9ff136c7d054fd80a60952a7dc2c70b1a09c2a7cd4af097553de16e81bf10b953d62f48610a9e717c4226410f878a043c03c8774a9e316d40248254a74b01f42ea93a4a9df16cc20a804b07ed53b616e8aed037e23243db885ca9d31bc439254e78b6a505aa52c5b3082a173aa28c2a90ef14e9622b8438a57b1ee409752a988b20f5a782c095012e0d3277fc6b528a13be62c0857f092a1024760c01d089538061d283a31c013a669a58785105939c611293a49cdb03fc0604e6985ee3a0a71cc1110ca61302716c83711b1202e159880b0fb137f63b286c711b220dc1da4df98eca0ed2026c24300fe01340094de98f0e21126ebc5750561372e0dc80c29b7f1dd43d84da5811a078406145f7874a0e9c2fb8d9385820b0c00c8583049d1d3646186728bef36fca7594e71b320d5c12182cb05c237e42fb8e631ba639c46cf8e5f077e00dc325810b1c4a2bb471688c31192175c43887db108612fc2d785bb118a0f642788e6908a6103c20284951cd917de6fc82e1059636fca7294eb29ce36641ab82430bee369c7598e8b1c4a0f143258aed1c66230c2eb87db0b6a3aea2fbc2cb06ae090c1df85f71bd2364c6eb864b1c4a1c146e586790bae230c3ed85b51be917de3a285f50e9a1c9416585f71df236947128e4104ee3a8a6d2c10b0c96081c1078da503ce2bb446188c910e2210c26088c50a5236be22885528bef0b2c1ab82430b6a1b042fb864b1b5e3a6471282771c7117de1df8677118623243ed88430bee23126fcc2cb29ca53aca7394a51bfa3a1c7828f231b1a370e0bd92bc9b7f53946df8e091b8536fea7594e71b320e943a287530746199c76094e91bf236fc77f80370216192c74182db29da0b8475286d525523c72a76c3a5074e0b0c2c1927ea9d353ac70494e91b3d53ae1d283a705ce5012a74c3a5074653a41708723072153a6103820f1b4a079c33383a50e8a1d4c1d18db90daa1b045d552bd882e4b02954c6c1255219dc96c81309d83199c10a83a50e8a081c3a983a31b4e3b042d3911f286a0b846ed8e8b1cc63aec36a8d6b03161b040bd92bca9cf539c2cc85a11d75539ea52859b1e4653961d283a70cb60ba416154a5854252941748ec6a9c7006401180bea9c3007405f4f0582063c12034c04902f601a2576c64b15d9537e18a831f15f1537623d84ae9c1b1b0433b40bd8032008c07f80bc88e311c470654db87520e8c14f54d9a9b200c40168da6a9b335ac01a8d48a9af31f418b8cd49e0b042c1d283a71b320b2432d8f04a9ab01ec03e8e33297a3ab2a69c03107b2499c03654d1909e1f5aa67c83b07b15336852884ca99700c4422883d0f3a201c03783172525532635c8b18a98f20443d754c58afe161c30847918f2205faa61c64d2929530636089ba8bf717ec3ed54bf809605ec03754a5874a0e9c76394a51c9d52f61d283a9297717c404b8272a97321fc45053eda7da173aa5bc5d70fb552d65a894b1a962325aa59c58708954b269648812a9630c4c18b8ce0a95f1f1442654ad8aba03640ff54ab86421de2714ca4f062a294a710ce771e2e1b047854e0d8bce4932704c3a9074603fc14f4e05892a0b7a1f9c5b307e5380639181e50725371e5f6831715f936661d283a71aab047c33182c88c1b179c30643579b3238947008e0906ae0e943a283a70ea60e8c7108d551b8e0bc417382ed1c521b547028e0d0d822eac1968c7b028232c418992bc9aab36647128e011c120d5c10a83a5040e0e9c1d18121295652b417482ef1c0a38341968d55031605ec58e831506de4af43448b32a95b04847108d991c4a38047048215074a1d141038753075238a436a86c11aaa062c0bd8b0704b62cc2a55c1211b3238947008e09042a0e9410383a9074635540c5817b165a096c57e4e25874a0ea4a504d999c120d5c10a8745040e1d4c1d18e2505da0bbc6e38e291b32388436a86c11aaa062c0bd8b409b3338846cc83571c4a0bb46e3803305de38a41708e051c120b2c2cc88089c4b3664706827b04ea389470094a9874a0ea49d148098c9a0424a5482b1101249ac3db88c3025e0c7c33b54a9862a)))) (q (q (ReplayFast.packedGroup 6 0x390c028844f008a138c2cb87551dd2373412285d71be6132426e84db1bda37fc6ef83c50bb51d5602284e300a213a426a875517a2137c77b4bd18c9613ac6c2475597a2113c3aa83bf0b2e09142eb84df11aa20ec3ed85b51c3d22ae9f292928bb7192c95d88d489c701146fd84e30b3616646ba8ec489c701140288dfb1ab63c0c2278e4709c634f42af85630bb6111c2e8858109d23b1401a94cf078a09143ed8653286a396a2edc5db005a362a2edc451008a01446fd84e30bb60f5c7628d7509c6372445588b10b5a356c781803f0c96093c1658d470ced372669e85cf1d0a1b046bac4ed1e55351e3608e848bbf192c33b45db9bf6176ca938f2a8bb720f4403883b1ab63c0c1e2844f1c8e09142718d3d1a8e155432587db0bb6177c2e787610d7631aa6adc4cf1e2934f62da8e2689c7103ca9a8edb08223c542718ec49a2f12cc939475589be38fa338c11902a11226a878ea687f3105c44c40518eaa01441fc84d50ce213a402287a11d8a1224742883b101a389c6c594e70b6a01243c7c41729950fe602884d5008a165c13d878f1d7e3a5ca9382ed1de239bc9dc86c10b5a3ac46ba83f9082e4f9a3c7c05109d209ec022859700a219c426a82170ea200fc91a878f1d1e3a6c7538e610912192c3608841116219dc16582cf277239342c1811906160b123c7c05108ae1e3c10b85610412157c2b181e305da4ee42bf858509be152c0c9839725160a7400f922709591e3e13d80450e861d4401f92350daa34f401f9235042e08243a882ed2772137c76b8193061626ec64b928d0db919c627486708eab01442748671008a13a43d084d50e9608443a88d17007e543c2d39511246a50d416584890cca0d2c41d8841107a203445888070eaa3a2472e8e2b1b220bdca734755808a13a43d0875509be3b5a3aac0450eaa1e3c20b92930aea19da3c7cd6904ea356a3aac0450eaa15843a885630bd21e3c13885af0b8200742e7840f080d361626f8f1a9a7b137c7504d1789d22f4626f8eb88f43166c2cc95271d9519c601a802d1add17762f4827089130114aa683f99dc23ac46ba83c5119901ae119876b076a49242b340519bce17747878ddf006a01142cd845508220f5c41d83c31dd219c423c8dfb0baa152c2a68d171b9e54dc6f68035008a166c22a841107ae20ec91c807d1bf6175421d852d1dd221143ce87a1274a12241e18d3d00d6014472b82431b91014601a80450b36115420883d7107648e49d28489223215842aa83f9009601445e88223279a03da68bc2470fb6194c3268ded09a637fa035d1191a7a1554058819b1aa6012c03583f90442056c9ad92ce8ce33c3c6ef8035008a166c22a841107ae210445888450f4201f42af85631be613742648dff1bda192c68b86710dfe12ac2a980ed037202c268bc6c11ba917766f185dd1bbe1afe2d6804308e6551a25cc77509721f6a2eec0451e42166c6e485dd0a96354c0248d848bbb17746ec86bf04f637ea35fc55f0412084404d81e71df917766f38455006a01142cd91d5107a201c41d923910863c8435f8dc9048601f41e18ee91a7a15542ee87d708721b942e787610c3e345a790c4171aa5345e41e8807107620342e78699114221b424980d701b209522eec455006a01142cd91d5108a1e8435f807d0abe17542ee842f1bf63bf41a88563037215340588d15270e345a787c4db1be51afe02286bf1be53bf623c85528d7f37247748d3d0aaa354c26d8ddf08aa1afc26e8dfe8d7f1664024802d00fa105c1eb883b107a203491c880704ae095421d84370b9e1a7c06c86210bba1afc9cb84929dd316d46e44ed79e361b0473d4ebf8b6a386272bc4b507e21dd26fbc5b51c2913d627a80b09b7b04641634d858ac6534c07684aa9a8b17a4307497ba62618fa3cfc5ab05de093a3cbc6b925250116aa180448efb08b43b384868ca3157c24185d98e3e154a27ac79700d913ce02985bb07ed020632592d910b90116a968ebf010211443cf8ee908aa36f4aa28f211e4e1684a9581750ac2157c6c280312a7e37dcaa78f0f09923bf4325810b008a19e433b86ff0d72154c29381b9081e4ba2022d53f1bee54b475f808108a21e7c7748d851e1e132477e810b1e4e192c01885a1077e230c46488cb10e2210c26083d9085a103c209804481030204a9e448b8efa21649d24081aaae3c9c2d091d5108222c4328864b2aaa02042798676808b011476b4081aa563c9c328864b0b42475441d88712aaa042c25f815b2aa20efc6a2869d01020b6c337812709ea3ba4296848b0bb208b4445c763110f15ac96286ca8bb3348c2a78bc6891715542b1854b0a9a2f5c5e6897b045a1d8c2b59541253d0206a95864b0b42475441d8871021612fc34e815b108222c442287b9247235142aa885d0cf20884370875901021b2c0bd8d848103066c46b88cf105607fc44f888d0102122c2ec84388ca3554479385a123aa2104458883b24d62114a958d450ac215542af8efd079a49a472b950b0c9a1ee42d083bf05aa211c08486790cee08840cd865105660ac4299836502b2221c445881110521f44a2a804d274d5546aad95511df9556e79385a123aa20ec438864b0982042caaa555982b608b43ae9472808b15842b184071c4601141218012aaaf00dcaaad53f1bed554e0248774a14b429442055518992) (ReplayFast.packedGroup 6 0x54d45268311149d54d618b831d151554b655289bb061e297a7eac2e51fa954ae8cc8f95082e45f2a94c60319c5340e30186051a05542e0da834ea4cf499c03954f780924b82716c3b11c5a1b2a90dc66f209d3eae7df921b1f553ede7db8fc708223ec2a76c0570a06102a19dc33b058d532e116869f02b21d8c2b588930f7a20444698e3f02fe0b5436354bf8f2601b2a5bc7590cde1b1aa56c75928db1a7c0ac9264a8a71d8ca1cc22d0ad54f9e00a9548a7c3114c44c53cd8dc2227a427c7e3109e1e5294fc761253d4f16aa088c2a5ef08ac97b53ab8466221a9d3c12728e54e5e0bf81f103814dee08c82c4a6cf045c0a851d1882a105c8e853658ace492441c52f78ed64bda9adc8ad00d94d2e3609210a5471bac95152ed8a9a12aa974c69f0d954b8601892e0a5cb119c77c52e180da4b3e9338898a58b06ac1a5529f8d3e4a3631c86cb24db234c45b5269912a490645c8638a46b210c1fc5021a042114c80e523388aa409a913c08b017d481e6df81309e5747b49038455209d3c9e0188417009253c4790c7c900d93c6e326810905653c566f494f09e1f04246ab4777877e1dda6e1c59b1b85202616d88089e0708a49194e0d8b323832576c2dd15d93bf62ce94ec9def1d6ca294ef184524b82395c3630e553ba611893aa9dc300d4aa64d1b8b36346a76dc03329ed3b161d094ac9d7f03649e24eb1834a4dea750c37926653a6e11892b89d2f05bc1854e9386da4d0a747c36528d9396e1c394389c9b08949a548d5877e2352466c3bf119920e63b588389c8f1dbc9204e23801a388a721c391072e06ac1a743f98b360fe2287c6b50a1d38fe34f82fe9c6315aca0484929c5708d49764e2780ae101a70fc0550439386e2da82549c3308ac0bf494f929e164a70bc23304562d8a70acc2f019a2b72707c61f019e20d441987ab10da22e49b380f69c0f18a42c94e03844e1dac9f04dfb8c061d6c31f4df7819e187c2494ded811609c26f3c76d0da5378e37882b507060d2c10583049bb308e41dd4dcf8a3e373634686d89b93066c6cb4db7844e07126cdc23111ed365e11381c69b0b0c541898b629ab71d8ca254429878244643ed842929dd355e32682b09a7f1d8c1168c5528c5346e20892ea940f21c425f47978cb61a52296c879119d113e3b19456801b014409587971c2a10446ab859b07b2210445888450f72356c70d8e1f09ba38ac0068e27089e14b416e8e0f0efb1c8c309452d8c96157c42e867903721bfc2a9444f801a11e4713400d9ab6386c09587971c2a10446ab859b07b220ec4388d1b1c3e1374715864b0982113c70c852b0a5a12fc42287b9223234fc1e0841d08a6175469e87db1c06003412388191c0e1df423d854b0a9a366ca7b8e0f05c2252619c83948efb15545038a1b0a421df44a4444f82560f0420e844f1c86380c69e8e269aeb008c00c80ba9aaf00dc0284d4787ba02fa69cc02f297d04ae09585991c56166c2738e14825704ac3cbc4db1c3d15d6165824e825704ac6ad8e1a825738546ab80511a3604ac70385751a7238aa095c5611c2e38541df8d57119a20f440388450f72014468d802f1aea0ba432d8797025605d470f8d471b091e5e6ab80511c2a0efc466883d100e1e5c70781bf2a76366a3cbcd57082e10743908797250135d66ba8e2a9b0b107c2934d759aae01446ba817b1c1535d670a8d57082e014468d92c105b6382a69cc3bf119a20ec438926b082e0b546e192c102ee34e26adc4c91c3d351e6ab8417083a1e5a69cc653056212fca3386a525c9346e08581091a36386c3318e069a3715842af81030216131c70d4851898e13ba20ec5b51c161074715857589ba387a20ec41d05b601422b6c77f0f6510762da8e1f0b6a382c20e95371aae01440178e1b021615b220ec5b50b66382c2448ee9083a385a2b6c17b0b6a15b42ba8dc3025e37dc3db84e111923834715441d8b6a15b42d785610ac610147038d57081e1074084817b258237da244c12109111f26406879285d701242e782eb04a91e86045826e8e971e744284051808a351c01d84891dd201442d584d309ce37b46ef859b1e421d2c6fd87c908a211bc6f385d50f411f2624480451a8e01443a58dfb09ce377c790859b09a637b42d58ee90076157c2b192611bce175422987a1849e0f141748dcf048e194c3eb88431132354a3a5c4830ca31c7c309464790860f4a028c0450912351c02887430ea21b5423d8dff1baa1b042cc8ee9007615842af856324c2379c1e186511bf61d2c1a881e50186022c6e68f0f1bbe3c842298d1b1792340469083d3044e072ca94883b0f922d4469e887d02b6192c32384f88e9737ec6ff874b0e86157c2b18dd90e4a1c146968d39084e3492328cdff1baa1b0401d85790e961d0c10482110abe154c0618723011637641dd834d175512266a3803b008a1d0c10482110ea2157c26a81e11ab6390c2d384e92a1e447c2418651286a0b2c2a980c30f421b54a8083bb09be1bfc00e808b1dae2eac2448e9b1c623a5c325867b078a09142f088c30fb616bc2d9926d1d25356e6a381e100761d2c10b87430412157c6ad855309be13ac39282ed0186008c0c981509ab711ec6a3c0511b2e137c6db4d3d848a165ca5b4bd182320b9c9b294348eab0c640bf93190761176e07f857289c70534060405180a2)) (q (ReplayFast.packedGroup 6 0xe0c1a8829b053a1864a1b854119b94d5e3b3964299bb0d441c1838d2bb64fd4b0887610ad6223c40f9643180a2ec46548cdd04b64d5a9faccf3195e2ee466f8c0b03361bac057825b27e950de14d829d0a821d3caf98833117220b440f8619259a586c3028d1d198250dc60d563dac6658f2af5c22b063e5862aedd5eb2bb559161b08ca895cf0c7c57356438c0a4c52b20c355259958fe12d93bcac7b1d243a095b0aa331d8c2b485cd2a31587e2e68640ac23338467b8cf52afe2eeaaf9d6132c3e1d949144d859b0a584418f8b26ab6756ccaf9563b833636daaebc69d2bad57de18a831f164556ceafb831f2b6531de0cd819918ed01960328182ac735544b1bd3130c7958d612d828cac6711e42f196318496184281bc413206d58be17b8332ac5b08b4b15c767262958a61b683551751589e3a0874f2c4b1a2436a56238d121b5a98fd31f267d588660a825b1971587eb0996192c3e558c5d5933eac3f2e74b08836d2855587641988b92c371da431f56198ed20ed2b0bccc104b6306ab0ac3c9078e108ab09d5eb04560894578411f823e13ba5cecb9d06262bcab08cd85194157ceaf98954994b2d9c1898ca4aa071d8ca818d5aac1f082c1098099245d17ae2f58497088d583671f81f10669582e0298256ac131804a45560786ba0d7c5de5605819e033461156038456088453555ff846615aa443c7630d3a221aab0d5ff166954dea9b9561157e0c74529556186320c6c52f553793762a3c18f8a4ca84f509ca9b8abea84f509c18d83151515509ea1389ba828305049554e2d856a55841a54e298d3e0c5471643fb80a60fea552caa51c520c7c18b8a9e954b2afc52f831315494eae3b293aaa72f0884093939686d308941b448518a7e21421b4c3691c5958062eb9272abff0c7462455fd86be2e8aafdc203061557e626f81e695cf2ba418a8ae6abef56cc18a8940abeb46048c9841122f157ce501831313a557c622a909a9c5b1d9471655ef81ba0162af6c5bb23e51316262850cabd708cc113822d15d1516e74b945aabd346f48d284171f41579e01182c6abcb16f420255e3803a00549188058abc30b4489c512fa2e641e416a912eabbf453c8a384131f01485e5a4831f1a1532360ad8159191926a64d4921713760c7c49f49a99352280c18e8944abbb0d4c1b4836b1759576e59f822117712c4618f831b1621571e32d95c6abb30c6c64855d78d3e327aaeac59f25c1574e5b4837117d157461b4836b16f9573e32d928081130224043821ca5931a741f392c909f517b62f6826ea7f70a8c9fd55cd81260872acdd22f2b3600a2ae5c5212b59572600a801d0185571eac584eeab8b105c79f55c3802e09baae0c7590ad54a8e2ab92a32689560633787632b0121260cd884897b70c5c5ed55bf8bda09b2adec787119556ee43f88348f231a740ad87910d9556e6301860518c556de01d8572ab6b0e0415e92c4ab67251418b89c4ab631a4c39255af922a0c5c486540987ce15aca049374ab5b05240c8559b826e062aaa2c31b2a8954f62c4858d0c653ac62ae8eb10dd6566a1d8c221076220c441a87bd0f9a54f2abcc1590d3e55e2ad5c31913750fbe1f79272ab3f1d749f2c1272b3d1ebe9f287aeab531d243a782bf0612082c1a755a787fa1422ad2c03902a1568e2f1860eab431d243a087250a96565aacfc2210ad6224c44887bd0f8e54f6a9e817eab0356042b5559d91be1c2aacdc885114556660cb853cab2f178c3084e078c5a381a978c2bd069548ce978817ca36f46dc91991a8ab2b006c01280c2ab2746548bc8459202956461869544a74f0564116830f274d1ca62e68728ab1f0ae4183467f8e821d3c33f86d4ab1b0f341e48508ab170f343318592ab13147c36d5587808e01b2394c31525d11b3633184ee87e308b4ab9889310fa1ef434e815b09f651140bf83f1005e01b2364c6cd0e521b22ac2c75d0ac9560e1138a6a919f1a7c97482a3110e233c0f5880f1c7d5606449889111a62304363872f252d55fe113957ea8af02bca2b557f8ad2224405787c71b914eb675893ad1d7d4bce116815925e5124e06c816109254f8e9f1948aa5ef0c7c97b449387ce1a94249557d8a4e130c77f557b8a2613baaa6c0af06e65532abcc7910d8d55de19c826caaeb02ac0538b72aae71d8c2b540eb8046007c07552f3a5e615a282dc2b520b555c6264853caa0f4f8ca8352d1a5a215aaab7c04b293a1d2e3a5806ca53f173494f556d824e05faab5c7410e9e1b52434c84f29f9124e4348492aad30db48d2556786e24d92946c7612519559615a9500a64b02bc9925563856a5404ab0c20b0611557e0ac8e3eaabb01b43bcc77f0ef14c961138361264955563b19554aab70f9caabc69d09f5555611691ccaaa31d9c2b252698b9a49a2aa7c81106014b260fb8492a39b4b24a2a4faba39a3eaaaa6c1270309552634f83170d9549a63b392690ad5551e9109019201a114c808554586d24d921fdc5bb07f5550e22983daaa7f042c25f417182e20c2a8fbcfc523d2104c8fb54fd8b7653f245dd203209611548f4433b823a0cea3e7c7c929e1072e1128371117507260cd87cf282106160e481e9039506060c281eb030154f60f881c4a7cb204471f43d3a5264f941e94b45968a332c18f8d00aa6f2a7c1888a8eaa6b203470d552daa5a) (q (ReplayFast.packedGroup 6 0x31fc1878c4a81634fa40584e3386de0d546614ddb8b3e166c2d092129b4f0d4493b4d6b8d5a0c225f6c2b706092fae02185ad07c52706a288254854f0d5c5f68e4f1d7635ac73185b500920bdc12b87e10f060a9c4e082ad055e04243268ddb2a4e3b1a4e0c9c11cc62fb472782cb059e54ec76342a79382389471983571d7616d45f68e4f1cc60bdc6b5804904ae1f843c182a7065a3a2cb388ec7059e355a4e0c3571d7616d45f68e4f1cc60bdc6b5804904ae1f8c5f582431b4e5364a6a89c1054e1e041e18ead04b652f471942a786ae3aec2da8bed1c9e398c17b8d6b0092095c3f088b117d60a9c15581091bb6549c76386c10b321cac33949c19b4e5354a6c83571d7616d45f68e4f1cc60bdc6b5804904ae1f8c12183a50e8a0e9c3a989c10f0204246ed95271d8e1b543608c7a9d670b440df8b8097db3acc7314beb86ae0e941d383a90746398c5f58eb31c9e0bdc5f683551d165b5c17681e3071d5b5e6b58e63042a081c1d383a91bb6062c0bd8af89d670d5c1d283a71aaa17dca7294eb1d6653547638ddb078a042c01982db1ad64cc6121804902f64cc25f5ce6306ae08541d28207074e0ea41d18beb17f20bdc1898e4f15f653ac0c556d5845608bc52e44938c4e124a158c5b505ee173c453880d24d6095c00582b0ada7091403d8774ada30b2ca79548788ee521ab67cee125ba589ab66c0ff27dd5a0e3af86032d0604caa83c75d2a0d583632584c0ab3b19bc371875905460c44ace880f103e5832b65c227280518ee38487310c755b2697a92492c315b1e066941a8a131aac28456c5910a21eab61c60711d55b061139320ad7f0ba41a556bd836a1bec1a556bb847a0eea916c6ab0a3248b29d8d25b27614dbe0da936e8def0e241dd46f38de61bdc2c956b989863472984c5a126115ade01d80ba800715742ac8002ad6b130c68956b3806a5a7c42a83d6ad63132477256af8aba156404285e1087934be2ae85590ab6155c69783fd1a4d383616d8e0cad5b13fc76f4777811a02fa21bc3f322321dda001c84b2232216441d843700060f5ab4fc55d0ab25a7ab55c4d51b615aa626a8ef4a6130f6498496a78c9615642ad84baad4b15642ad864b07b64c2425d56a38f8a5a72b50c55d0ab2175421a43f38aba156c1f9569f80fa10da3c5c78b2d3b15642ad810b09795a6e02583f4ad33169423a83e2ad2f194c15856958baa10eab49c02d00d91e3e2da804910761e3c4069416a9e7010c2d6824e8f5f15a49ea84fa820b041c08281090f5d504e1d386ad0ead445e04b94f29ed3445c88e84151ed119661a094128caf196432b8756ad231bc41a7524da49a1be42f8834cad1f08bcb46c36f24514e561119394a61f08bc1aa92289cf703649874e779cf639dc10e568b8e6a1b2ab44c6a90d4e164ab43c3b503ee20c43de9414ad0b08bc18993df1de15a0e3988708ad031884463567f8ee2594a99dc22f267549b6936961eacfb1a74365567b8d561b4e28a86d2a6774cec07b56798d5a4d4aaabc15b2aad50561149414a6334c64b0c56778ede5892b3ac445093959ce3b089bd1126225446988b90d8601ce39a864080e30c7c91d400180e60004038567185de54ea96cc5a1108e193496c53c3880a57949cdc5bf0ead04fe37593c2826b04fc09a83a925ae08740d4939aacdf4a6c14b405580aa101ab36c6212c3d59ae11792289c1f08bc3b48e0f24511fde310863f0fee0a42b0fc7612c3d599e30f87610b9a190445b88bd10fa599ab34d33b01e9593e2e6964ea347468c8dd84171f3d599e43692c8accb188444f56638b9a1b2ab30d66118920dbc62e566186ce0dd466b565f8c3e591a9a6d34d01f1597630f8132acb71b8c9e156598afe161c307564fac9e1902b2bc22306f2029c0e456558bca183ab29c3871bb150ce34386d491b71d9446d53c386aa096c3b4862127860a3c0f681f328654f0e3fc925b104220b419b81e9267d4d7e9de93c310da1ffa099c76926be0eba096c133000a04b2b28c1f30921593e93686c280d300bc0344aed8b3a2bb277ec0331df94fd637893f4ac0708a4b0155cf85d2573aa8ac2e72a29563e357958e82e31ab40b8555f862e557a9bac62726e956d637a95b4a8531ad40b85323870a50a225cc3c50971121e2ae8486885316cc2144e578782395a405c247101548ce116923288df11bc991564d87fa143a96fc5a1006e4b7c33d497b8ece25ecaa84c9f82b2056c64f561dac3a5862b25c2b5069159262ea85d7221118ce2de84990c6558a623c8610ab4358a4ad05647ac3a4cfab21cf35082e403279dcf3b08223d028fcc417082647e2b1ec23f07124a92b19c0312495589e3258678ac270c5459251e38b2e167c8f15611a45e064a933c8990062499aaf9c037249533762a58cdcab4356845dc5437a86e2ebc1b08ca6abb7584caed5361863e2d3a66ec54f2c4e3372994c76726514c9e3b49327268533769b08cdd2b96129aad8d25b277956861b08caea86f0db41aa8ba29c5308947145361853658cca1b95bf19ba08ec06f829d01fe125caf995b10b0a1a4c2a095a106a24d844fe8a0112ca55fc4f95361a59a264c4bb9361143d57ce04c8149256156c60a4818b02c60594abcc249005150de3a48741070656c2640c31719014fd61c1834c973b0c5cabc4ae795ce2e7266ed63d071a) (ReplayFast.packedGroup 6 0x4d3450053cf86ca522a987c631261d4da64eb86e126de27f29a6c0cf25f708c497d530f87920f2c074849ca4931daca359249261d4d2e3a4849c83af03a40eb52e5856a35aa94fc5a12d9d49ce0cc82270ec64d14449888f1122234c40f87c711ba071416682d528954576300962aa2b708b4ae0945d2abd455e11a9440a2a31c6c38a8756a29b06641b080af2d81440611392d0a0e33c7422c8db89dd7116422a8eea9e2f089c9804f118eda50ca6d2c4651b493c2e2f185e50ead3be60ac831728993bce43e95569dc70db453c44c58d561312342c74f0e821b6a33ec67d0d0a164a768d34b24193ace3b894d49d3b0c3c5fa46e98ede53a2306c26f04d617bc1a54531aa4e1b62286c6ab0a19123601b83d688bb16842cd919a87df193415941c388da183206bc1690d56147428640d3884e066c44680af0a621cc437286e908ba070c23084b5092212342cf803701a6035c1f7443b833610ea72bc54b072d394e11895728563193416782b09157105c45583f89c7708f40ef48cf8b9a233a71cd19d2dae406a712c2871c4912de02583c522321dd425b949c9c0353e4a4e4dcb892a389a225c4590896115c8a28dcb218e380422882df1c0a12148a18db3050e3de4712d4ef248653c2700c27921f9372e22c844b228d36ce04b85f104dd112e22584e909b641c26d2cef9092a0f8c00a801729661022225cda51c4a114422b844b002e36941f184db22a24b948a64da5889600cc22b845109b613446d98beb1b4a455c2d9859d078201d4085864b22a2025c7bf910100960914b0045fb8b3a192c2fd96269b67136c273915c889713446d98dcb08961744019845708a20f140858e3900962fac2108da522a2165c2d984e70be24574880864b048a01ec9394dcb89b63dfa225cdcb09b63dfc700840f09b6139c085845708a238e4025915d22a23694226844b0b6614a424283f7295e583271cce011c4b106c26d914c9c0311445f54def89b645726e5c4d11b67136c8ab4da58842456a6bdc5250321350e117836d014e4d3263dc69d2cc52c760ac94c72abd19de11180a9276d16e618b929e838f06641b281c68b6f1dc4b5d443b844e15a49e7853286b30d64aee9607174100e621d803929e60a9a21dc43b1ca616dc1708e9c8b6f19dc2db8f111c4a09dc71d45b78b6e19dc2dc8039054e11fc30946779b6619dc78894a904ea38ea33bc5b71e2e10ec7298d991de600e41538efd09d237ba2dcc745074a1d4c1d1854f0dae38845d5443b80720a9c274843b05420bcc2dbc03909ce0a9a21dc2cb06ae085410c8207041e0bbc1768f171bde39dc326810905ee355c93588c31c1a3c2a01cc357042a0864103820f077e00e478894a91c7610ec01a807b0b6e37bc2dc82cb0cee394c0848e77266235ea33bc5b7079e19da2dcc5b7079e16e47298677a9ca366427745b980723c441cc8e9d295238ec19685b71bde10ec04d83a5040e083c74e81e71d6516de21d80391e2252a471d950f04ea3a7221dc0391e2252a471d83cf06ae08541d282190e8a081c10783a70ea617dc729843b1d3a0cb42db95271cee1b5c17b8e2118f516de01c8f11295238ec1e785f71ca610ec74e832d06ae08541d28219040e083c1d38def1cee063c17b8b1d02f635ea21dc0391e2238046d943998e46528a026c2cb2a7500e61cc804d1c7600e478b85ab04ee3a74177927e8733013471d82791b6501360268e9d1c4a09ec6d9404d80723c5c1d283a30e420bbc1c840398b3e0efc1d283a7075200e471d94bb1dc617542298e251b6600d446a807d1076211442092390f7222c421d93a5009a37bc1cc82cb05aa0b747298e9d05861634abb439990e217541ab82431a860e641288e531b323bcc325810b097e589c2958e570fb619dc097869d2aae1c0c2db94b884a349ac121864d02121f6c3ba82511aad01361ab824329d6394c32696ee80730134b78845108b2114c6d98ee300723692026c5d70b3e350c1ab83991bde16e446a804d2dda394a2dccdef0bae167c1e783bf1a860d5c1cc8db30bee00ec729864d02120b5402688c508a6372c7718ef30b721ec442381b908dd16e6121926b10e21f6cb4b82b31c72525c2dd85b906624d54b629368809b0b54084864d006e0efc121883b108a210493587db0f7201344588d57056616dc423812f0cee19e40cc8331044252b26e5c64d0076175c2cf83bf06ae090c22884531dc6023429b8449092a3b442dd87db0f62372c42356f1adda394c326859f2de247540188d7aade3175c2cf83bf06ae090c41d96ef8fb616d478556ed879e09e42fb56eba77e0b22b74c0af1ce10cce0cc8332a94f192c08594a683db141c20640f98c0a586a079c0f303da03e2039c761106220cc46988b900e61b2a467c767119d1f461cf81590fa15b9e105834aa91b033ca4656e5884e15ac9e78534adc7107c24e56578c06595a978c6f525e158263ad9608adc302bc3038284adbf17d439256dd8b36105ca6956db86ea4c5ab6cd63725e95b5e13c9110a22b471c13c9114ab3b0d7cace464383da190c45955cd84d6023cae654d98d121b62a6ac6ad0db552f6310951aa8a31d9c9e4538584464e129f4c9f30051252e4a58028a7bf4f7cad58b50a7bf0c6c18f8b129d8f060475dc22b27bd3ab608896969d17412c360904e9cc7179c2264e4f966e))))) (q (q (q (ReplayFast.packedGroup 6 0x144caa48a0b082a105c8e54071ad2e0b2c1e383c9079a255c523822d0ec625942b58893111e226c3de887d1022234c41b8a0712fa25ac0a68543257e28fc2e280711dfe144c4ea8a11062e557c77c95490b965aec0bf92d9082a472a2e2c97d029a4afc16581a513ce0e042e28a3928c6172c4ea8db7856a0bca2e5c9650ec608b418b8ef92a925aec0bf802f0b3202022e2c1a5033e1d8c1de83c707920f2c1e68eff0a26275450883172abe3be4aa485cb0b8a5aec326880b082a105c21591c8940f0f2c1e68a070336066451f936f13cd281e4ab822d148e1d8c2b5889b106e224c46988110f7a223cb4b82cb078e0f241e68db70242048c95f807109e23bfc28989d514220c5caaf8ef92a92172cb5d864d082a105c33c91cb140e230a038c95712ca291c11685570a4e58544cf8071120558561d08785019a0364b0a4db7845a1d8c2b588910f8e224c3de896502fe36dc18b835113aa014c26f82f3056a0d844f3496587920f340ad815912c95aee3b183c9079a1b1c6ad869f12c950ce1e483cd0d3a1a7ca19569789ba014ab31c36f2599595e5198eff139d500eb659403045a24dab11c9031279585649984a31461582e3b5875f1489581e25384af2c03037c24e55ed87360e844818992abbb0f9c9ba55c194764dbc4f1558d8ed21902ab4c61f0c425496516930f1325543e3b3861f2a1d345e06780cd1a2d543ea1888a0a9f311548dc54e986d64b32513c7711bb125ae4b5854d0a9e289a4b5c96b0a9625f2a18c89726894f860548ee8a42b109c90a52018d5a1b5a0e2c225033607128f1c39b0742475e481897ea3670f241e6850a9d5b50c47474e71814e39c234ac5910b0a0f1c1e586950e3e152caca86471359200e2d0864d10063ab2891c6ad060d43ae91c903b90763b827f6c85527493ee6009885f08793ece1dd95b293f3033c4fc89af261e25fa323d2010c8e475c22b902e93fb1d7442449f9819a036448984a3135d191e22984592075014e1e383c91f5627f49f494f900a600942c783cb2ad254944f9950f04e2114c89182772365014e17a80530796191c8c491ff223643aa323d61505ea191c02949f3856a0c1c18287472dcd191e504847913e60f1c1e4956929d2478c9f0883b101a191c7f6827b21b5191ea7395ed282d014e1e48fb313f23efc7b0859b0b66014c12b86470fc527e61e589f91f7153e69f49615138e53e4ac68f9093f3114c4fc8fc0ab1b16147b082f71efe50d417492beaa1f114401283c700360f2ca8754f993f253e2ab4c3c7079a0bbc17684eeaa4b163c2289630a9f3009400d83c7079653e422886052a1f1dec90054f9ac2a27f450494e90c06152c50854e9a32a4834878911b8f1e0fe24fec3c727d245e41e39615004a163c4fe890309ee262414e826f123e446c12d89d906f6469450682751dd127f6b0a8585078e27f44a381912a4a0bb4a7449fd86260c7c4e389fd141d53a6ab4896693fb16142c783c70d5a27f4508860f0c0647929f4c5850036093a967c59f27c1345e4c5930f14292816310861f145e4c3c4cc4a01a59e01ba4fec76d2c4527ee2dd960a93f316142c7962893e7009400d80ff08f602fa4ebc6d5130b1d1c392496593aa3bfc51c491d814e4eba442c29d09ed219e1cf83a1130113de27b8a05110a240c4c2891d13f203643138a0113ae259411388670aae0e841e483cd033615a4447886526ea1e141f3815313f614443558d16923b28044eb8965044e24744818985094227cc4f6c62126ad275e500891d120626144eb89f9094227cc310860512f5275e27b8a05120627f44f689d693fb240c4c284f7140a15244fe80270042009400d93ad0aa24fa24f6c0250b1e22361378a9a90cf24740138021004a006c4f684a329d213dc5028867110b15044fe486793f2280427b8a05120626142138ebf275a219c43289d7110a223c4468965153609649af488d911a1c9c9a2491d89ee2814010801b004e009448e854b27d1247627b8a051206261448e80cd140208c42b488950c2e153c4b280a901e950860668a03846203d227bca0309ee25942a6860713e54da611894210ad5280e5008903130a18844bd49c58c4258aa27bca0129f213dc5018759138a240c4c283a107960f342ab82270ad6223c44b88a1291e4da2a7cc9030c42261227bd4f92b1a28043ae950f13fa1b840cd91cd13f6089c2ab8903130a0e842b58849111e220c29984f72cc956364818985019a036448e84a113f1543e29f94f99402089c3ae89f303721bfc1e583cd0c0215a444888c1279e275ca75d36f0aa5240e14d8902a9d312949f454d5846258aaa63ca45147652e63ad9656a2031d9c0cd8127220152ce1e483cd02b2056ca57c9d1295b3bfc51a54a384020eeaa4bc7610ece29028e6c5152399517611c838b2549240e14c8902a867257477f896ea817187cb15450b82d2142a9a6c0a9038d4736355958c938b0f241e6869f0d3a271477f89fa9207240c98784aa9a2f54645014903a61e27e448e8287269a12b448189458a3e5852481c3c70792240c29084229207280c2078a010ece08c430f83c9079a2514a29805b00c2223c44a93152816219430b88b90baa37dca34864100fa16cc2cb890309e23bfc43491cd1389240e4a28a031402240c1de89fb1a7e14fc4fe84b51a2d4d3648e930f13f2) (ReplayFast.packedGroup 6 0x1c20e4c19f2ad2068a0e3c31f0395068e0388759044252ccaf683c9079a1564370819b03fe51b445089d10d3a52b20cfc0cf019a5492056c92b06f2029c30181c900e314fc51d405f800e29043ac8953044206e41e683cb08a2154c9b789e3015e5b0a003c3cb079a001c0dc819f08a253ac0cf805f00e2001c3ae82270ad6224446087c7111e207c0dc81a309ee0dc4ab392f713ca1b8c0e38e8f25aa500c47980ad1011068e22881b90aa6068c1a882270eba0f2c1e6934f015e1b7cacc932083470eac481875d044e15ac44a88b9112223043e381a311c2260a0d1c365038e4f3c2fa921c833f017c03880070eba089c2b5888f103e5a5c1e583cd033e068c48184f703e2262c50c936f28ca276a0f8c75d044e15ac447881f0a7e28f44c881f1024207e4a3289e083f30dec0fa89cf22b60a8417941f586f636da0f8c75d044e15ac44887c711261ef41e483cd03e227840fa817f2ab20564b2b41f586f60c5c4f989ce83e30d9496941a3aace0c7c511853f1479068644888c106f250f202fc071000e009c01080250036255402f894b0a7e25440cfc6e106f21d74113856b11222304032c6030e19017e3ae82270ad622443e381b907960f34228805f121a4d34a75894280bf089c02f894d261e128c49e89470c421804934405f8eba089c2b588911182223c44183cb079a48544a8936f12860d94b04400780e21d74b4b80270042009400d8007126e053495f854d0a86252c4a886e100ca25342138565111e2194441805f268d01964aa85570b2216142c7858b261e24f41d080650a26128c4a7890d0d3a08c42b59665111d0196987893d074225542ab83c907960f342938eff0aca250444788950d3e185c44f8619093a031c06f890d046202ac07a400780e21d74b4b855707920f2c1e6822d000e25e40a692bf0a9a150c2b58a23147a224c44786e10f7a204443281a1146e3bfc28989d3141e0194517819f093a18648ae419f87920f3477f89d302b20e7c06382050426037c3c28511125a069439f8ef113ca0e047d9406582b2242c11683bd2dca3afc21381f3033e068c4cc848f0922240c1f483eb0e6a0c4c180806513810686116875d0ad6223c43286e1257e13c40ad852703421cd439b86a513a607c451796e5084e59420f8c22d0aae4c3c2518999125a03343c281a513ca0e046db41a18eba15ac370888f0aae0684517930f13320e84502889e83431d742b5888f10ca1b84b72842700bf07cc9a44007800e00463de889328a5001e11680710eba5a5c16583bd078e0f241e583cd00be3bfc0d0828b029a4afc293854d0a86103c2b58893111e234c44180070d321a6c34e8907142e28cc00886c90cda07c4a26817f005e07d43d887b522321f6c420842b07b2526c8e441f5826221740cf930680230f241e68eff0d3a285c397822d0eba15ac44888c10d76181c3834007845a1d742b5889311a621f41e483cd1dfe0f1c1e586cb03ea001c00882431212241c482815b2ab2555ca2681310f621ed488c884129de233421390e283eb1d74116856b1126234c363866d0cd21b2c447888310fa0ef40fa87310b6207c4a26817f005e07e4a318a1714664c1c297810708564c3409841f9805e16c4085885d0f62446443887db097e188ca77955683e30ef40f8815b02aa285c5199307268e12fc215857c83eb1d74116856b1126234c36586c7111e220c43e88970aae07d421883ef030607e40ad8428886308b43ae856b111e155c0bf955903f210a69e68a3283eb518c51986e1260e07d445043ef805e19a4449887d112e0ef41e383cb021621743d887b5223221c4420960d097e233437095571142012ca778eab08621dd2145c22d0eba0ef447e943312de056ca26817f005e014c293840f0ad6224c447887d11a62194aab946305161b1c36585b30096042c336885d0f62446443887db0eea2064b0684332a82188c24841a1845a0c7c48184f703420fbc14e890e87df51444ac41a18a9a0a74b29873f070e08e4012801b017e0c2c105944680bf08b402f831f062e56cc4818981053a5144ad7405f845a1d742ab83bd07920f342b58893111e234c02f88831df2060c4ae890102a607c40fc815b02aa15342a189cd1392273c28886e1268e4c1c34b889f08560a2c36386cb0b6212fc336857c80bf08b43ae855705960ef4408805f051606840ac869f2abe5524a2a817f0d8e091c08485990b6a0124017885d0f62203493587db0ad6386c1f7888f0c4a523a0d0c75d00be0a2c43e822d05960ef44ae89010a9a150c2b589c9139e224443081a1021600bc09887b10f6a1edc4388841119212fcaab8d5b2cfa16cc68d866d0bf610a422d428b8c9e19a436341a1845a1d742b5888f1106014c1e483cb079a05fcaac815303e227349a385130a22109c4e3874f1396019c24e80df1229017e408887d00a608b416583c707920f34a31805f02fe05644ae89cd029a144c84b90a10826271a02fc053045a1d742ab83bd005e15ac447889b0516041c09887b124d606842e281a503460fbc48089cd0eea144c02f89c687df1a7caaf83ef0d8d06861de83cb079a4dbc2a1895f11fa25740d0955328a90a2e441802f07960f3498385c526de150c4af943312ba523c365955f0fa2515414585b10212011c12a81310f6e1f8a2e2c053078e0f241e68a33139e)) (q (ReplayFast.packedGroup 6 0x2834038c51300a5013e495819f0ab257b44078785009e38fc0d282a12646278a008c01101a604940388a0c824b001c092840f0a9612ba069c0070a96034a0f8d3cb12b1034e3b181f1137a225430b82310022001c2a086ff0a9e0a2c069836912d607d40558903275e25621b4c231014e55141b993af1206113c4c840d3846226b44d9895b0156034c9d791d685171d8c4de889b106e1a4c723814909ee492491d831528560d441b682f312be0ad44ae41f18ec6049400880070a82249c2a7854b121e248406983e909ee391c4894125802201c40928a0d024a001c2a0801114760fac0ba86ff078e0f241e583cd110a07c44dc869302923374010854b145a287c1f3842723de47c484f91c9096612d401b83d12a6107c618d869d12ee17341b441258022001c14583bd024a07c40fa854f12b507d63b195ff113620dc119831b076907c63b195ff111e2194449887d2a8a07c44bf930f03ea26ba0f8c23303e104963b1801104761a740038541120613dc1f881250a9e10a44d9895b134625fc31092a2885304943b1869d0ab610a44b8895f12b20694375835b04b60cdc41088a30c32189c010896c88531d8c1138429085626440e58a2b0942453450c442b86ba49ca214c22713c2260c0e589dd09420fa44ed43f186fe4a921dec28b0ec601c42a089ab1416153c4b383e90a962822145c7630a820f1c1e686930a9e391c0a48cdd09ee13bcaff854b0a42224c447887d10ca008414583bd01a625b44b384272ab60f9c0fb848e877b008450581f514550a2e0108a15141207d630f92c881a70db4abf402187920f2cb004011800e15040138021004a006c1e483cb06e20fac008893f12a224dc0fa88651106254c113815111221f1c430828b19ba0fc44a580d32c022532069c8fb077a034a1f8c54b000d0a2e49b890d014e24342a08951126e054444a8617044e113c9d7836d2c4507d6447895302a31d8c9a2401187d6001c2a0801112e208840a8888f0a8255cc51d4151800e15041f5801112e205441b8887928c6150451d85410dfe0a2c18f81f51206249c9e5899085171d8c110815b28e6540c44381232c1a166443888c32c4d013e4bb95ed1256066c0cf878480230044003815102b60fac2ad804f07e2240c27b8389051600942c789772bda24ac4c9819b033e1f543fe92a504de08049fa927904b6278a1f8c28b0736152c4bb892b143e066c0cf87d30f8e0db4a44404f80a6004400383eb09e216142c783cb0a9625dc2938a1f094628b421395950c2202bc302903e8023001c0a8815b06e21a7427886ff0ec608b402780ed00a6149c207801103ea060cab9889310fa234ca3195570d8e1b2c259804b0b320fbc33c88c90f360fc20fac31f2c7a13da027c15107d60dc42788007009e103c2938052809f013c26f8052824b0e741d08982809f08b40ad855b2ae6013c4498811111e243c09281f50f0a033c066896d261e25620fac197034a257ca8095650542557c4ae412587360e844818958809f08b43499573112621f4a3184b50966226c3b1815b0ab6066c02788490fa20e6c1ce83a1120613dc4c181f51301013e11686932ae6224c43e95570a961d8c37f842911f2248402795af063e13dc0fa914d122d013e027822d02b60ef4a3b9503110e04942cc83ef278a19e2214c22d2ae6224c43e9557009e225430b87630dfe345c06780a911c610a4a8183ef110d10a60bd80f287df1664a66881882a3056c1f5837109e2001c2a080270036478c0a8895b085226cc1f789131372149c3b189f9109110a61b883eb0036009c0a8895b02b6088427883ef0a4e26e469f876311fe478c00386ff077a128c4d7842928ee540c4438125024615043258599136619e49e2884888530a744d443ef8d2a4afa1f5c54f000d0fa61b9945686e3161400d857485170884114890e83f30f2c1e6889f291e1b84ae041c9a87e1cf46ec40718a42014a02fc92b298e25da003d3e900be0724b3181c9000e572c02f890309ee0a2c0fc875d137a225445c94510c062664038863c851713dc11881f9853a24b448f85cd0c0658e20e4c05f039208c411988851265072600395cb1422291c02f81c91206267c0f8c6212a31072600381c912fa08d452381a314721a7402f814903e207e49d541f1839225f400381a31472291c02f81f10cce540c0038235148e05240fcc31503be27520f8c1c912fa017c523800702921614012858f078e006c1e5896b0a9a185403581f90d8224cc05f8f2b0156410422990348393001cae58a11034628e4523805f03e217340e441f180be291c3b180072b9605240f881f9126626f444a889b117220dc7498903249e267a0fcca470476077c4ea8315110907c62e68a108397189ca0441c9844e221a056c31511b5017e029805f12ee29141bc80070a42290402f8a0d0b9a25dc5228759039213dc14e892b095e088c05641c9aad24c9a0d1c5172365017e5208a450a8628ec0e381a2800f001c02f89770392150c51d41c9800e29040e3805f12ee29140d1c7590a9a068c50f41c787920f3434e869f295d068e37085590c0255a4af6889f114222cc0d18a2d261e52444c941a390da20ac2139651268d01c62e6898880bf001c522800700be254c5208a1f039224ac0388993094228b406c8627034501c63ac890306e2071c41788c12876) (q (ReplayFast.packedGroup 6 0xa6c1f387692bfe226c41b823325720d44003876d004a163c13781cb15361bc4297895b0c421a24b6f962a83970f9c11984b5004e001c1e689431306268c06b8cdd13be00840e589dc897f00942c784bf122e223448743f1809e180c4bd43e788b6144202fc00709ee1dc448183cb079a0f9c9b783f10852017a288c02709ee0a744868903127a14444a193850e5624dca2e89568a23009c27b8007053a2434481893d019a18843b883f10852255c9fb8936897f4c3c25a8027000e0f3448689231256035cb3c8569124a24549ea936c896b009c21884b3928e116e00381a18a46014a013c027110a068422d822b063226e424789a288b7009c0d0845b097e08b414e84f70626123c4e1445b804e10c414e84f70456001c34686ad034214442b4889b106e0f2436a829b0e8200840fa84a7096612d42a6845b0a5f3a4c4ac451193c6001c35683c9053629143958992897f009c4e88313110912d63018a30896708acb15448f86aa4ae2013c0270863251400343e793c624ac4c993850e5625dca2e8a4487931db4b124027804e4c3c2564273859e200a0e3c4172241009e00381c70d5a06842c8802722460b1c17486d503e31dc414f41c7804a06842c782730b22009c1e383c9059207c427b81c70862245c48f891104b60f9c24782f7217e104c860448f878e0f2487f841321f910c60d081f109ee071c1878007004e1644164801b004a123c4bf89892cfe019c4ac80bb0861123e0d081f109ee071c1878007004e164416480250b1e09cc00d848f00ce27644d5967f12ce02ec12d80a71fea0bdc7f1448f800e1dc4012858f04e60f9c247965304b6268a247c025003602ec12d895f0863029c79782f71e650f9e7b282f71eb5071e012858f04e6006c4e181c7122a26041f3895d0176096c0538f3087cf16142c7945d13aa183c12d86031ee107c618981c7122a26044448617112a51ac4e841a183420c4c18c81f107ce268421889150456001c3b489d1137a225430b80f71b9e071a218c1a106260f9c18c89a10536260421889cb0456274422dc7690c4e4c542b4888f1136496c41b93bd04ee4cfa218c0210942186466e89c913a22754300897a87cf001c1f393e888570e6c0cd8e9883e3068418c822b0626001c0f8930f0856033c4e583e7135d10ae0d0831304560c640f8842b05362452215c00707ce0684189822b063207c414d891283e3001c0f886ad08623c442154431818e001c012858f07920f2c06680cf12fe263497282b5096510ae0f8843103e2031c00380250b1e0f241e5842b08b6244448992e5056a123c259c20b093a1d249a8445b83e2116c4c9848f81b228b222dc0070d5a0f341e5936f0042128430c8749143e28ec4dc8da71c5910c600383e7137d10ae0f8842b000e1ab406383c90796244448992cd01b20d44491934b1c5910ae0f881f3079a0f2c9b7842b1322159c4478883268e10c44c584a103ea159c44a88b91bf510c62b388951172109c300898d2c361864010442b81b2188421589af094245744d6442b800e0f9e15a912283e326044d080cd01b224544e580210942186466e89c92c16274498a860113a906861958007120613dc3b883f1085210ac1dd821f047e07c422d8431091e24cc1f3892b034223da247c0cd033e3a844cf445b800e113e3b883bb040610ca218c90309ee0fc40038771085210ac1e683cb26de07c41dd823f10ce10c40ac844f298e24aa227c0070ee20eec11f83cd07964dbc195844f1d4228fc3b38848889f24cc4fe83e6886310c44e844338d5a0c2a218c00713aa273c4fe91cd02b627320f8c0070ee20eec11f81f1121d10ae27b858500360dec12741f183e225da214c37d1bb10fc600384f70ee2240c012858f0de20dfc1dd820104de0d321f5c23d07e10fa60188a0087cf0f2c1e6892726de245a1e8c5cd29790ef6055946886d3066c1b696e885173cac96191dd08ae40d20fac61f0c422632038c39d0ec201c20d1c77900dd034e115961880e3187c758404f8c3e1884491930f122100467f294a4800f0044520801100e2240c4cc8007279624b2003c011148200440038955045a0a7427b876b2bfe013c95b40ad824e58ea003c011000e150451e8a4100e2240c27b8999047a391c4dd854f07e225e44f2822703360dcc375825b11ea15a2038c01114821dacaff889b106e08cc914804f8022001c1b6854f12f1004603881a3009e004400380ad124a08c472988950c2e034c46d831b1362153c14540d3920613dc4c7945d123a25ba056c0ad0022013c03881a3000e150451987630476077c0908143029225bc4d8822703364b44aa28351254a13da056c01100e2068c4e6804f000e02b427b823d01a5071e4e380671229034e2c2801b254a0e24127407180e20f241e680d31dfe013c003854b095e0a7427b95b300d501c603880d3809e004400385910b0a163c2c5894f00a6149c2a08a3328a6223c44d8865106e152c50b854f12de034c98784a3131e4f8449240d3942e28a475f898f1d26240a027c011000e0f241e681c7146a3bfc0d189d112a60c5c02794970a9e25dc0fa87c111ae1b2c2e680d283eb068c4a9822107920f3477f89d102b2001c0bf812700a626e42898cdd004204962a584a6809f068c4a983c9079a3bfc4e8831702b2150451d892b0452013c3dd8ef101a7) (ReplayFast.packedGroup 6 0x178473387db20750f8e0c789771d12166420e855f0ac225bc72595131ce6192c1e28d3d1076229c46a8e6708e6010c1f184db081e3b5c2e749698672093c1c88017053209aa4a4c18f0abe15844b78e4b2a2639cc4bb8e892da2399c3918e850a56011420e864b078a0b2c93f8da311aa20ec69e8e2f0672093c00b801929f514ae4bb87510e861b540c78e8912de392c4a487231d0a1604022841d0abe1584a898e730c960f1402885ad1cce153c2958451118a20ec69e8e2f06723fcc35dc02304e114ae0858599083a192c1e28d410aaa157c2b184471cde175422988c5107621c43ed960d142625a45108a1b0a561aeca8749498b0201140c780510b4e16b47428e67129207942a6818f1b46399c74289771d1201142cc841d0ea21d0c36a855f0ac225bc72595131ce6192c1e28563088e551c7378ee10baa210c3eb8a250cde28824a4c41d031e157c2b0896f1c96544c73989771d12192c1e282cb0aa61144462883b1a7a2524717497989ba1b6a4b7c96f05aa063c10d82170412084474484dd1ced25de26e818f12e3086c10b8209042239da4b7c18f091237524b6c01527f125ae527830d14a5259e26f8192831f388c02882db008a0b2c0c794f31d96259c6c8418f8ea2085c1858051059a12240228743041213740c786db163e0eec27387212b9e357c72889678f1e23324b2c68d049d257e16a92da92bb3a244ae8dfe92b7231441d926b0212256a4aec17b1b21256e3268f0f0b4223144aa8841062e52524acc959006e00c46a949599bbe00bc6b74957861e32124a9c21b042e0824108895287a7166c1e94955918a00dc95e49539cee35fc0bd8df292a3033c30f9370929f0c4c64a494da7be338459b831d1895252e0ad9474928f03fca7149458b1a160c3084943802a53822fdc75d271501963ad837900c90f9e1f38e2d06121cf42fd460b8c12182c481494185de5afa008c011293924fe16d817b294d06d60da86fb2a0a0d2c6d988a926dd24f6147873127311b7e36f834e926f08cc3019646926722cc92d93fe919f0c44467492d8c4208c4495c6032c55249e0ac815b109d1f2e3e593ae924b015c70f49238152494a490c0a726c5247e11a92b103cd247630f86052c8d245e25c94ce81cf039c014491586da4b32489d4d107ed130608584c092232f746248c4d186a124c627490f99ce302c642849319d91bbe28b86ee921b1d6c30094109217089c9ab49098dc2227c44788f6920f08a403392512c3d213e42789fa920b16f49cd467da48653f2003c0070cf91bce00386f29207001cb444135800e04d2480c00726ed23fe003961091fb001cb0748fb800e55e247cc0072bc523d6003945a91e7001cacd48db800e381a446c00728dd2226003941c910b001c9484867800e4ab2062c0070189217600392309093001c9174029800e00a22c9c0070b251b0e2e694848c7318e439a86c288db11b4a844825806649ba405c1090c9a202a387c2270e1d1b2e2c186ca90331d6c638480f8c425632404c76118f5200e22a96b28fa708ccb6440e581ca0162262c515098907b62df81ec8f83059495046f78ee21bda3ddc2332da905ae0b58bec8ef30e0cb25473788363692394c00725ad1c461cf946c8e1f1d749f146cb8b12571a364c3ab15cd1a6e3b287288d330ddcacf4695882a55ba336c31d2995193e0d294008c4f02ac3029258897f1d9c25f4625911e4bd2311c6210ece318493c4615860e0c1439f85fb84060eea2e5c23d25490cc634386d885fb0cc417d82fd24c91716b48838e8b231d7cb47458f8c3e58722c2c22f2c3114be10982968a5b1b8c213935489ef08bcb2f40718d3a01c2259c61f0466591a247c0ff0175116e3ad86030e1110c6315829687e31c44393870e87cf1d1c39f837b29460d2a1e6c37d2a090f2e3b192e8878f0694375833705060dc63f9882483eb147c34387471bcd072eb3e852d2aad06863018b1a833f1b3c368875682671aa42e0405f806e042ca9183d880a7316c0358c48809f089c1128223157900963b4951c804300847cc8415234d008620984111f45006e11593191c31001e02980070a3e0084481801b009e009448f898927962832027c0210036017c22d80210a5d0096003802109ee1dc400d8371004a017c3b3822d0ad2225430b83e7009e244c1f8962b126617d41c48689130a59da010c01b086206840cf84310966072c00dc29d09ee006c01285850b1e0f1c1e580ff094a068430883cc80370a6c003829d09ee161400d824f02660f242c88cdd0d5600840d0848f141904ce09985850b1e183c01283c7079603fc0d083cc8267009425081f503422914301836f0265164600386ad1e21162e2d083d88afb089c2b4456784b60a8c87c452f89ee240c49e93cb053a2432288c59b29a512fe11893b6833f52cc50680251256067c033822917ce50521f3c23100ce4ff49c543cdaa8e287a0fcd17522f610547c441a1804a01aa06bcf8b08223e4a013c413082e460a012c3e70736009c00383cd004a582c0d0836f097e254c06b95690c0628d46fd855b116622d40fc88c10e5e1c3225fd2cd07cd068601380070342255a247ca35132627442498a2c804b123c01244b5893a12b2247c3e7096a03b40e5c3ab081e12b4987829e804b0094013845b12a500961f382332572123c1b3836d097e)))) (q (q (ReplayFast.packedGroup 6 0x17bc5944bdb8be628625b0c21d16b7046c4bb4b318df6542a061c0890185283600e8a0c96530d041364aff98a619bc67b4ae7845a5602545c26b04da005c2c0824e948f41143609048948b155494047b38ee21eca520c00d08151c7638b871c947328e479d8417206d28fe2a98a3d89924dba51dcfc123ca105c90643c98d5a0f22243c76d090d02f605e95a4947340ac81884151e71255e6298957167d28de58b83171875262e4c58cf6946b2a3c5268313151527264e48cfa8f931f240374a338076489a503cc85140e33da518ccd300ce2cfa517c22d14a5001e003956a80231b040084a2d8df2164a058c07d016128ae28f86d8938f271c7e04a299fb63cfa512d0b52136105c7ab4a1fa06a1b04818471d8e3a0c224b8c971143d288eaf890aa94433f4c7ef84531fad287e18b8c7e9437286c84c8f550826428a50dca1b082e10447a84a1b9e9e10548494a198d661abc2c9403d807a351a50bc271142b16341644a1389ce1b62508d2332871283e35b8308941b008c0b9469995c22b7434c8a76867f0cfc1c74a0b867e0872504cc7d062233524d4d02513524072503c317167d28161bc8b42826f081410981370315270e4e18fa08a0f015c2834a01a2da46f436091c093f308d40f349e797ea0c4c58349e58d8246aa4f1c49524bd27868fb91d11f5e10447da41c79ed227840e38f6a93c310442098f6e92a7254c8b849df92061b524eec0af015629b24edc0a7175d26ae0c381890439008601089ab233d276682295c5205d2756b21901693a72aa41b18ac085631b042cc82b093a31adc2b149cfa53a0b1c1824949869a1be44a449cd8e8e0f224e5c3c1078646b24e4cc89062e2d0a4d7ccb106c633ea292cd7b0a4a14c24d6c9af135926664cc9024938f05ec85849c382f6422a4dfcf6d02f6419a4a9c953238526e63b687249367099c4a4c24b129126c63a3873d0da9267e4d8899f175d26c61b7836d178926be1b78ee2935b29ac1bc8ac0935746bc20b8f9a9353105c79b49a3893a12aa4d0ca6d06f22b224cfc37919ad140e281840693331b04814499398062bfc18f8c16932327cca1b498f95422b1c18a8ab4931b26ec5ed8af693170c446424989862a26ea4c1c01f098d260604c802892ff33a41898c9c92fb334c18a8c8e92ef11fc16246d78dae1a9c16245078a0e4f7204ac095089925c6189831f192d25be102937c92d30e9c0b3821c92cf1884b1a495f81c6036c2564145846e107209ac169046a04d40c54137826e051439443e7856a0dec1f3495d910a2566394829692a7423c8d88fa512a61e7442289591a3646a24acc4db237d254e025841512a50c9e2cc832692a705ec017806e924b14a426349058b424baa423c2d51e1d1f7e423927d0b151ece35686d48eff08e40d5837d03cd1d5e629837f1889003600689248ea30034482419f801a067a3a1c00d26cd195e0068f0a8ca700348ab4563801a45422b0c00d2b99157e00696ea826b003409a4089801a02222aac00d0cad122600693c2890f0034a09447f801a4efa20ec00d28810f8e00693c0822f003408b4309801a1d5a10ec00d04390be639181ca8567003449284088437041c0dd8130842f0c7c03542118cb63f52104c3cf27b5072e23c8612831f147c4dd412b8ca60aca028c47f0fbd0036108821b00a2085c104812b1ce6003473b412b80a2086c10b82090422132473b40458b42257a006c00d00a23a2432583e31aca04ac207818f0aaa136c26f8e671baa25642d0924b0b16042c41d884510824b0440688710f7222c40bc84c12a7e04c433c819b0eb201141f28e0b0396555c02494f129ce2204a6980cd0fa101162af818f001a0144744864b09b6399c2d083e31aca04ac20784df12b2162c42088b10cf21bfc6ea810b108a1ee409881b90aa620ec43884c10dc2492c3ac819b2a7e4b040bc91191a8239ac02294ef08ce121c737412b8e8615843a889710daa149a028c00d031e0114028812b1dae1b0426d84c912cd04ae028800d0ea21d0c36a804512a612241f1818f042e10740bd802f16820be42b18ea705c20c2472e8b2902120bdc097812b0f6610543bf8d388ac70db41b78af30a9e2d9a17cc3e3001a1d443a186d512a6014420e817b1682385c5b1876b0ac22d6c0178045042e166449f88ed02560c2c59482f90d4a315427e441d9c4601140068d910b32107402884890496063c12187891abe158c17083c50c9635a470688c311921f6c3db85d10bf23b6c6c58d4d090618423c4c64d05ee3c3c3c48e0c92a712241f1800d031e1d0c10487510abe0eec14e965307120dec14c835105da0b842a980450daa0144711845112d225bc4ae817b12a6357c26d895b1add25be52f8b0716c2193c5984969801a3b5c36084db1b22446c7654489801a063c3a18751008a1b542448e2329e626ec4ac86c10b9a171c6c88ecb0f1e0f624b3cd911d963c240858dc287c7085c1048967255d003602283e3001a086c10b8209042213746bf88cd0f1e39da4a4d2f10b251e863d0858124fd1f9e3258d3c8ac715842af8d5f2a2635e2295c54d072d0f8e26e84e71d71063e0c789771d120f8c73082dd00a111b63f383d887c7063c2af856112de392ca898e7312ee3a2432583c50596158c022841d0b3214ac4a4927f1b4625a4717824507c63a142368e6f29e6) (q (ReplayFast.packedGroup 6 0xdbc8894e4b99be4d846904a3f8ad24b348ad41b39c96154c51f81b304d5456e4478cd92b623012725ca3f1a82392a8abc2f3023623ea835c2d305ba41aa8a8c9bb18a60c7c58b512786362d8a890cb43063a33ea889cac106aa2aca87fd0871f32435c1e28b1d82162c7287ec7470b81438e1118a5ca18308c41138a489c67181c3718e32a17f137439250b18d1a54ea3bbc03b0eed2cce5998b4306c62cb2347c37506ce338a340c6810d1e164a855c71f0395428e274819087c74ad41f1929aa14303fc0f0c1e126091bf62f786fca13f046c16250978c0e0f1a7a7c0ff1e9d37fe6ff8422a12b141c24e4b2987722ca41845093840a4c0a65dccbb19aa5904685506785c654ca134c269052d412631881d701d259ba820d429080a389c2df830aa07f53d4acb8296a07753c479387e3015648d20f6c30703da0c12810c63120410ab608482aca06f1aac205502b860e141c1824ff99ff240ac8938275237d40ae13d827922253fe67fc904704ee408a810c0e9052d1acea14821324c61acc185443188d602fa133c26708612cce1b7835516653fd62d394f49fe70c243a886b69fcb28641834fe3894204041594fdb8c9658ca7ebc59b0b3e46627eac031006e3d2a7ddd08122f6466c02291349f73180c5a94fb5a1063ece83282791f9d3e6e3018b669ee307946eac47b1cd935e66bc8dd520313dbe23e8e6c9edb06dc0064f6b84f628a233dc6031a1919d633d85710ce915b62b6812c8ddb51643768df69ed323dc97d888f03e6220c9834f659bee033c9da45ed852a17b27add3131e793d4630296370ad13d3e24f80c09e7f20cc45c8f3c9e770dd479d8dfa9e7b180c31e4f3b8e62116a798c3750c06116c93a863c9b93029c6e44f2b823a0d32163c11b058d3c467888a2701813c4611f87710775183e2c6860e8a7314e42054f0f995e0d7c67c4f0b910a0a5a218c729086132c66748c0d19ea4eb46584f09a23213ca5bac3410725256e310861f16e914e693d8750850702bc14141dd8416256a0eac1dd03aa08720edc53909dd07460ed81d1043939be1d3811b281d2f6e3a78bda944715fc973411b823639ba38cc7190c251d163a987450da928865108a2308ae116484a45398a72131a778c76d0da93b8ea9e85548303049c0c04edb863e56aa76bccb506f20db462b411f8232047a765cd9f08b23a0a75fc731274121463b689de8d9b1b344284eb9894e127488b96bd29753ac6310962c8c1f160c30747198b461c6432b86109d5728644804e07821227024adc20303cd1e2616d878892430b544ad442b86da2482112c22508552d6e1b38e06842b08545ad47df806e1f7a10dc03304351b0e3b086c29d4f0de4b7046cb8b1a1b2a262c167028103960b280e482db05b426241ed80ae07b274ec2e10672160c2c095e704e13a661e18fb8963b00bc99849c184862702215c559085515ee1cf8b1c896f15ec25b4e8f86de5a0a3aac22b0ea904161cf810483930df40e44e7186da39c2744c4ef0a86131a728cb371896332c7288bb09cef2bfc67c4c97967a2cb457e93ad16712d2e18c8b4a9413282418695d8931339dc64b8c391312312a64bce85192e3384ac88bc89d0b0c6c1888c7e9cef348462f831b19bd31ee58b8b63165e31ec5b24d85863e0c545954a079b0a281a4abc9571cee2c5c1868b269cef0c4c18c8c3a9ce72d941898ca2929f253c5a74c8f991e2d241898cd29cdf047410e4e6b9f1211647ca4e67a2de3e1c20b91649c53314c61d89bb1c522e32730c22d166d397672e8f3d08a63d0a72ec45908aa3eea728c1271435392eab885529c671d7497f95849c5f1d74a3e470f86ca1c3a0a2c397028a0e421dac225076938b60ad93789c471d941d749fd81b227f22e2c5c5072d387e3a88a409c373e648b2817b210d385e105809910b9383665a8b8306de2e42705c36117052e961aa836d1749381e1aa836d170133c666b8ceb191233c42498c0e8d631ac42e04dff80ae05a42064df38b0e10326f3c36f2671377e4cf81ab19f91e5e17287969bab3fdc13b900a927f00bc49f4dc383ca11ba6dbc845118935062f7826c975b35045d68ba106c62ef26d3c04b009243626d2d17d201a09e48834da39b4640825b0c3a506862d82506c26b141a1582281c00d0a060872244c9b12cf612226c8cd91238d368e22b921e9b2346a48478045227d362e65e8d0d2c82335a6bfd1a91f4a105c8e14d799af209ec13a910e9af345c413c91049adf28e40e3827913c135a61708b309acb3d9c13c8f949abf28e44f0827b0041356e62592cd18bd063628b818c9aa733fc9668cca9a9b05a435b43599a820d625d6c35506de2eb26a3ce3319520d8c6714d4186da0de41b08cb29a7313fc2634d17ab86093a67eccfd19ae0d8c6534cfd86de0d5465e4c9199222d2c5908315166932d61b3837306ea2ef264ecd351a5233149d68c2e982333f46088cff19964cd465a4c91a9ae0c4c18f8c9098f7567459348f3849223ca638cccb00d633fa630d4b512e257dc59b497192e252c25f3c22914e928b61878ca0931b0c5c18e8c3a8deb263437a831d1d391bd65f38b06840f081c10a818a887f10fc2f9434f869e1bd45164c5597762e0c1888b9497b71d1c5ed4c17a2fa3e5420991849417282c2b04bf58d820a2a5f6c5e709392f9e1888af89653) (ReplayFast.packedGroup 6 0x298cc62112154c563ed87e89c5317347144a0fab465964507531399da2f3c6148621264d28be6988ca1185e124c69447bb8f7628ba987c7bb261e08a455e50e38442438a89dd1ab22760b54843530f8f7628bc59f52a384524a8a87ec72521fa3402784d0b923f643dc784812c9f533ebc7d484571e714c3608f8e88945f08c451752c986de4e824bbd2c912ed4c0e547806b153125ae0538bd88bcb17944b58656a5ff1c8c1024ed79dae0e4a96cd613167132fe37186e1197d1c1e3ac8706a5a74b6462952a198964d9462f4c81a5a626ea481c9032b112b9e950908692ff32044bf49518eb625424d9c31d15cd1ac631781328c5b18b435842698ebe5a32070c0e104d11ba61bf86e885fb0e7417e425185aa0942484c5591211244e1e0891289131d14244494993662522405c2d51015283e30796550ee6283a97cc61b0c3a1f6a15bc5ed056d4b9e4588674a2a345448e4452f8572286418588850a5d320618f8c8093cf279c60652ab8c3e308a8fcc72b17514446860856a9e570af49554cb3a03645cc13a911096b7029c5c649cf86e62d6c1ad8ba08af317b4184414b86ce0d6c1ba8cb28277052c09d802885870b1479582c287ff0dcc1b38bb8840b11e4062413da81647e2062c9cf2b96184c97389cf254a081410082990af2030406284e9029e04f42d396312b2e179c65e86130ede0e8c4a283ff25f20f9c9d149e593ca469a7f9c0af015629d24d1cbc906da33822bcc0c5029a273a15bc3450611039e5ca80af18fd03162d386110bce184cacb80c525ce4a9410289a2818b039c4e78249298a184c2d380c529ea0bcc4a292e7074651743b792a5018208047f982b707fd039e2d386110bce184cacb80e7254a081465e40e7939e0bcc2bc82490b4e18442f39597048212ac07392ff023603a414f52ff87520a7a073c0e719794be638a8ff2939f54444e752f78a4206427f9c423095612641fe8ff2a5d7238c0f99368939f184c973876f074653144a289cea5d3107c0eb50c1845a430208ec2c50586047494e49cf8b4e093ca79861129ea006432b89cf0d6e55ec28985050845273e95282010406273a973c5a729ea12ac810829e9c172d6c7058c40a5cb1da41b44e6381562992048c0950122398a96dc6c1064d26064c08bdd138a314a96cc231151d4b5e11895828af703342bd43ff87fe108a897c9bb20db41b48974dff954a02a48e44cad9bfe064a038cba1176e2ecc0388bb498ef31dc0cd8199062a32b296ac8fd03254b4e5c1831f15c94b4608d82c08433081410c49a3934612ba95ac41b256a12aa4d1c41b13451b3608f86cc9e133c243d849c180fa2702964c3a505813dee2088f7aa5871ee4096528d8d3a4a322b6c56d00dd4b0628f84228de7082c37952bf8e6258aa95ecadd257a2a6234cc69914bd4af656f8aa32b3a2aba95cc7630d8d126e24d91aaa56f31249b28c5a997b5b8c2554c439bd2539a0f3c20d040a079a1aecc4306ba57f45e2435d86ee0d7465e52b581ce1272450c6211141256e4ad962a81cf038c07346338cae18cc18452ad8236157a4c0c06b255a2f92358c4010d61126ea7c902887ff12ac1ff849b092a2602330c661287d4abe03980d29e1f56ecaab43539e1e0dac1a98cc6a55b1884b0e52ab85762572951c3a12d8d4a867e8845521114a4623c84aea487490c4fd40958bce025293dc143255549ce22a8459240547e64dd8b15063e31328e9c79b00dd3ede16d86bb9f6e47e48e9841523d50d162f783450d76157a379c6f30a7914c62918531032149a64be8d0aa4cb050c48f4219841a086470f526388a640f292fc0a718a9493e9278c5aa4a72e94b228bb0a4a336ccab8524f9a160c6c6695249979e4dac5cd4f6d8a72007400f8f6ca46b2e5c18a8bc2a46740f422990309daf154c2648bbe9c1b3b5c70652319596029c5e3522fa45e33e41bc8bb8a45f0dbc1b68bd6a44f0bb41cb4b93862a2e4a848c98b1376314c18a8c3aa0db424416d82cf20d9424684882cd228146c67d284132361487e01b80311e99340606287248567003410e82b301c600a24c5c98b061a0c6c6504c8b9916332c18a8d00986f28649a9484990924aaa504ca09186d3a166708e85189530de61b89baa43b04dc14b4c37986e0c546245217817202d44244f739e8a09e47b951dd830e02249f74bbf966236cc9b749dd93ba2efa502ca0523ba2ba2502c36d14093b063608599127d06de20581b7148125ae2808ff2836f00740db440792d628d20fcc52f0865035e20284070b0e3b02013c1f9004e035a81bc6a9206d46ce8d980208e271c4c0cf521588f6079a4edc9db156947de033823125f250e264ccce319320c4c5a9494f929e337a8f8cce300d6348a8f7ccd7169a0c4c6494e739ce633e28f1ccf906aa331a8eec36f15e91bf61a286fca3af3cb413d8f56a367071c13b89e0969754ac13d89d4962346cc5888b4b137519f633e84f29cd739ac79a51d1a42e334a8e6c78f23a9472e05391c98d922e545748317177546ceab08cd4a35b0b54898519f8a86445a70bc307060a286410985e71c2d460e1098e16a2a30de41b689c88123024410e5127a2a2460c8938b3ea3070c7418c8cf6a2eb32a496696169953301412d8ca89ad335a41cb4a3f9c964b347308a3ea2b74ef49979452a22754142a949d393a6))) (q (ReplayFast.packedGroup 6 0xda63a087490e490d664a294c513a10d3e39786c486531d4420542a59cba3ea2139c0491f0d08ee17b8272842b188410a4225a3da3f2420991fa842b089ca8c42079a1e335c18a8c92838f217c21c41b39a1a4b3466b4147a29247b48f490e7056245f2038c0af00e1046e08d8bc081330264010411ba59a2eba06ec36d06aa2e4a049c09302360d0c50b4099838e09d451c405f81fe02640a181910132050c11d818b0a9a14842538485123e0be426484dd0a9e0594103896f03be148c2a1818d037238a40ba829d05361dcc0a382cb28860b8429c805f01ba35bc88b95bf093903766818cbb1e121b04b1c897c80bf009c02f8fbb1bb603720a3c77306a2062c0b1820712de4ac40ef817507220cac0a385ed0682285400b8e1f049e165402f8a092122286c35d89e114724b34019926f08963a120a3c39106560d449588175028e17ac6e582151c861d1c2e0834f0b2a477c02fc0271a0645f4841805f2321051e0ba88fd0056051c5049091259a3a14510828b24de480c0d98d6f093208520d9d15f1d7240120a3d54718e247c4301952a82731cfc3a390be825b376c06e91eb0b3a47a206ec5970b3247b206dc36706e62eba04cc0ff0132084c06d80dd11124b2a04cc099025a06440a49510825b02640c884eb013206440a4823b1c5204b42518191277215fc656412d81320a6c14e8191029204e411d928312d21bbc3e08e29025a1b649dc8a8b0afe102c0a38fab286d051eaf48a091af104b604c86d9013206440a4829b04764a0c4b48139036a04b4953819102920a7409c823b03261bbc714817501da154c22884a11c4e244465a93b9234a00842ca926714123e1a096d37b0b0650d204cc4df25960264290812d094e5314a7685a70c22565c5f6412d88f2026614e82a502924b2c103823b0a4204e414d8099025a129c26e81650292455c1248147036623f20a3c4450aa504b604c829b054a05249658153040e08ec0a389690a42145c09c8e290942140c29f812d133e28e413d89e0825b0084112409985360a940a492cb02ca081c165823b028e25a42918521027238a40ba86ff0d2613242a59157094e01d424280991b660d641b48329025a322a194c493025b2884145812d0d823bf413d9263143d04b633a88c911961edc40e812d06da0ca2249c9a3092609ec50f83bf0aca3d047ee9043163a3fba2b2c6c1082e3d12249c5cd1df90da6aa38b4b18e10d666d18d53234626a41ac8d7f21fe487c6ed83db1076210491c88b1274a589c8dc4359a2e6459494f91688133129c04c929d092a0d64a1b8bab24a6009c35d8a3913c21b0422c8e0a86b3254c01086051aa50a9626f84dd047604e428b85210a46051c4b482a5040e4b2c0b1836909421dcc14d8e2902ea159412780170bda124c31483592366340c4a94629836a154a249cdcb1c3e124c37d85528acb15fc2c194ed0aa6427c0da8a8b1b210da63b9829b122232d41b4906d1dc64a021b4d09f2a7a25da152c4df053608ec0a389690a46148409c8e292596152c2538369049e005c2f6929d0926125415244939af226244e78da286d3081c965823b028e25a42918521027238a42bf858329da427c9538629054b15048d99437054a0084504414789be4ac209cc23b053a0a6c09c81492b5a077c96585170a46051c1b484690bce58c21b4c2070b4e092450788fd07064e8a0a3c13902924b2cad6896f2b960a6c14e82e1028e0da42538ed71b6633741c1849d04da161ca764369853604e417082ef02924b2c0a995ad0a46145c4b782070476077cae5829d236e0d4471481750942152c28183930a7e0cac1128a1b14721aec4878033259a49bc24995de844b08949668c7d19e233346018cd1175e0e7c4fe422599a6341460a8bc11a1208946864147847604e40a492cb02ca23cc12495cb2b5a148c28b81df05360a7471488fd1b96051c25384450aa60d441c182a51ade354c65d876112fa15949668891175e1fbc98d42a5804e354c65d876106d24b346019319175d051e09c81492596092423388fc82730a741cb8723053a0e3c1d28397053646dc1a88e2904760a940a381392772549c446857f0b0625a443b89ab058a17146d9865f094632b232fc54b0db22904323918e854b46dc1a88e2904760644965896f03be14842918e57094e197c6d985ed002e093c2bf94ed231e2884aa382a524061e7c145520385b653028c7c989004e354a2f6cdb304de17b42c394ed0939197e1c783a5072e0d442e2909f0b12197c2a094ed0e3a17ac8c7954723bf35bc504518f9ade354a8bdd17b2336463c840810b12a946de95884df25050a9615292331d7349cc22b91d88c6714143194df384d609b4340c01d1be518a62a584a71d721d043a486290d021c92889cc5306da2e32852c297204257926d1cda3236d428e2d090a49dfb412c90591e924264a7c9014e0ba132477c77e91ea854b0a94939904a9b2346cc6818d9122260d724e7c9cf1c1538a664d85212145326e2398bea945f0dbc1b68bd8921f243c7144a1586722854abb422581b20892487c90f145e173418a93132cce326a714c90f265e28ba488c29d0536383448892cd1c52316a249c5cd19d2321c677849318194cbe71193238b9a01ca990c5a50c22565ca6296990bce0054a0f43699782334c1b48d089c5338a44dd47cf8f9e) (q (ReplayFast.packedGroup 6 0x4182373c5a70ade427422884550c22179c85646d785ee0812307c78f2109174601d945f1ede11f42d394f52b2e517464645bb811a00ec3bd456f89b642ca288cc9313b91006200850880ab408402a90a488630234218416f82de0c12277cb0516ca1cac59744c7998a0c5c63c43df98f62634516435981ea09ce3d3817e847f15bca73419d8dce0aac0ce420f806e04c493e91d48297052c1078c5706aa311a107c36306de31020e6c523271906c60e686d6835f082c1078a0a827b1dbc11f40e785e644ba04ac273219901c62a58ff501ce1c8c38d854f0a9615042fa805f081e01c41d2929d041608340d78095036257bc014802b07be4b0421184a301fe144c2d39597207e0d646f1823f2bb6131c487813d1301131e02f95db01da131c89383ff0eaa13bc8b4845522c9131e02f95db0ad2226c41b940b138a256c7498c0680e30a74038440d8a26108a038c0e70a96169cacb86110bce5804307854f0a8217d402f840f2bb60a6c586810101f603fc488805f2bb6565c30885e72c02174439185f50dfe03b44e5840d098e459c8058f87220a1444016806b0d2a32a427880711961131e2dd82f5285239bc26387b70fd23e9c7cf8f5f0d82166432582430b6a4c523f4cda72d261e4c3cc879d101a22c445794e721c21b043f547b7a03e26647f4902913f620343f445bb940e472463092cd015e2664658440d8e463a8c8d78fa321ba409402585bb2d261e4c88c880d0f2a505c27882f506b1053e08594aa81cf15042a5854f0e461c6c11f840d2a220a6c0a784df0db213a4090805f0bea03b420785a705ce3fd425180ff0692385caed80e7140e472463087672c5602bc4718c771849039eaed84ef0a2201ac0738d908a2356843db8caa81cf01ac97980e689df3cd480b8fe7201a0124288440d8a96153c391871b083e1c542a086d9047e017c30794c5053613bca79840d074e0e947108b191756397a277d4c505e6106c2778d99081908fe11f83ba881b128c206460f8c1e152c4a24b0d8d0e28aa453c593110a03823cdc7211de11df63b892008eef008c00b826512b117a646282db25ce2102271d18317b60c2a254c2cb1619112e16d895483130624225448390fe07fc08784f889031ab4778444b80be4772102cf85040a1204a79914b0896402401d911f22c6382c2298dc322a9112e8b08f8522721204a79914b040a432c88d845905f2458a102c20508961dc41dd8201090244e48a08f8529e6452c14c91611362432c1a5911b151611448818f1104ea4022225c481227208147c294f322960a748b090cb2236114425780c522c6112c22990090eee4552102d161227212047c294f32296105c0188483050e0a6c86580490b6a446ca7887e3101a1e6c453806f252605d435c8b11040a18148b14483890253cc8a591391f0a00c48b090cb082e01242da829f01da017c03687930f3a203445794e725260bd4a644481a2c244e47c2848122c6120c804844b2196446c6f7914a890703fc2f4848305e60e1c14f907722721df47c2802f02f6432c0249139050e40848b084e329e212a43f1840f23a51df689c8f85219628cc8b084e388a2138a2f4cf850182114489c91612196138e23b911b2295120e0a692b322060bb4240916304ee4502240c48305e617a4804877d1a8a452c24084e29a8b3e142f4900909060bcc3be8d451c17432c89c911b22c13516228951e8efb17a407f9008890717a480484830ef917a62f4910304ea0be48a045e98b4e35142f4854b2c6137f67e191e7082e483a6edd06d1b9741acaf09084997b32f42574d91992e2cda501c0f514064c3a4c2c73f1309354e2808e1e9a073c2c14f44c18b9a2872248d45d053d10be085802f0b66446443892f90fb653bc260842f2a821242678c2132129309630f8621184932b669d93f717a932ae66f80af1771324e94c8612991b03fc14f94e312b11f9e1e287e698db4cdc13f4bed89a2108a5d3d3230b092e4e213932c968f119c0eb4b1d9c1a4b322fdc75d163a17ea590c89503ee4caa58ec1f7283128be115869d063e37f2483c0cd0c42241a50ec31f255d285e11480670eca0c7cb43933a8cb30c1c32d85928af319642bc4a159d5a393240dc81b0645203e98f880e941f283c66f822b169d283e1198e6093fb128460249d199be2d3c18c8c5e93570c4c18c8c388f531ea407949a381fe53724c4c2d51e35260e316852692fb11f42574977873e0e6c63e49698c0a54a24a9c603138924de86f903b2351247e7d391ab082e471215bc2b70c1922b603688ad29491f063e08b170456314a488c62928165682445c7351115243e62f8c53171a4b9463648fd8c42591a3aac05f01da2f1c66f8b4f143a306c1d681270ed218844188835105a3b1c3aa87bd0f9a496c0fb815702aa4e5c147806d2da61e4a446ccd306da2f0240eca2f19f60de45dd47c1845a08cc58747b7acba591c3108c228df7077437d85608dfb187c49b46fb83ba107235bcd15277a306a32fc6050c06349232ec60500be3ee2319cd29277a30ba314c629174e0d545d9462986c20db4655440d89de108c319840c88ff11fc37e83088bdb0f04025955c8bd73fc42da904a8b2b3c84a73440d930610322b2cc8d168e058459045398b6a095a282c5050b7e197435b44eb86d243f2249d35b0b9d111613a827b1c89) (ReplayFast.packedGroup 6 0xe601c8d528af300e42bc46fb80721bea15bc039056d0ca601c8328812700e4049447f807211fa5f0c03925a1179601c85e4941b00e45064091807202425cec03925591c4e01c8712972f00e47b641b7807206da159c03905650d1601c8344970b00e48ab42c780720b1a4c6c0391319075601c81d483a300e40e8471980721c62591c0391c3d140e01c85028e3b00e438e4a4180722902522c0391489030e01c80c2801b00e4006475180721d420cfc039033d1d0e01c87428caf00e432b45638072158a2b0c0390ac1157e01c855e811300e404445558072155243bc03910ed045e01c8116861300e4184421d80720872589c19b1c052c2e18a8b9695cf0a84333812105e526ae17683ba91470b3410248a1814e2e8a1a4c229271d047608e8348908f0b4410282dd20de0b4e7a4841720e50b4616882d30add208e1168221178d1f7ea8c85cd11151e6e14c8b008ea70a645f046918d061a442c9474596260c3459147119356393a381c52127191c063368c7e8daf4bf438440d7892a035a33cd5d317b917de84587011e9a1b5c84685f7211e1c0c7e884590cf11c0e2fb908f0e06423482b878f20f11c0e9678b9c8e03136c84346d7882e42322fbcf4d0bee17447e845f7a11a17dc84385a70136311c5738679a0f2446c82b45f788ea309484545e181b631241b68b8486030c048968275209d0d3e1a787088b2b1454284448b8742228211fc5b5047d1116360856e875316b402843a780fa17549f843a59d763862034c64d00d1094632693f080d31784128403980d2136c01c43a3878601f4245439992fe4b645ab42a78d3e4ae2034c069054e36021abc59b285d0a9e03483a91ac6536c02f87011a9e0a9c1ab82ef05c236343c48d5c854f0e941d3875307462c643cd839080d30ea41538357074e0e8c018804929b603b402f85f7013601a42cd8417088a01b497086b90f261e74406884529ce165458c83991d951656170867880d3536c02f80ed06ae39fc2ca87011bea01a436b879d1caa2114a7288c51e451c061d383a305da549c3a28b188daf0d5c17b83a702f60b344908b0b05de3c8a2fbc3a929b60a9c2fb86d701fe36e236bc05f01da0d5c0248031074e0e8c20b844500da1ae43c9879d101a2114a738679163203fc6cf467986ae0bbc17686790dae3a1a33cc9050d82374a2cac09b05f241c2249cb1900be509a1d4c3a92952124c6b38d5904ea38246a44493854e0ea4a5494db01da0d5c02496dd1d46390413a8e091b71111602480310b3616d420b849287531c0ca6d80ed054e0d5c22285f70752361c33c80310092105c2ca43a98b360d5c1d283a9144235246b394a104ee3562222c59b06ae111413d8a211acd11161d283a91d4a1c0422294bb1dd51c0e78e8ea329b603fc13d8db88e030d5c6c3911b1d0519e61ab8e691cb1174e0848128876b1da41da45b189560f742564337878a042c903430184ee09ec7fe40458b3a19340178c79120a57cc3818701008a20ea128c3c3010a4fc20ddce9f0f6e3a5203bc037077e193408484590cf223544aa820f0e061c0441d8841044206ec93588b1108e2624a498159171e1a7c4118827104220440ff88a3060201dc2e9825080ff00dc63c40478a6e445a022c7df008a088493589890332211c3268109048e00dc1df8cf1066e175c3ed8047191a16c43884047808e01fc3ba4cf18d3e0e7c411882111a6228c31a9548995301ac5d7457b87f221143ce883b101a105c2da804929e2539c1e9947b0af601b2649c033005e00dc79c4c8d8fa22364aa44c7b8ece4da202cc05911f531e6851858a98ef169c623c5e708d21842456c415009622b233cc59d0cf24b7446a4c4188ca30962108bea973b10c48444b29908618141fc4a218092105c30292e08df7079c37d4a0baa9e1fea4ccd547054a05ec51047dd84b254123d8d5bf13311c9e0cb929c8aef096c8944115a516545408a8d6a8523188414844a98a9633021a7c727069d10b6038861285cb0b94740442781161f72097c12f1416114c22b90311ee2469c2288427146609dc88e442788a6115c07f903087ef0bb4945412f89b63efc2748a0b09b642bc2d68457145a014420d81fb23e6139c26881fb00a2103c904804b005e0f0c08584a9241e04bc88c88710fca10b421387750aee0fda097c10b005e1ec4097817b232528b626d9044941728b481e85f514163ae2516c0ff260a47fc51684dd240928b650591d903ca46d40dc90a1215200dc2cf82dd0e0a020426491fc9417136c8ff41af841a06ba038c71f00e106267048188868b1cf41a247b788ce1eda501c74f19e1038e071967493f71eec987432f844e438a070c62b01c108ce11995db00be4b5a17ec32f05f9272e6a0925093330e8c594498d894a3f8a484c75d121126061b18e32868b1d241a2490fa48613ca44cc35b26b1143e820850e8fd72c84a2247e98396152c7fa476ba81631323b2c68b1455086e0838dbf04351d563aa87630eca334a3aacd0b0ed63352307c2312702280a2b7c56f213a183c85c875508b2114c7f0843121591ede20f87a7892a129a218c03b01fe10c23aad0610ade427430790b91eb242dc024859f07f2105c2da883b25c20fa4455880d0c6e08a45ce94e68dcf104ca7e8de91131183e30785d11fc1183e85b86e70ade42747ac83f90c1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d21fac3f5007607f21fac3f3008e07f426f8ddd03763b0c0fd855909923ad43f2887510e221644618aed1d1a109c71a96af08de3aba1f9c3f509be0fd40fe804709aa0fcc3db84371aa2104c6f04437886e10442098d82886f1edc0dd81fb0ab23b6426187e510e2230c01d8aed1b863a421f9c04707ea135428583f31ae6105c77343f3886e0fca285c4d50376362420b8f1e89ab06ec0fd855b0aae10dc98484d50986107c3db8cff1a0e20fc27f84531e0113560fd8437261213542648dea89ab241441d84c92232132e6a68d768987132476743f583fa011c0fd8d7d0062130c6f883f509964c244828ef5107614dc88c92611a9a125476944c39afa00c426184cb882e3c32261c1fb26125aa221bc031006e35421fac1bb1e2637c4772803707e507f60088da903fa36546da80110376370401b81fb07e636b43db8dab099236c498484131a950fce50588552a8507f600884df1b69011e00881bb03f6114423d84671b8236a46d68a0b10b648e43e2883b118a3654b5396aa802307ec396855b0aae07f42ce8011006a1164b5291d50b1620ec88c80471dbe119c77a87b71a323b3c77f859507ea10dc1f98c951a421e345a7404783f607f400884590ab2155c265859d0b165ac2008c0470022326a1fac5170a15011e1fa81fb00223abc0238eb52d4e21cc1908467094e125475483fb87e6384a023c3f51d5e07f4233804704f238d21fac1fb03fa15749d2885b0022326c3e296a71d6a0fd422b85590ab6155cb5c8d1887eb07f42ac85570a9614fc3018d3687e715742ad83fa83fb06ec78981fd09b63b0a0fec1bb1e2606ec0fe8ed903f616842c587b71dd907f60dd8f1f006a10dc0fd4011837607ec2ad81fd0022108420f8ea9025a3af426a8d6c802306ec78981fd081e07ec2ae855b00220fcc75b8ed51b06012c1fa884d0f8a5a9c2688efa87e7106c75e401183f607f42ce855b1d6e106c7698d7d002239e20fec4c30b4a07f420781fb006a06ec1f984371db10fce2d08803006a11646b3883b22320fcc76685590aae132e29b84671a39130e0fe81bb0996130c22c8f1e899715742ac8557093e14fc69344c38ab6155c35f84a30996130c68c46bf8aba15642ad96b51a2116960fe840f083e07ec2d08803037615742ac8f131dca116424a853708ce344a0fec40f03f600d498481bb1e02359c41d911903fa3b3c20f8ef483fb103c1f98efa837707ec0fe81bb0b4a1afc3c585a10ab636846da841f1b7636ac0088d4a8f1711e43c5884b8bce169c308478b83f6169435f85a10376103c40184790c261c8c6978e948b4b06ec21085a503761e2c6238ee48f17106c2078ed30aba156c3c583f307ea012c6c1478b88ea212c42c96af1fea38f235fceb7037607ec2ad841f1d7a3aa46b6859909ab004473241bb88d21afc26a81bb09be377235fc78b03f616842c584d5037607f426f8d9489ab169c23c878b037611a40fe81fb12fa135435f8eb52d4e21d442c96af29ea38d235fc1fb03fa1e2c35f8db492fb377435f8d94907f156c2ab93092d5a341a3c5cc770376379426f8c771dc906ee2348c7703fa07ec3c5883f006625f475784371d9a11e417c81bb1a5f09d47fa8e3692fb07ec0fe8c7708d21e2c2cc883f0b1611e44be885b2d5e3fd471a497d907e1e2c2cc858b0ab21f143f28eb509923ada41fcdad107e216cb5787e91b3920fe2ac87c50fca36c42648db48f1736ec7738ebd0d7f16842c5c45521d65a7a130c5a10b160984925448d894233a221bc411086d11f692383f288d311d45f541fd81fe026c2fa81ef9ede517c39c855903de07f439685570a92496456d41fb83f63ca4246846912fa3712234c4691dde07ec63b8f2888d311a4246847d17d63b2223ecd8f08aa1afa234cd8f03f63ca4228847d08ea11a46e28ec91dde1afeb4f923910760fe4792448d83f63ca42ab85d11b8a1234251849f0c26132c2a4923103f63ca4246849f0946184c2d38c471dde17446e284551d92357497f44cb8e7215640f781fd0e5a155c68e862715b512360fd8f290ba237142ae85590aae349c23c8d150c2602bc2a48bca83f707ec265848d0a7e34ba246c1fb091a3bbc2188dc51c0a09e472444cb83f612347778495099615742ab8d04891b132c35f8ec90b3e200c2298a0b1b8a216441f848d01fe07842b746bf8d7e07ea265c40f1e4a132c1d48ec9082e363a265cf250aba37146c784171e323b2462084cb1dde3c1c26f93a50f1615ba0fdcedd03f63c942088ec909b63c626c0c0351acd07ee0fd8d8e9ad7167c1ec41fb8aba156c02583f5109621646b58dc503f6282c2188eee83f735ac6e28ec90b5a07ec78c4d6b8aba156c02583f5223220ec4258859005a4e947778d671d92310478c4d678b3e4aa26a6c55d0ab6012c20983f49417114cb5047b19416231a2b0c26d0f6215842c3858d02ce35326b1c195259a25a26aec4db142522ee09788ba92fb03fc4be4d59845e59a26a9cf3f0b21060e0338229112622543de8617030607dc1a44d4f8452029c0cc836101e605ec0e04d4984b209f2443c22d02b61a743b085690f5e4e24449888f0096234c432815b0d3a08b43d78d3f0ec2512c443894b2712192c2e3802f085e52fa3a5d4ef00961d2a6a2d1cb15493236646829e99e3066419a4c8d8c5e0a5a63cc1270bed) (ReplayFast.packedGroup 6 0x21bc02190150802078404182f900a304143ba4043a47201f49d280511bed000e021800329e6405413d916d0f3e0b84853919688af07641e185970b6a012412186dd0fae210c1fc9179000653cc80a802d00fa09ec3c0916d2a1a0b8417c81092265076622b901508a6000c8bc40518c8a012c1e0911924721dd425b949d2d2a040c8c684f11249001623282df1b66121471240038dba11dc0288005000646040f08a3300960be4885802f048a00f406094f300ea06e4165833709a24632001c0ff202a464c7c8840f01da16548ca8597000645e4ac994f721a1000e8c98595232a165c7c8802d081e39d402f80ed083646041e0804b0b661d2c456869500da187c31b869d0f260a7440694f321a2090c12b94f102c203640ec95db08221ffc46b8003051e48f43248d3c83b30b2c2ca9195094a3e4420780ed0372153c0a6819505f2221c2b641cf839e076410e45b98582198416245a98ab2472498c8a068b4b15644e28a068b474aacb2345958b2a10b623c842c8b2b11e432886d90ae5162e019802f1e6d15ce30986510e4603122b8cbdb060d02ce059808b010e32321accd750ae6256217fc80d24d6375ca0b42f985f215c483d42f986b23f3c17f908308f23fd417c906504ea41e21acc2ff0ba2420a17fcfd51e96420420b8d6b108a1e7441d880d06b23d2c8408459006a167c1df8dd1082e0fe441d8845101a1e742c580f101de415412185b50092539ca7888ab00de056434f82870b2a09646d9927920fa1fec3ff807d102207f43ba810d05fd165604d8fb2838720040e1458ba9ee41522bdc57f0b0e30da2b8c4db20fd0d668409055009253c4a73806d00de08a4066815906b1157659989af06ab0dbc1aa831f1991156e47b875d0dad15664f394df1b8d14de0cc825b12790886110831d2ad914262848bb10a6e01ac5e345378a6e14245d845378a6e0c5418d8b99170e2f1c1d592cd06a227cc92945378a122ec429b8aeb178e15645cc831301a620d444b88230ad1142614e8a6f0a122f1a2acc53715d6208c2ac8bc70ece0a7414c8a6f27922dca2acc53715d62f1c5d8806b259a0c641a8925313e62e1a29bcbc92cf22f1c2ac85371761156602f84af173215645e3805f0fa629ba2acd5cb061a2e1a2abc6030a77145c1b787312c8d14de02f8a6f0a134f2c28445178c064b22286c5132c990d3e3ad850d11a60d3c36288e70e6a4902286c75b116e239431d450b9bf60dd493a8ef68a130a645b944ed937a225445c85cd1e791396187894a89b31cf41dc834a89af08f49ec44d587ca075a269c4af168e12b2265c60318b9130e3d48e52897b153c6ea44bb8e8e1aac19444b18216478224bc74f26a5122e5798ae906362b92241cca71132334223ec499080911be02f8490886f2f7c62d93cb1521000e001848a884f000c2bd40458006011203bc00300ed104600184828803000c95142fd80060bf21fdc00318d50fce00187d0820b000c08243658006523a190c003283507fe00187d483fb000c0ff41fb80061e120f7c0030e75070e00188a48377000c44f40d784f244fa023c42b03e639c2008c50101ad000e0dd84010386000c7868e791c3a10c42e884170f1e3b949678f128007070c0018d7d1ae2107c4d1400588360142001c047000600140088ef509b237c2023c047000607ea023c0471d6e000e00884cd0006011c0028eb508223bea001c005008e07f475a83211dbe07bc2cf84530006132a0f7c1c301fe026c0f78f00864310c40e141fd899a0042023c01109c2004400284d71de900160e18011096200142d4804709da01446f8840f07e635f2023c00509c20042002c00500223adc02384e51bb9011e002969d10e60c841fd4005800a20ec88c88711a9a5a740fe4005802215642ad80472d3a12f425d80050ae20f642098d7d09ca3542023c8730642353402381fd9afa35340fe8d50808f21cc1908d4d008e360a0fdc0471e19070e2ac855706ca070c5e9855d1a4e07ec21384a1014e2b6a213c42706ca070c2ec8010884f109c1b2c53f038607ec2ae8557086e34541b284a32461100626e801086cb155c21b855b1a32100400886670e721ccc3968cff08de1374269936f10ae330464a85411a460d9438588df11ce207c45c8cf10546317c346961f1a4111be2ab843719fe157468a855b1a32004439c872d0a6e14ec24b84951dfe32542378d21095e1734b0f805f116e2d3c469954888df067c2844437880202bc0fd4401838606ec0fd80110e7215742ad8557178e2f3c5e58459086e29d402f84a315e22f0426984dd27d62e6c2dc8bd50d1616542868401092a1bca21bc1fb0aae070c0558bc68387153400884370e3e168c0dd81fb0ab2155c2a18d1d08aa13740e18ee4886f150c213c1bb03f600442ac85571a3a116426e8f12837706ec00884dd1d6d0fd617794f287e70fcc42696a31de907f6272801083f7004426e8db48377139c0084047882211f468d401180220fd402381bb09a236c20ddc1fb0ab200441fa81fd1b2a1f9443a88590376011c2138bea837700440dd83f51b82011c22884652d4236b2213c01107ea011c2108db487eb011c26d804709a235f4786804703f615642ad8ef50c963804769841b07510fce2ae855b2d3507f6274804787e63adc0dd83f31d8607f402383f503ca3a3407f82771466)) (q (ReplayFast.packedGroup 6 0x9b672787110e89097e5798319177509762bf85871fc909465478c5118ae3da46294213a4b6207c29b410d8d5a2402042c4470d02112203fc109041d01a68d6917e808b011403f81ca80a311d42348c250b290116028804500d24032022c0511e6a084c02890190b3e0efc7fb85d7048a00c420b80451f6a549c71c90bb0b6a0124510826d04c20944a788fff04ba193417d87db27e21e4c086840100dd011610984170062014480c859f077e3fdc1228d7904be011471c879f003242ec02480851ffe042413094f104ba1dd441d860507ad09b6a73826196521f8a042c7212b9e488c35c82f5047d01160288213082e097c7fb90191af20d44482883b008a3ffc04290ba808b0b54022425fa03235e41a882cb05de0b8471c80451ffd084e80b80519af2014471c83f505de1e7ca938da5003200ac17c90bb1fae3594109910d04f24662109c3bf0092105c062880d29ce0bd4911821304f25b4c0849136818b1e4c0624213882e012412183bf221e43e45108d670212027c98e405180a23694034c069184a0012028c21300a23e548cc825f1f6a2f4417a80832175097e028910f00f609141e7952b23323e5401a83bf120a20ec422883d101a1e7440390bb20760124a73832705121dd4b4980f102090146109845904f23d9c88683f91076203412882f908b20fe441e88071076203420b85a1006a0efc85d824314420124a73832701e2027c077805084a32f4417a94e72175084e2d083bf0426116413c8f6721f2091c326910d07f220ec85d85b50bf21f6a109d1370c9a443c1228f950b4200d41e783bf233254ac85d903b009216d412f87d90fb61e74062c83b2d2602ac1eb4085901a16d4a7387e705ea22a480940699af253cc1fa846505c20bb485d8e3905f2090c03490191e6a405c8088ff71ffe59242ce802f07860214084825080d3090c019806904f244347b390f92212042432683c3018901a61218f952332443c89b918b0b3204240344183830626f20edcdff12e10766935880d05ee355c00585388083268c942804083270524a7940df807e0642020c0df047a01041dd413d895a04f42574041847a064c0b28299032248dc92a92830e82017c0208e270816161c0f0803f17a223fc26c84af04da4d02020d0930322017c7d58041095a12bc47f813d8882127206fc00501be064491b952717a2470489e91bd0562436a07ecd0f1a163a845e140dfab5a08f42e5835d0532037c0c9823d07761d0439e805f0416084c1a68db30969037e92a823d07761cf439f93531c22082c0b1834b2a962902062c02d0b2e0e9a061c4ff2a26562c6aa8405088628f204cc6c104c1020e62188cc810307fc3fe828e80e3152c03f8723027a01c406180c50536169c04c871f0e361c542b1808304920204b3d805f09be0bcc15085410a9e18442f38697298a17d4253960714060f94205801f02020acc0cb95db01be253c07e862103b2321459f8cab19da05649b5887b11021fbc40a83f305020a2418141d981f2591c45b836d10fa492207ecb7918164b9461640df8ad22714449887d01be1ebc9b5815b15f1037e5818bf106263022040c54f01010266062856300e2030c02f80de810718442f384db0fd2017c88f93d7002a03f404186b516220ca404c40fd80be2c6425d9601094d037e04186b50a4d03162d3959681871c7c36c80c30bce01c438d86570c12178c2c6858700be01fc2a78723027a1c5438f80810d6a129cb0380df1406102c990801f060a0404a8a81db1645030e2d3962881030a6c02f95db0bea169203fc54b000a153c391871f00fe2c3403880c480ff076404087230e3e1bfc26d84a72522150426f84c905f2169c03f959701fa11c401d85631406030a03fd01b2016403480982dd0c9601fa0ecc4b70e461c7c040871b078259ec2a781d9128a129c2d395970c2250a42f385e52c0112de391871f01021c6c1e0967b0a9e01c40ec43c18a9e0f0222bc58f18c90f061e0871f09021ae44a280810e461c5437f8b0d09b6137c4ee82f90fd204f422b82cb096e06fc6548bc0896f45cc96f916488af17841618ddb256d0f0604087230e3e153c0ec805f00e2149a0ecc0c513b906de7318508823b08cc0278bb88103103c23c84a7128a001404085a711b502062b18479081e12bc02f80810a4e136c28080268103103c38d871f0db23bc4240967b0c161a9c354854109be153c26d84c905f2009c25387e9095e125425d801f2b9227540808c930d721c8c38f86ff036e04741658cb30cea2324421808122ca09d488340818b42231477080af0102461a041c6130d5a1c64240404385b20b5c2b740059f22000e8c990d1000a000c8ca804322f2165423440438086001400191950ba24054024859b08aa4b84076859508f21442021c00500064654207841708d245e2002d1890dba00146239194800b462400284312029000e2ea8002800b00b48c480430106076441d8d6722f21cdc8c08005248907668c485b522322034a78828703b245e439b9181078253bc69e935e83b30efc69e81d88107462404d85f5010645e4ac983f910762034a788279050e07666d9910a81071344273918d0c96465a021c415082e460439b91788007115c0ec83c30b2e16d40248243000645e4018841707f2575445583e9107603b41148637101a14e4a788159019a) (q (ReplayFast.packedGroup 6 0xf5e02f8b65167e2cbc14d965b16090c269618db6816302c407f804481631fa40dc86b501da03fc14d8db32a8e0c248be9199203254ac8c580350b3602c41eb430985360a74224830906a21a262a68d62861303fc11b8308889303fc11b838d0613053437d4011939a01c43448cdd07921db418484490706040402f86b50a9e58f412588512cf60a6c50683512bb603fc2f984670022147c2a080450e3615a444887ef1ade046c98d8c108e3735bc64747199f324b7c7d34715917a22fc44b88370ad24d0c66947118c0634aa385c603181d1be65b292cd16851bce02f8b4919a63054682942d01a51b7602f86031ce51b5e3018d8a8da72bf45a1872b16591b1e4e2940b180d1b1635f85a3045613ba2d1c8fd0b451afe67c8c0b0e5632ba35ac47309ce2fac20d8421085a03b407f86b50d7e48347e0921123ea411c016859911591afe35a829d17d6108427380050db2017c302894d19c2348463092cd0cbe153c6f18ba48d6b03fc14e8beb0842139c14d80050db210b427f84e90c0a128c02f83271c960c7c514827905f51abe02f8b3f123a2d521b8c0710c2504ae03383708223044409546958c9a07643a6407785aa01da345cc5311fa2f92340cbb9024e314a330cfe721a611648674657820212ba329c40f08a248843d38c168b2b0f0c4e0448b931e02a491a8bae85bb165494842d1a2760b4410282dd20dd097e18c830f1729073e640848b063a097a09dc1cf00ae04ea328c6012db1190e7748b648c831d9c31086410c864ca2324cb4307822ba21efc0ff2a8d0d2e37c834a83a70f7c0e94645811a5ada308c61f0c2118ee067860e8c471884308c7610c81182e26e80048c1303bc0e045e782d248b21b8c23128722c84508428386c6096ca32837105051796601806b18290d5e2da83568bc75684a1b87df175517664e786f11c190dde1bb8c788baf0cbc8608be68b7b1db44eb408f811e025c24e43e187c20c0481445b99ad20e4a2d4d2831481169e18e80048b4b08f496a4413a97234d21f0c30122290c961928f7b1f010c962098417229d0bfe17b82ff1009095e16682f704ae0f84192446b88d612722c7c22b1e1e37e22c6ce93105e1fbc1b6931a8adb4ea4a3445638ac62b2414e8d0d042e335a2b1cd0d25ea226c41b95eb0a5b335c14c93cb183114063b8967a898b406c13d9172896b270c8b6449b839e25b2224c07113090fc602f85a918c10d6e1c089f286a7147c00243478d561a343b886d283cf1aac3b89588836f06dc223844883a728dc4dd41ad896a41b20a0c0bf0d823f140bd90b4817f15bc0bd8fc88123153c05f8259046a050c0ef8c8503a633dc048809b19f206b46578ded253656741b185ef18a605040c892b1242e55c466f909719e506b604880bf0116050c11a81ad18a60e04ad684b712de13745c241ad99f2024405f81d319ee08d40a181df190a1a7c04d8311296e33e41ba825911a21fbc13e40bf828625bc0a1809100be2af405f819103ce32bc0f2854f09ba33e417983630359079eada824b1a0502fe0f38cdf046a050c0ef81d319ee314c05f8a9b0356194c67c816306ea0fc42dc8346817f074c11a814303be424462981e7190a33dc0488caf2b3a0a8c67c8353017e02242a4815319e60d6c71f946111b90d4e01d8090817f017c05f41e78286024405a80b91091074e1a981e70122050c11a805f03a648542574353828635ea0f3c1e501210636a03922b121902460c6854f0a86153467c8cf319be1b8467c8c5301220d4402f8abd0156181c0e68cf7252e49c4473418d898a06320d6c2a10a8615346798cdf11ba02ac3038827078e20ac12c825b0a5a302c8108ce6831b3214048838d19f2050c11a818d19da0d4402f8abd2b96334c2a68cdf0156181c14287f10fea21f43d5886301e64c2c231409182860774048814118a502460f382cb028627e40d681dd046a4b8c2a7854d19be0d4c942852309ba136c73b849b2356024422c91c683cf0b2c11a814325c632bc0f381dd0a9e158c1a98cf70a464f646428501054640022b1c23502864b8c62986b90a9e39dc1a9902909ba408a1f8c6070eb21bfc1cb823502862bfc1f888e511a6077c8488c850d3e1b1a0f5c87f0f5613e40fb81eb01e909d613a827b0c4514de255964d095d144612c90208a170b4416a85f68a0310745f040d785b20b3c87d80d720010a26144830a89ff3b4400244d189b63732158cfe90562400225dc6871371076616781d88023107c00844b782ca062a01cc747007112d60218dca8047005c011447d8b7a11f2217c7210f2d06be10081ae8127083404943c5878a10ba10dd2b5095d01e603c821a88eb2d845ce40398e7e00e2238c7651205024e1008092856b0ad418240fd81fa2b1a234c6210a1511260538a92888f02bc0db4441815602bc53b44059d7e591a200d31128d10fe62cb823e86bb4c9492b857c864f0d745a983f9166e0dbc1fc8327166d0fe63cd8b4f06ba2d4c14e892d14ad0f061bc82270c0624ac3988f16874f0db4999435d969e0d7459b87690a9e1424749943110690d7614e8a57169e08c41ae8b510ec20a649e48b0086bb2c3414e84ae864f4b345a7430386e64cca17dcce1166e33648ad8c04856f15e415b40238046022c4ac42b39db62d9c18d8b1a80073dfc001817b1efd0a2696386af1b79) (ReplayFast.packedGroup 6 0x1ad406a896901fe0f7c80c80450ca60b7c2518cd681ab0d9c03886052a2e20bc07f87ef008a096413f407180be01c406a831906ce4b345b240d580be0a74228896919f22d0c116962b0c42140a038c29d00e20c6406a83b500e20c6414e80d50eb60dd430392770c7e33cc45e87cd0a8655345dc40d580e20dd4116934f0e6224aa038c29d00be035459f807101f20506310829b15f903e61ba92770a862cf206ac3750c0e0a7402f92cd01aa49dcb238b5f0a86576a06ac05f0c420a6c58240b180421ad411280ff092a0a2a042c2650af101c6228829d00cb25a4032402188f20dc2008c011004201c412c80850162017c14e95db01aa22346698bc10e2a0a6c2f286f30c42128407c8c7081ab0044010807104b20214058805f053a576c06a813f8536179206ac569111e496c03589ed277a31c42508ccc80230084008807104b20214058805f053a576c14d80d50ad201ac3ef888f181a496c4f693bd091a338206ac05f0396188406a8cf7167e1d842e6961f116e234c00295490a4e50a464240d5ac32587441693230c0a496c31984a11a41008614d802100e2050494d80110fd2096404280b100be0a74aed94a1027e15a406a888f05ea496c2ac83f1277a12841cc413f80be576c35a95a1039618841098cf7027e587c45d88b31c96496c25093bd19cd084e310805f0ed2591c40792290c0a17344168e4b24b6128431941cb985e302c2608b0481ab00840a0801100e20964058805f053a576c16580d50396084a06ac569111e496c31086412a320a3c1468bab01aa14e4966881b0fc1008603881410022096404280b100be0a74aed802123a250dc14d8569259a264c4478ca713da207c9ac8b450a8a33420a0c011010a017c14e80210282378c6484141853600840088085053a02c402f82370a4e416c0a0423780e200841c187e90d6a57a407f86fb1475084e57d8bf9063e2ffa0e5c05f2bb615a444a88b90ece59046068b6f0b9a18448a68448827f47442e68cf680e304fc0388020827f004409f829b01fe02c414e8021008a05062a583f0827f0a6c07f8085053a008405886b500be1de41e4813f094241040228d6f286e1d544c991d102364b349a28ca7199a223c06c8212827f00841e480ff008a0214253829b0162017c14e95db0d6a092c124942909c6149c24a8fab132647444f68b44810b0a6c07f829d0d6a10b425284a30162017c0088085027e0fc402282591b660f7c284823719be1adc92e8e92827f004414e84a5094610b401080b10d6a017c6f1869309be15040e5911704b205041ef82371836330468e813f19bd08de03582fa828303fc14e84a5094610b435a805f028208dc5d58bf51175072e010805f00221a4c6f180b1053a576c07f84a5094601140a095a10c52494c302940a8283017c25184a5053a072caed842d0a2e32740a086ae8a2f0a74251842d00be4b346588c97028318140a040858022092414d80ff053a1ad4010842d0496129425180b1084600141f88de3285237cc271854101090046010801129b108de9298a3e839745d451f4021853a02c42dc922f0042017caed81cb094208dc67c8cab0eb60ed431f939111690ed6310829b181508deb2388fd0e620a6c28b8c30839702c42dc922f0042017caed8237094a168c5dc8cf919ce337c3ad861f0c7e072c45a4237816216e4917802100be576c2d18bb919f2334c6738b3f0eb6187c31f88bd116622fc436925b053608dc60580d9277a577412c8ced20b632141f9819b076a33ca2d1c29b0b4516e6058802100ca2454058805f2bb60084032853b053627145be40658ece017caed856b2c56224439886211182140c032829b16dd140e14d8c0e87af017caed84a107ae0f04a058cea87af502c5d943b58b7254120e5c7ef1d4d00860108767053617d4058805f0d6a072c30183b50c9225a438594390942223c675925b10ca4ef49ba825907ca03fc6b743b58c0a180c0108767053602c402f83b5140a4b321dad439259a223c13b836d24b614245be84a1277a2f320e5c0210c06072c252865d12d2085c6e7865e839702c44cf81b280430654252867b032a128425280b1245e0a6c35a81cb20821c443018bd7186233e47498835004221b41c995dd20b634ca0e5c6dd032a1284252829b0162017caed86b50e22180c5eb8c3116ca33e465180fb02020ed40ac8005004e20d476281970a0502c62a781cb016108de02f86bf0e3e1b12058c3d70a9e02c42a6865c816315341eb868901f603fc14e80b10a9e08dc35a8d630da60534a23868d288607740d48b851a8e57bc6e687b713311bee13d89d88da7197c18f89688d130f5c1a8829d0a9e1a221ebc29d0a9e0f5c3908767045a15ac44d883705361b4c1a892290df6271460746fb845a15ac44d883724521c6a369c6d305361c841eb822d053a017c058854f0ece15ac44888c101f603fc11b86b5029a150c2a694472892077437d81a90492092c02c89e31332138c6a38c99197e1c32369c0ff046e1b4a390c29b07ae03fc14e854f046e1c8436986be8e430a74058854f04560c4c390871f06de0d6c65147218a9e23f42028c308e3f0dbc8f1471b845a58ac398861f0c424d3c224c9fd180d0f5e2a7829d01fe08dc22486d307ad11262a780ff046e1124369c3810356511a224c29d00be2ccc966829b0da5)))) (q (q (ReplayFast.packedGroup 6 0x49a409f8c8b0a8a055c66689db0ad904fe648805f131e49a497a88950c2e04fc2459393199a15040abcc9100be263c5048141180633445d780e90c624bd444888950f8e185c6e488f1286e04840c892b10a9632f488b93f4828b324402f898f040e051411881558156508a0a2c54d191505061438c910c420504048814508de3344648805f131e08c466a8c7d0d3e25dc4848206828b324402f898f046218842a4820722ba151c64541419922017c4c78cd502823ba4934414193b6029c585413f844608bc5d7411585c254e207fc24911e9007e00f816d081503ee0d98bc1142a32e207cc523142502f60aa81570f0101c60cc81fc80cb4afc7174021aba219e2008c02100e201ac032854f004201c402f80f901fe0c9c06988350f9a004462f836700ca142409381c50a823472010c0fb00e2019414e80210022017c2a780bd02024b34240895682030d442ec89b881ff03e403280210d6a03fc1ef8541222e011207dc0650d0e02f430540d586ce444a05ec07100ca0a74008805f0a9e449c966836d039d02c6293800480e301942a5829d00be01c459f801101aa1a040108cdf19561814058829d00e2337c30280d51956017c0088021017a137c82340b181fe3f7a038c05f00e202c407c83268163017c14e807101aa2ba40a0890a80e30a74038801101aa2e0c07c8c4b1216188405840f98a96019205bc54b189502c614d8bdc80e301942a7807100ca0a74010801101620d442ec84ba816301942a0822d0ad2223c40f80b700e21ab4032829d00221ad402f80f909be1a1c058871d0c324d5c26f854b0a2a147c23e8e508163019414e8021137217dc3788127176e2e842a581f511ba14242538baf0a16181405840f980ca1a1c3b6920081ab153c0324071816e08b4032829d0022017c2b4889311221ef43e38071081e035407c854f063a03ec0e784a106e6049c056904102fa33d40ad957d0a1e33ba07cc07101aa08b42b488930f7a019414e87df030203b62a78bba80e302dc17a829d0022017c07680f9094a128466a8b1113d627a4666813f045a15a4447886524b601c207cc22d0ad222443e3888f10ca496c05b82f500ca0a74008805f01da03ec07c84a3020233844f889ef19b20a6c60280719cf601c49ba4101853a181408a40f9853a332c4f6813e81ab08b42b488910f8e019414e801100be03e425080fb0fbe33844f680d481f7153c4a6954d039d03e6207822d0ad222443e380b700ca0a7400886b500be03e42a7831d2082073c1b980ad19ea55f47d540f9845a15a44478865053a1f7c674861f265210549ba80d58536303205bc22d00ca0a7402f80b7163e1d9c07c80d5094a03ec33693a70aa22eea07dcc870fbe31f207cc569112a22e401086b501da18144f68f9522fa18f479380ff0cc103563808ce0816f01942a080d5016e001206ac29d0a9e0c3c12f8c8306e6440205bc0650d0e147cab5876d2cf6150414e801101fe03ec080804508ea152c26f854f222e376cb038717067e2c8a038c887109d0196038829d0042004435a805f01aa019407c80b7028a27444ab84a50942410430189e119a5051614e805f028a12845078969138a0a6c60241458ece02dc14e805f0c06051459c861f1bf651fc45e4145845a0a7408ac29b0d8d02de14e802100221ad402f8ce318ae33e45a184a5094202dc187876719ae33ac14d8c892872303c820888f24b64ef412c8d6e81f3019406a807100221ad407c8313063208ac08a8c7318c630fc25284a1016e410462e8c6728164b3413d8a38822b03e411580d500e20a74008805f06de598c4e884a1042503e6038801100be0c9c25080f91636068458b8b1506de12ca07cc05f00e20c9c25080d5053a0044186836701f2255c59586fd164903e602f8071064e12842529041053a008435a805f259a1be45a4860313c1019614e80111c1a017caed80d500e2019407c89d10942084c639831916c903e60328011053a2c72032c0d500e20a74008805f01f2129403289d081f30a740088e0d072e035403880210d6a017c07c89d112ae334c67c84a10c0641048d891a881f303e414e80111c1a0e5c06a805f0782192462b830f063a049c6448cfb022a17da07cc071053a0a2c28440d5853a035407c81450396089411b828b977a180c1eb4237853a1d9c0088e0d00be4f943244225853a00447068397004233e4301917083970514250829d002203e4706805f2bb64d940e58bd70427180c2d141cb853a017c07c95db002238340a284a101aa4d9402f87690b46180c5b281270761051614e801101f238341cb80d500be01c41938509024e17dc07d8101007e1d0a07cc071053a017c07c854d141e0514035896919c64afc980414599be348c0358195080903e606a8071053a153434740d581aa129400880f909960a7435a80ff008a03ec4ea802704f6072c10581451ccd072e008898d0afe161c14d8d1681f303e406ac071053a004406a40f980220a7402f87c1094203e422b8c5281f31284008829d00be1f04035876a81ab4a84625836f18c501c6008845100e256e414e805f0f820354639829b138a2fa206ac07100221144adc829b00220a7402f87c101aa314c4a98bdc81ab0dbc966868a80e3114414e802100221ad403880d50c0e0dd48b880ff07be0e5c8cf804481ab01c4228829d0042) (ReplayFast.packedGroup 6 0x1a2c1bd8653070e10b40cc83510ebe1d9614c860a8ebf20a4400825b2c5e259a3aac52111dd1d361178474802300447f942dd80220b7231dc0110c75101e008840681fb004407e4645802219122ebc0110bad10de00884368a6f004429b474b802226823a3c0112579094600882508883004422044478022111a0edc01103b504f6008813c823b004408e40eb802203aa0dbc011036d0d66008835889a700442694573802215ca2d8c0110b611d160088d448c1f00443074743802232f2248c01109211cee0088d028e7300444fd432f80220cba39bc01126051cce00892d28e5b0044888469980221a6210dc01104351c8e0088d748e430044860471f802248c238ec01113b51c6e00889428e330044947471780224f9a38ac0112d6d1c4600895b6807b004401e470d802228d2385c01114651c0600889ac8dfb00444e9404f8022013a0f8c01103e11bee00896028df30044a9b46f380222a9236ec0112a591b5e0088e148da7004494c429f80220a7a120c01104811b1e0088a7e8d8b004449446bf8022246a35bc01112311ad600889308d5f0044497468f80222a32345c01115391a260088a8e8d03004454c467b8022293233cc011156119b60088aae8cbb0044554465380222aca324c011155519060088a508c6700445314613802229f2308c01114f5182e0088a888bfb004454145e580222a122f0c011155917760088ad48bb3004456945d180222b422dcc01114b1168e0088ab88b0f0044530457980222b722b6c0111591158e0088a548ac30044550455980222b0a29cc011150114760088ac48a2f004456b451580222b2a287c0111599142e0088a948a07004455144e38022292a265c011150d13060088a928977004453244b380222972257c011149d12b60088a5e8957004455344a780222b82252c011153d128e0088a6a89430044534448d80222922245c01114cd11f60088a7688eb004453a445d802229b222bc01114a511560088aba8897004455e444980222afa21cc01114e510be0088a70885b004453c4415802212aa202c011156d100e0088ade87e3004456c43df80222b021ebc011159d0f260088a96876b004456d43b18022296a1b8ce0d01810cfe20188fa864b1cac662431386fa48642144071873a01c217dd4290866149a060c07f29fe3e6203fc0c105f60b2c03f8f37064a17dc7c3800f0b363e9c36083131f4a235442088b10bbe3e7c2648fa086270f3c00884790c261bfc38c840f25210bee03f8f37064a17dc7c3801105f63e9423c90ab0c263e9c2a782db036d0bee03f8f37064a17dc007859b11aa210445880c11f0e003c7d386c105b6480c17d86d885ff107c0f0c0110959030626e8fa080ff0c4c00881e108f6030403f8beb184a4bdc17f40c188623e7423d84531f3230947d0407f9f3211ec00785971f0e00440f085f7018206e403f8fa70d82180c2f4407f802207842fb803b2a764a54165807f1eed0c9626f8fa0862717447d2430d877e4aec6c042ff896a0c9a17dc5df09923e7a16fcfa1079e57a40ba84590b2e0fa402490da853b0c948a39143082a3de214dcf4104f63f12146c7eb28a50a2e6878563169909c61188cd284bf091413f42378a3a495211ac54b0457004425742139f5a42648a390e5020305ec080420782d623ea09ac42f0866488a03bc45d1cfa466c03b91348203042417f40518202383201bc1351621003e8de80370bee137426491c5237601440078fa280a316842ce91a700a2470a007c213234e003c1098235040e08ac8d3845908aa470c42591b4846b05ec8b7422b8426469c0858451044a45ba103c10b234e081c4aa422582f6112a109c66709b645bc500893e806f137c8de400fa04a003c2e88431025e470a007c011204a07842fb80370076231441d884524721ee42e88431238646d42ea8207001e10e424280bb9baa01d600892ec801f003c03a92250175081e16d916e83ff144c00241f5a0d23f7413c90b4839708f42b041c580222ad2040c3a1010106061d080d92c7e1ff40ff413580220a7c07dc135050e017c07d824b186e474207dc13502d6038407d816f91f60b9c0b740fb826a0384315816b050e017c12480ff11f604fc4ac826702de177415082e9130a4744669871f109203ea0abc24b05ce3f9209fc8fb05c205ba02fc157027e2c4402f81810bc24b3455a81a1a6662eba0c0c13f026a2c440b6c16724f504fe09a9429053604fc3dd816d0a9e05f40d9835b0302598c36b940b199906063dd875520920f942b592cd1976224c59a8ef3199d05f61a889f319f905b609a816d06a226420b6c135053605f44f9838302d905f63aa87bb0ad64b3408d8891112a2ad459a8ca70f8e185c6a7413f826a059c2bd9353258e0ad439f874f24f650dc90e813f0bba09c42c08249252a0b84680816d82360f040d9413f826a4d4c3a78137053650a400e813f0279055e09a899318064b340b3927b18060db45b8413f881616fc9a94135827e04d40ab854f2469055e648813500be263c0a2c769008d04fe10392692cc604d2051c75f045e48a441a886d0f56187ca4684f7187a37dc99380a30bfa23b209ac13f040e04d40a0cbaf0782334a09ac13f0282300c66a8c7d0d3e324402f898f0122050c11a8145046212dc0fb8135199e1ebc1f284d2827f153c648805f131e)) (q (ReplayFast.packedGroup 6 0x13c419380a9080a337c207823108f2502c66c853707fa31fc8fa88692aa905c6115851319be10143b382310ad6225430b889b011e1aac0f9947101ee052e35c896919c6101466f822b046211e447b962b112a187445c8f3d1156357428f91e4806710542428cdf080a142405383270ece1cb463d8893113607cc0fb87bd011e3384110803319be10142848ea119c611e4999835124a60a9c3498c7f130a558a086c0a70a9e1422047c4150456103c193814b19b6056c35c840519be08c42b4889310fa27bc4f8808f07ca13ec39a86a10d464ca4b1585970bf24fb2047c0a9180a18c4074848503ae05c435882972536023c2f8810d049a07fa0b8c40f0296336c2028cdf046215a4449887d102a02a463f936b0cfa05c4a33414b864e337c202823102961aac0678cd9045614641fe8bed2b4d05c66e7826c82970fcc0b88c7e817b0fcc0fd80b7a9ce02f43f140a9850e0a7a028c68900a22e0c01980cf016e312c0548c7b18a502de34480511706152c3f48c5280a300cc242854d0a86181a019cc4d00a200cc24f80b70faa315a05bcc4b0d1202ac302873318a61bfc2b4880111224c5c3f7835102961f7414040338faa00cc10487e480671a246248b0f00ce1f5462b875b134a314c0958f0325f615f401980cb019206e419b854304a1014634489bb0ec2014462485cd016e2c3c03382bf112a26f462942bf8d12185c45c80f31e7a029c62b854f170502de10480b7189101460288c5283ff164c15f8fe480a326ec0ff8c4d00a22c3c18b8b19081e1a24a298893111e224443e925b10c250a4627955707ca243c1f7849f03ae312c21280ab09490fbe1f7868880a308245c1829f0d12314c97a889110c21a2402880a7093e075c6258425094b181423043efad022f720ffcc4d0f36103c4dd89a50d121294587822918a6514c14687ad1126225402d85c70b8621f445c87c303fe555461a850d189e34fca8195570c960fbc489861b1bf507fe4dd8b0f081e19f4aab81ff189d1f0ea2988950c2e223c92d889310fa1a24114828d00b6226c3b089a5134e03343109421118e1f0c1f9815900f251d23e1c40f189a30d448795570a1a313a252c68904122e0c111879b1376129462987ad9116546a252c68904122e0c1118c530ad2224443087ad0c4218d45ee8051014e127c0eb84a518951eb6629868904122e0c111962b0c0a1f9a1a4c5cd0ec20d2445f88d92d16587a1a4c7ad0f860d240fb94148f3726ec624879b18a520063038c4b18a2315c4008bdd0d1202ac300902104b2314c118856911221fbc14048018d1252e45c180ab279620640488229161d181e3448c51189631345c98865111e4bd462942098a9e201404d88011892050c4018c530e661a2462b88f7112a185ca348c4d093e25a4032866718a61ccc47b889110c2223c44186890a8615346288c4b02aa181c0f9846304124c1a402c80318a61ccc94283510a9e315c2a1854d18a2312c303944e900720042908c489003103c200c54d045501460dc8c530d121fa41f28b830e66314c23c8689014e100462683fd189e1fac4dd868700a24cca200c4011bed1fae34e87af03ee31ea05bc7e50faa26ec2e68c530e663d4405b47e58fca2e0a3f4cea118ad1f9662b8c531d421a222becb830fca15f23f3c49f18951f9644a86170fca1a2221dc73108751f9605380f28fab1dac19847d18d020514629476b8a3e08d22dec6870ed616f23e2c51903c11f06952927904024f4a1afc0a70ece4baa0c6c35f03191eee518844a8f6f26fc88545a18b42589a2c7c31f0b1d0a0e30382828baf1d74943451b8a364952138c22f04e106260a18188884f05d42eb42518e660942062c0310189076e0188426836305d40ed4119823206c203cc03300f114be2978fe48f53228432445fb80ce17ea32cca190cb1111e22884468f4f050c424479b8e661f7a3cbc04907451e362a7839085a3211c168800f082e030209ec95f02791d365e080a70a390896085822485ab3f7488d8fca823b0dec1dc83b7172d01a6034856f05f20b3c837905328f63d22034c11d040a0b3403490d528f63e5a08ec2d505b601a47ba947b2185013e027811c8467107c02c411d84661d3408e44139a76104c2bc478badb62f623c2c66f01f91e0611395068ae7403480790171e6a3f9c2cd86e688f311e42b94779a062401480b892120991dd60e88fdc8b8b4a0c0a185c48ed7152c2b9475f8b9a58e2386cc19182a14e47508b708ae708ac16e851f0ae608aa35aca47202911062208509014e143a357c0af0e3d12962128460888b147460a8d090c9e32e2203c70d080e0c6418784a4854f514c44988d310221d8c18b81592abe0a9c5739474879703e421141d1888a0be20bfc1d10e2d034606888d9113612ac3af84a7080605fc2c383cb0b9a15b4290800482ff514c20140d189561d7c1a8883701a20f7c41c840281a3100c255875f094e03442c3817f0d1600141dc86af0a4215b2357c7df119e089c3298429085905fe2018387085a12ac3af84a7044e03442c387df2b9615b2068c4a708061f0c40a84ab0ebe3be40ac94552abe08b40bf80490ed600bc084842d04421a2c1bd865303320fcc35a86af0532182c06887df2ab91dae1c3837d0d160a8c329475f894e0c4418a868b07be1d7c1c3842d113615f4201475f8622) (q (ReplayFast.packedGroup 6 0x49e439e93d2816f01ec63986030eb61a0405b8c4506fa2e3419b8223276e027205bc07b18e61cac04e407b80f6027614c8be480f71a04a2e8b8d04460cdc1d593af26fe1e8c622875700df496c37887c0804b1a0403d8be50c42033401280510ed208bca12961d04f23562012c025000a1a0403e806f162e019c62d851318d202744dd876105f205dc02d822900f62f940668621005e26d423c862718be0f7405b854b18e502de34e8761019a18841d086031bf64a348be93b7117a171c20880c4813b1a0403e8b1700ce0d4c62d406f800a148c03e8025047a062c0a9807b17ca18843408e3b187625bc958887718d21a943d8804902ea033417c802f13760274037879903121ed42e981291c7e042c082881301e207aa04ed26d101101ee14c868100a2001403c8b1700f626ec5d3852118b501ee03c818f162d009606a8b1700f20a64012406185320142012c68101aa2c5c114809d02420094028806103ce31a40ad807b26ba1fea03dc68117ca033406a8b170452048404e802500a201840f38c6902b602dc07a809b00f502de114827280c31a045f280cd01aa2c5c114806101ea1e8c92d90a100f749e412c804480c326ec3b0868117ca033431083a101aa2c5c114812100f601843c8862318d222dc45988bf2852204492d8c3b24f21a7caaf83f304b20bf40dd82a1032e1b7c622407b93761d8401280510d022f9406687f7066e180ca2e8c7280c3171c01280510d022f940668621074201f406a8b1700b60184114809d081e26d44db847929e6549c19b809f28ba31cc3018dfb09fe45f445988bf099e031405e810f232100963408be5019a188403e80d5162e01841148121136a26dc3b48585284a00946ac882d00f6496c463801b02b202da06ac0d502862e340c4c2990d022f9431080cd270a4fdc62283eb18e50276340807d18b6019c58b809d137600142e6814303120cdc80b40d58d02050c5c68223024201443b48585106a1f3406a833725de10aa04ec0f901390706228822a813b0d4c04e818f8faa148c34080510b0a20bc4608c730db2199c747409d98b6050c3b88237047a063c04e95f4831f2e34340876b18e60a649b98be480f31a04028817500f2255c2c2883110221da40e08c3b02b20a7c143850d09f6016c03089b7074a00140c794552abe28742da8e0680f30a7c28684fb081e0144340822908f20bd4a148c6909ee1614418887d000a01e4067851918ca26ec8109557093e1084385890f0cc2317a03cc681045201441cd84f70b0a20d4a148c6902b607f43b48d590a1a13ec02d89b5136e01e41d244f78a1a13ec02887690d0208a40ba91270a3210ac5c6854f18e6180c1b7939d09ee317c24f8c648a330a7c02887690d0211e406780ef18ca408424f870b18be18148238de70ed631ca286c0510d0208a462d8a1713761f542ab8c7289f70144340822902ea01f489384fb0c2e20cc99f83510b7a164463944fb8d0208a40798c3d18ca127c0558c5e80e3088c03844f58e561a3a279d4f100921f22278c36d0a1112962a08cfb089233dc2a18ea11775123e4e48d851949047e365811f1d121b34284445397ca2c141878bf2880b074485742918522231cac343efa1a645f437391848177075c05d43db8c0610b21e8c3bf014e0f2e3018af4877f180c2c343718c0605f219bcb5b0d010c3650391c926661bca0bec17d1a190afe00a801d11fd070604f80c91ab106ce1a881c082fb05f415f8c1882fb0a6466b806b04a2335c5a691ef063231740be81b285c71f340cc860900e1094612885230ada08c42b488950c2e22443e3938d03222f1409088f0857f4f2c2b642518ada343c729889b106e094491d852c84a315b49e58c190532017a104c31f02b628bca319521003507fe4b584a683df161c5b38b6507a22c220d1c85d0609048e1ef80a7177903de01785ed024603da0b8d12b04f2484a0afc7a7091d05768df84db1afd024659f80911771052e1cb83708263419c19c82e30f1903de01684f481cb107c00240e38596488a03ec00500fa136c7c4407d80fa11e47ca407d879e3d747c985b504863e242cf83bf00fa42847ea84311f1a114c2ea83db107621143ed87b901c63e5c3258f8f09920012071d0a105f200ecb38953b252a03041658f75021209dc0988f670372176a03ecf891f263d7479a80e304b217d473585b50486167c6b088d5107620f488c880d2472201c0728f8b004e1e54279949929fa1a7430f8637277a4d7c3fe807d0baa5a540f786e5061903967c48f3511aa20ec91c8f35000a0bfc2428495274a3e32071cf6704f23cd204ec5a90b7e1b6a047c0a7208d00ce20a808f00661484115408f845600cc04e8ce1079600cc115809d19c2179c66d8cdf080a1d9c118856b112621f41f2936b011e31fa04eccdf080a08ac3b382310ad6225430b803302ea103c4f789f101c60f941fe8cdb0d3a1fac3d781f702a605740af80f71c5600b4284809d0345038e0548c050c6208ac01980e501c6052a072cc0501ca222497b414b815230140eb91172041023eb3c803399be1d9c20282310ad6225444d861702e2338404781f301ee00cc2a7814a82e307fc2028cdf064e05c466d8767046215ac449887d2aae0f940548c05281633640eb9021233e00ca0b8c17103ff00cc2a7896882e305c4670822b0a26) (ReplayFast.packedGroup 6 0x2dc05e811306a2181439c8b3f273e150c5af411385320e2c1be84ee817b02dc05e8a2716c502f6302807b015602dc05e875b0e72379c59f40bd816e2d8c2de8b64816f01ec055807b0c0a12fc05e80b7053e044c2a78b08822701ec30284bf127624e411888f72db60554495806511223d4498b80250192187430d85990fde0d8cb3f80f5160e19a43ec40bd88a210543028451017a08ac1fe81d7084a01ec97a889110c2117c1e7840c817b02dc05e81130a9e2d72089d66305322cea05ec07b08a208ac05e88790c4902f603d840f0c0a31d4118876725ea3d44943936929aa22440fb80c90196002439a861d0c361fbc430811308c611842cd8129084a135427e40b78c0a01ec055807b016e3a849998373002502de228822b082a01ec25f8ae3126a103c24282310ece4bd47a8928729aa4da444988910e6a187430d81f70192032c004887d10c2118c230859b084a04a40eb83e507fa13f4577407b80f2123403d83b1033602dc19384b3065e1d9c2b488910f8e2184057860502b23d444718d9708c6166c08583732a5e08aa05bc079091a12cc1e0854b0b0d01ee03d85410b0d01ee03c848d078212ca03cc0b7053202f405b877100f215242c384e308521cac320407980f61bfc1df83b10a9a1b840c781890cce02f42008079004a147c3be84af0ee20c9c0c684290c81063e2598079004a115c39c836b2601062625986e10ece520a05ec4b30ece01e401284ad0a9e161c337854d064e18042a183b10dc2520438340b788ae153c2c384b300f253a401240798a9a12cc03c838d070e161cb31845680f301e403dc54f0b0d01e60a6832709661d9c302966308ae08e4b3f84ad0ebe158c03c83630c820f9c0d5877f095e150c4a3871b073e1a7c1d8924d0dc20fec30f86210b72138c0eb80e907fa05cc20e40798966598c22b8543076249dc310829909c501869e58ae280a70a64613405184624f44a29402580f2009403085bd137602dc03d867b042e014405e807900c216f44dd8025016e01ec33d9453112a22e4447886524b6085c028822d00a6181426083a10c42587c0c4850b26ea4ef473d80d92c7e096449381fb0e4e1a3a03dc0b700f201842de80252796063c57b829900a201ac966836d00f5063e03c80610b7a26ec012821700a24f2c02986050a961d4a0c4c299093e10da0bbc27b29e603048d2800f2076436a05bc0610a9606240bb80b702ea01e403085bd1376014c30285ff004a06dc0c78e6d098631eca7980cb07d240ba0c7c0530c0a02dc2908c588313153c030417780a618140c440b780f201840128767016e05dc25d9345113620dc2e58e9300a105de0298605016e13042a88060816f009403c80610b7a26ec2e680530c0a11e4b3992f50cce224c4c285cb11a6014448a869b26a62dfc2a88c3880c3014cadc8061016e1a2a03dc54f039d014e03080250ece01e40bb818f04624bd4b6c93c7032e067402985bd17d205f403d829900a2073458d8f0302565a1404d8121187e07742194053832e00940c782310ece4bd49e389bb0ebe2f7c14c805f00a506766318c590b7a527a0cbc025031e4bd4a6a861f04621d9c9e3817700c2065c0ce875300a2356c2a784f0833b00940c792f500c205dc1188767278e535430f8197093e2f8c14c8051122a15445c4419798ce127c631418f82ee0626030868b0a9613020bbc061004a004c34581770a9e111a0bbc02500c2004c03c868b0b7a11444bd95510c32187c31088910a16184443080e908c20a6421280510e6e245437c8743271a12ea0acc43b1215004e3b3823125ea5354b6c80ab250e224c447889111364f1c39a87310c3e187430d9369103e220c3f7886103e607dc06480cb0012118423183c3082e166c08981290a6610f474c885f239e03d43eb82ab033a004c32a4129922e4eec21e4113848a0a02009c59b082e0f0c08280f5050209141968013021e10f442d9239116220ec2d089050225043e29984b911861682082c85f119610f42d0853281eb1fb4131828080c300943b3860301ea0184118810525ea4c5ca6a96d900ca22449e383630c3616643f788610ea602ac2eb815508c603240048417050211b41314105804a0184028836f262d018601286032b0a25ec44d862100c103d601283c10dfe02dc2a684ba80c320dc30883b300c103561e991a8816f153403dc025016e2e443b3823125ea4c5c9e3807b1c1902de01280a71d4214fc6378b1300a23ba405b409d86c24cca03cc02506a202741e0807926661a2a03cc10501aa03d403c837f01aa1a3c04e835d0049041603c837f004a1d9c04e835126660d4434783c903321bac9a2888f103e4e6405e40f58a8a130206ac0252706027603c80d5013a12eca2e868a813b0354012876701ea01e404e945d05324f245f4409d80f204141a880d517220dfc04e410580f203545c8837f170203d42a281b726fe01ea06ac351004a4c5c03c84bb06fa035207ac079004a08c425d945d06fa1a2c06ac4f5017b0a6430840b785322fa204ecb8b1702193c03dc29916d101e61a88025259a0142012c02518e601ec2a787d117190096012807b00f22c5c3408051045e1da46a9836f0c0609a4b23882f0e62230438486670d8226ec29186d880f7027405b807b18e61a0431080cd11c21cac9fb88b3188a2e3492d8dd90356))))) (q (q (q (ReplayFast.packedGroup 6 0x20744d192648163153c03780b119ee1d9c224835100ce0a7c5d582691776009405392eb026e378c9b4812102ba033c9588ce9254e4fd415d826500b3252419f805881630d44033806f053e0d9c01280b10a9e2eac6f1829182ba05242a5865703150576378820b02c6059495392f10492219a058c36706de0d4440e84a724f6499490b8d3b0cbe004c692406780de07c4148823501620574033844905870dbc253415d96820dbc5b340b188f202c40f88291046a0b0c0ae4291816201bc0f880c105220bac03e854f04d200946f187450de6281c8e487671e060c961b68b4085d70a4403780b101821b4c5d5429181620304037807d0aba01bc058829f03c2030440e807d05d611e40d5829106ea00944a489831f810a465b3829119f50bae7cd812506de0d54148cedb045f27cc24741258c0633ea058c0b103c103a63018d2c816302c4037829f0c6203a424e8467045502c6037829f03e208bc03e80b120420a4409282c2852311e4a9583a9008902c6037829f045e02c403e828703e211e4148823505864664a95913721a61724a7894f307ea1f8416594c323390b0e3018f9b00ce129a148c2e10672364a058d429016108be037829f045e50a402a902b05c2091608a854f2a6508be1f2835100de0a7c0f8822f0e8a153c122848f2042180c12c8739140e09fc3fa889711ed08be379829f052203cc0338b410ed208bc7079229073220bc81087ef1a910a46379829f0f461e9443287ef1bee09f42888398848b0f94820848f0de609141cc426986ce0dcc5dd406f853201ba03cc60303fd01be03c806f0af2132c23e86211216143c1e0854b094d01be03c81f104d21884066806f279632b2037c1f100f209a4148871917aa088c9c293af198a1e8c1bf806e852307c403c93cb04d330bc5bd87670782029c7818c33160e04ae9c185ca80f307c4a2e812b00f209a41488c33185e2c1c3ad8f0284d3517403c814304ea09a45ff8c33185e0d8c98b4269819a31ec13440798996129c03c872b028619e413ac1eb0efd04ae04d945d037207c413a8079014a027c1488c33185e26544cb8b070eb6180c1188d9b025617ec8fb888f2c5604840f980cb103e1cc43bf8bff06c60cd408482cd240d0a460f88079019a044c0338229281a34ec3b391f680f315e426584a700f2180c7584275813651740a1877f04ea132c253872b0cf109d604d926502861dfc1a8945d04ea30cc98b8c2e84eb4f2c134c3251a7507c611a803083d30a7c14385b505d5050681081e081fb549c3c9879d101a22bca7392db05ea0bdc5e8820480ff0b84012403183c200c414f902104b201fc0be875b06e2334c28e836f18da59aa03fc031053e408412c807f0c6205f407e835119fa377cb30836f06b61ddc4a48249038a31f43d3862d04e22cd42b28ccf054e1a9466a87af07ca04ca07ec17d06e209fc3fa87f3112e20cc1d980f1a5ea071203fc17d06e2013c4cf827f0fe620cc1348140806303c411582990a9a1c340be81e903d62384459925b0c4211441b8847908e609d403f82c3006203f41ea81f1108a0eec3ce821f052258ac1ab874d209509d61b88479206609d48d442c382fa2384459925b117a225c310875b06e201fc01883d5108a1e74148804928f601b421394530e9a4eda03fc37108f201fc7a182758e9609d43a6425fa2364832078c22b07720a640be80f12ca60dec38681e98e5632e41e08ba281e303c414c835102fa0dc412f837d0a8e1114161943d289e1b8446f931703d2207c29c93990c910b0e609872b196d097e012817d0e1a1e1423440f186a20dc414c817d01e21c34470872b116a1fbc142874d0f520f041bd845d2db60092078c6b906a20a640be838706fa0b0c1398371053205f43ad847904be412c7e280f10c7a22f444b856b06b9097e012825f04620d7665c872b1829097e3ad825f112222d42b588e11829097e3ad87ef1182097c13f835d117a225c2b5962086bb1d6c31f8f3b11c2187430d85990cd6261c9f6435398662f646649385094d05c60b8904c866f137c91b432d8a4248da193c6f30732254424740b9893e0e6205ac0b9016a00a217ed1e11f5e47a484d8ec123d90b1e1798024858714e43958648816f02dc193427383ca09ca155cfb71435074e37a86dd2796074a139c239004a42840f58dd90e7e1cf401d824f2a760a642c181ad0f420b1c16180871201098e8fc8bd6848b1d6c30186ec846f18c4074846a83fb426c16d91ec83f7180c0fd41eb83d60df46ea41fb83f60c745ec841318663ba425341fb839a0f2a0f5cdd5035610a439e834d03af153438541cd80f60dcc9998b6529722d7a030c07b00c22bc20dbcb7d033b4f2c5eb41978f162f520c7c3e70049044e05b854d064d02f634986e8816f02dc089860500f602f42288b6315e208ac0c68b0d16c906363ad837902b3248c45e88e92679044e30280bd016e044c2c68af082271d8403d80bd016e044c578867702b1044e05b8b3e817b02dc05e854f02250626b3585910b0a0d4424789f30565044e3028739167e14ec5b240bd817a02dc08941299cb6009205ec0b7017a04a40acc299160904a603d872b11c22cbc45993b1079902f605b8b5f017a02dc14c86e10ec2181458283a10c421cac93b83fb165e0dd434f802507ce2c9a05ec0b7017a044e2a78b64817b) (ReplayFast.packedGroup 6 0x137411580150016019c01380170eda14aa00bc027002a08ac14f80170526002c03386d50a0e075472b402780160b8400b825909be07c423c8027007201f4a9589d505f2105c03b4039804e0b2c00582e108f204b417f84950456114424284df03e200e402a8a250ade193406180f905aa3cb207cd3a510b622c4301867281873d4c20b90a880af180c201405583e2019c005801509be08ac2288479025a0b2c170802700721dac6498451124213242a691d5072620ec195926b055a044417b90ee8073081416988c51082132445885df22b2105c7be402780160b8417f84950456121426f81f100721534013403988f201f4a9589d505f244c48679177005e012408482470745009e00582e105960bfc24a848509be005414f828708f2084c01391491ef2431c801914529e248fc9d24027859611e409684df004e15bc87481011f61009e165801509be002c170821300ce1dac1c9832b2926230c93581d91312416200bc015053e019c0f8847900aa35ba00ac00b00ce07c423c8771076e0054850801713565434a9382992ad6160436a86d9136214040138d6f027a09ba013d0370a0e0864291849a803b0dec012401789d2005600583b700ce1dc423c801501f253cc2d683f5053255ac36c834706f6277c4d887b3141a31042f94015802e002c033877103e211e4b3885ab05de1e7c00c801504220b9491181351ade0cf4759875129d9005600b800b0f3e0054177802500ce1dc40f88085206e25e200bc06700161dc436a86a70a0226c436c83b703e20a6400e8025002e00e481b82190a0e06bc19d817f008a11e400f856f144a0b3c7e6827920c5007e16d88a2803b0a64033800b0ee21b5435485012ad607c423c837b2cfe092c4ef801d081604f438a826b1add0076033967f00160dec1db86f70a0226c4ab5877103e211e400e871704d635bc2f9811d0886122200bc2ab004d002e0338d5d00ce002c3b883bb040610cc5138017214207ac391801f2ad6157c058401f80ce42c400bc06700161dc41dd8203086608040f880e700ae007c2d586cf05320adc00b8964803f015c0f88067001611e46af87710776080c2198201144e16dc4d885010daa1d4419486a7003e00740b280c305ce0a6430640c383e2019c00585b7144e1dc41dd8203086611e46af850113620ca436a86a70ea2039c00f8165059604b4ab580570402087c2de80b10542064c1f180c3053255c46d781070182003c48f85f72346105c49f9164820f067c0c38107021606b40bd8f391e8a1c142f441ad80f6180c3218b08821711e482582fd1e8617ac455410788f204b413d81bf05fa083c08581071f7a482c0ed90ec833f11e45a5419383e2019c00584791abe1dc428089b1065216dc51383bb040610cc36a86a70ea2007c1258164830f11e4512827b1e5a0b547e94165804a25b416282d080af07c4033800b01ce11e46af87711af2078424c849500ae092c2d5802509be04dc48f82db0bed04de23c82d90601015e26e89b10be6277a005c06703e211e414f89a3026e015c6af8055053e0a1c09984791abe0a54005810302ca412ca9591e921e60bfc24a88bb030e484c16c802503260b9c51281bf02f60c220c9d2130162457c11d84cf2415061e23c90f30092549c2d586d1033e28942aa85ef05ae05ec2c980250b5e0ba412b915e82cb040c23c827b1fde2754818804905fe125445d8165209a549c2d586d1033e0b542aa85ef05ae05ec2c980250b5e0ba412b900482cb167c16c8705004a17a47ee82e7200a193417b86732b7a094a081c4790535002e14f8287026611e46af810300fa002c13d85971e723cbc17f8495054a061c7a282d90e0a059401285e91e660b9c796418780fa549c0c38f2c801701f423c8f4305fe1254152800b1f92549c512818785ae05a63468024801711e47d7859b1ec60b6401281651f060b9c51281bf118a083c41d800b2a69059616c81d90d2a0bdc40b836f0645040e14f8295050e04cc23c8d5f0b7a105c17f8485092a0594819917d21ce476c01680490b6a53c42ca87e102061e0c0b4812d23da0b64012818705ce452434a864d05ee0d8c157418788f245f42de80b105fa2894331817b1a72148c05b8547140905a623c9527099a12c45124165882e09ec4ea8feb205a01242da94f10baa1f8c3f091cf1162181430184350a52059481a95270da21b3c7e9817b04ae11fc801416585b219d2099c4791abe03040078d7f1352105c86b94f105fe1f8c2428495239e4e948d0405789b604da014c29f1e560d0c15d877712920a4c10e802900ae04ca09bc9a300ce07c450980e788f22764af4827b1475015681087c500a902c60d682c6810b286c01382cd053901be3a4874f05de0b84125859309921992033c23500ce136c09b4067816201bc0f8847900ce35fc09292cd0c0634ea033c06f0802019c0ba829f03e20e5c1c9922705c20bbc19592b10456078404282371472286c35d882505390216037877308020e5c0738393056a02c414f81e1092a408404283410a0a14f40b292cd08924ccc5dd416588262f5209bc4010162019c037813703e1039e20080b100ce01bc0f880e7026f06440a48397032657a2073c06702d205940b38401016201bc14f818709ba1dcc09b832900aa0d145ba80e6826f01bc269829e8163019c03783510162)) (q (ReplayFast.packedGroup 6 0x9c207828708f2162c0bd84f321be0f447f44007800e019c14a862b0c62009c03b8885005614bc33f806e805722140038067004e103c1438025049e052c1cb8e0d277200ac00785f700c605ec166865b09e6431203bc00700ce0a543a0874f00ba009c207828708f216ac126824b0daa00941cb8e0d0166018c1f092cd01ae026c9a98670800f019c315862f0e9e11e400380770b56092c1b4835101664b3404d93530df24ccc0e740b3804a449c9a9898a80ef18bc315800700ce0a544428077004a02cc05cd0910926026c1b38e9a81671d0423c95a90cb20e3c680409b804a4244249830318a901de317862b000e019c14a8741004e11e429786911a020d44ae5830c80df572caed8745064d019e14a805d0089018e021800f018217dc017817b05b613cc870405d806e009c20f843101750126013807d081e0a1c23c917d21a646642cd8f1507b100f602d8179005e33a46738ce513ea1eb463d8d3f0fd653bc064814e806f00148508027006e53cc01e8dcf0532064423c8477009100f601b94f30b5a009cac78885004600f201bc03b006e4a542d5953b00c6017412e81a32b1e229a031d53b1b9e009a02ec02708460f9414c90a10322026c37980590e22576c8108f650731016637984790a9e017c24789c70eb602dc37680b8806f0a64850819108f21b6401b847b0093375405b805f138d00de7b890a1016250a401b927f0b064c346ea4037804e108c35982990076092cac788850e76075c1ac402780923dc401380050532012401b82e1048a050201bc2990092009c00586b9006e11e402c82ed04960bbc0c8805509fe1ad402f874480b3002c35c802529e60c6c7d589d920562c7c249938d24bd012600580370b9a00dc14c80270092016400586b908f200ec8509295032201747d58a3b205610c4097800500be1c4438a8717204210240598c6080bf153c301848e80bb00dc0138049290e016627380e68093009c00280270016280423c84ff04f61ad48508405053200dc021802500920ea46fe4049a142064413b86b90e0a1b048928fbf0e2205ec2a7822f1665009e013804903ca0a64024803b00b21c54736835901c202cc0374049806e002c2e684db0282009c02e802505da0bbc12c8037050e002c23c82e1045607842338451090a01248a38205200a457c83991531fda2312024c47900be0124a9589d500ee0be2024c05f08f2012487a892120b9012617b80630eea28947aa80c300924e9491f825280c7091c64981090ef224847e392130f2e481202fc24708f240c484c91e921ca3eb48ec8c9302121e5a02ec2cb00b3009c14c822b046a14aa02ac16b027e03847f24027804e050201cc389004900de14c800b0d7200dc01c805506de05f4369806b1119015601c828700161ae401b805500b200c4369822b08a207842428cd304e2002c3b086b90e3a178c5d7832b00ba33440cd9345111e2244a6a936911061fbc398861b019214d407a81c680bb1514115403980b200e402e8cd30da6068202ec03900b205f498b8cd2807300e411a817c8073015400586b9006e00e402e405980b2147202ec36f1c4620bc46084791d1e199c27f4059838a002c35c803700d5015611a837080730784810800b004e0d4401c81c500ba394c02a888f06e2207c02c9333023501766698039a042002c35c803700d600e202cc259071a0e142a48483004901560a0800b0d7200dc12c802706a209fc3fa87f3112e20cc71180f119a500e600586b9053200dc013835104b2002c3b0803119a614741d7882f0fde09f43a680ab0a9a043201bc2870071009e143800b0d72009c01b82990073017c07d924e806f00dc14380550072002c2e6802700160a6401b805524ca019c012805906da0dbc18a805d00c60a4406e40638492092c23c92c70af64d4c94a873f1a0101765d689f3173d0166013800b053200dc02a926500ce0a1c02c81030e020174027922f2a3215a4b3987310c36187c30e888f112a220c45c863d1e7a09ec6758a2d147240c47f78c7b092a09540f980c9207a1e1c0824059806e009c02a810300160a649328067004a05d4149847909b6013c6af83e500c6036cad0844b04ca27cc0ae80a7190a3fbc17b82ff200a024c15d805881b715a444a88b90c7a1814048c54b0065018e02786ff08f22584251809100c60174a8c85692ce61cc430d861d1126223c44a866710a6220c45c812d083218f413d860518f614240f980c90a8a043c5db406785b20c6c1b984a30b9a59cc1ff4027853200dc0ba828700fa009c01294f300aa499404580db00cd022e03e819f0215015601d808a804f00dc124802700aa022e045815e80ab01f402a810a804f0a64013803080cf003c866900b0236029c3e740378532002c35c8527285200dc033810100fa153c083410b801e105c26d9164820f1ce400584790b9a1f7c8cc87bb174e015a080c7610d72281c379854f137a17347ad848e80cf00dc00586b90a4e50a43b082870e2200e40338a0716321bcc3a280171e0603e62a580b680cf0a1c01b87110072015626d819e8073136c099403780161ae40188037004f07042a58c70802f2eb44f99150802b0984a78400b801653cc268806680170054005829f00ce005c01d96712ad607941ac4017802a002c03380170db20cc41778401072d005e00a829f09a6) (q (ReplayFast.packedGroup 6 0x34e04485150186144c04482990bca145c34e862107421d6c47088b303761b8429f83b48113030c30183790dfe144c053818d0a4200ec23c80d301123fc47a1901920963a2c88d83f5206502261db829908f21c5c39181eb29421c54322839501120b84125857102e5034e23c80c121be45c400784db223646a2061c6030eb6147c14c803b185e15e438c93b6817f15e42de840281771ba495286f104022502059c07b27962bc2057c54d015d006e00d807a815f00ec14f80270a861054810911725d100ee01d8400814b11e403e857304f60fba041c4c5233900ee05780a50076082c0d381a9046500ee041803b047257e2057c083007608e410695f8814b020c01d829924ca020c01d82390a9e289c6ec873f2bf211e410581a903560c2c13581d31af1020e1c3837d0106027e14c8a8a8107100426e8387004a00ec0f18083008a021e23c801f0ade0b3c7e6906304f241d2041c1e3070e0df46c98e3b022600ec26e838729e6078c1be8d9305ea011471d851f081e11e40968025063a020c30280bf05b607d482f823f1ead020e1c3802506a2153c04187310a9a01ac692850f270e3482041c387004a153c2a6806b12f63482035c0b7063a197a025c479025a051c025803507b220f4403806b242643dc0418fc880d711e416790c925b6457a025d007059e413a01dc47b007616ec13996530ef61d040438742807b153c00d8033007a034c41787ef005a01ac0254097893e1422025c01b006600b4a46804b17950246013902125364ba2025c145003500f63b481750e723b6c18f8a070a9e50a46f18bd51a6256846628e931a86056c41a817b05c500ce00d817508f21d9c97a889b106e00cc96687d3042e3a4c1a88edb007a153c09c8bab2ac61b2201ec17503120d52019c01b0122012c01e829f004e103c1438479006639b4055805b8c0a3fc420f867d207100f614f8027007a029c24f8bb28097153c00d92f511221fbc3b381750e720a7c02d860f018e012c019896926ae186414b82590501012e02d803d853e009c24f87670036012c0ba860f03ee51d497a88950c2e03cc048829f004e27dc289803c80b70244025801b25ea225445c889311a605d439c829f004e027c05580a50066127c6748ceb0f5a0a346fd85c70b86016c3b387350c3648f4289849f19ca27d44fb894b2a4234fa048c01b25ea225430b876702ea1ce4048404b8ece006c0ba87390096129404b8ce90c76502c05380ed0249025e14f802720424ba404b85f1093e1132025c01b25ea225430b876702ea1ce402580918c76502c1de827b00661534016404b853e009c289831d004a05d439c804b19ca25fc0ad869d0f5e563c0b583e50122092c124895c81230a4c47c82952b1e092c10380e1114e01b650c85c080970a7c013831d004a006c0ba847920424ba404b85f100ba092c1248eab093e318430280ab09ba3a2a00dc04b053e006c013404b80960a7c013806d0a3e153c05d406d853e009c28f806d259a085c161406d809605d439c829f004e128c28f806d0de61be42a7835b07be1bf432e86030dc6502c9a785a3093e00ca036c29f004e147c224806d08aa1adc35f840f110d01b614f8513004d012e48a8175053e009c20786bf0d6e147c289844908aa221c18e8767053e009c28f86f307820f7c0128de30cba4534048401b82ea1ce4207844b0d8a1da428f85130af2145c18f815b1c5a163c51780d30036012c4188835005e01b443e88d310da1e4ca31967d0c9616641e240a1a66601ea039c76700f64b3431d8b3880d70a7c6a4902080930a84963402d805a0a7c0138521013500b614f8027081e02cc03e802d014e028405780490a3e144c22586c50af2145c0ad858f0036012c07b4049805a02cc14f80270a3e144c03580a7053e009c207844908aa1afc35b8886805b0a7c01380b300fa00b437d80730a3e144c05d809f0156016c284806b07ba25844b18bbb176a01243d695030b8e34fca3c85f90b86548205dc4a3042e11f2039c29f004e02cc03e802d0df6147c289801108ea1c7c4b98bb912ea1c645e7809f00b60f741d6858f145e01cc02488310b6616642fc887d041102ce0ba829f000e005c03b80bb004a0e3c059830f06321bc40538b95090e073a05dc29f002e092c3ea82e100aa1d12059c6f9080e1c4c240409b80f6029c57892cd15d101de02e8027081e0a1c23c800f018201bc016809b21be00ac279807729e5026e060805d001e01bc0168027081e0a1c2cb809b016640ec0f484f313ca549c70d40b38136017400780c100de09e400b85bd004e435c85e8293016605d40bd807704821d142fb8e6f251502ce22c85970182103c1f48da7083e436a04dc00f0b2e0174060806f005a009c207828729e601dc279809b11da106c86c409b801e1b0486d84e121c101de02e800f018201bc00b85bd02ea05ec04d874480df009c1438479204e3fa4a788261203a1084811401780ba0a1c23c801729e6052c1cb8e0d001e01bc8138fe9002a4072037c017072e3834007814b29e6009401382870056180c091831906360f4429281fe805711e449b4017804e572c03b802b004e373c00b402b80ee009c00795cb1b9e00ac037809b80ce17da03bc24b05c20154a8682ef004e4bdc515806fa3921bcc2478ea1140d019e0b5815701c205ba015c0c100ba) (ReplayFast.packedGroup 6 0x92016c027053d00ae0158149005608f425b83bb0e82103c016813d11e500b611e818b02c612dc0ef840f059601041dd873d0b9605d4a76858911f600b4ae782c903d63c1451e822b1a72114426d8479081e00bc005803313aa1dd43608a1f1e82089482140338066003c8bd818704f63f1413d82fd044a482a019c6c1011500be2b7891f192600bc13d90f724263f24a95812d239a0bf2017d04d1e8a105c81a402d881e010426e82f2805708f41dd87410e7a103c02085cb053200ac0c581df02c600b401794ed0b12288c16280b0805f4ac44b78025081e12741158db308ca0d346c98084805b103c0f0402b881e137c02040298eb618040ac401b88f2003c060802b204d003626f8035053e02bc006801705f201f426e805d0a4211e42078241005200bc019922f005a014400d90171fce406480d839305c216642da85f90c060cac7ff8a43101500be502809b005d00a614f8017000e017435c803d005a0d447068bad016209241258028807b405c7f3901b0b3207a2006c51f09ba02bc26f8521006a0a7c0068351005a006c1c18091007a00cc039403d806a0a7c29084df015e137400683510036092c1708055005a01741438479081e281c03e90171fce40647ff802f2036166412194f10b6a17e432682a9007a27fc44e401b815e00d4016852100361374aed829f000e137c02e840f004a013c12c827d0fe21fd43f987bd112e1f344198053224e4cfc01793971771014e97a801a809f0a7c14b80c7008a31ec893400d84820a7c003847900a202c44c2804f001a00941b3837307fe00cc574400d8de209241258de3057a0aec795886704ce024c00685c10b25013e00d829f2b42013c3b3827b012218ec314404f809e0a7c048891080a300b4021c29f00ba01dc805402f88f201f480d90171fce00bc2ce9018805f0a7c14381e909e600bc0e840358a4200d200fc025003e53cc2b782cf20e6414c837911b1e9100d626e84df0a3e00440298767009600d401d8721081e02c415084db099215ac449881100a201a41f380250086018c06085f7050e05ec030406985320184034955f16d64f2c245406996f64f2c23e405188f21ba43b387210ad6224c40881eb01620a8414c805106e60de401283e700d601a42b7807901023f643ba8fdb1fa5020605381ff2abe12aa03cc47923ad01a61b98c93037e05ec034406b80f64f2c584406982063d1404c8f3880a303042fb817b0141012e21084dd09be00d4058803b0022014c0f5851f006a11e4374804504b21d9c2898721081e01f417c804b025a0a646d98a3d2a8e544c2a9856b093e223c20f925b10ca0144007900b219a02548b2916722d60314121864b0789014605293bd138a1c1413d80e916b201442ee404b88f2020a01ac0110a3e014c0f5803b081e0d441bd837f09ba012c19c84df008a1d9c390856b11221fbc23c802529e604b401a806b0a7e01a416d82991ee607ec0bd83d080d3009423c856f03ea1b0414c80691e8e09e479640699f360c3c0fd823f04f2414201ac479025a07f4142803507b201a416d81f520be1e3c7ab406988f205c487b878f1f91012e26f805306f6137401294f30a3e00441bf876706a200ec39081eb081e0a64264856b177e22442a987ef08a201a4040831d010e0c3c12c804b00f209f2040c76727ca035c4d981970d31014e28f8053097a1374029876f08f202041c4824b083e13aa040c02509ba00ec00880530a42020404f81370ece1cb444887ef0f8e15042a580b7063a110414286050a1202b468f4081813e0112029c053002200ec29087210c06020475080890532256a044c0530022020475093cb007602445b68981012d0206008803b0a421c8402986032816147c3b38513010202441e084a108fa10e431986e3011102062f0870f085d014e008803b0a421c8428980d900a60fc403d865302b6066404085dd03021d92040c7670ca6453424f83d680a7004406c92f52796029c4478c7b24b6033c0298091180202443b3914d093e020206cc03b0532035e0db842c81a712849e58b6c8103330c60f93ff07ad004628f801080b70dfc2de401181a600440cc839d0532144c290832f01022c142f28c29014e056c190829901a61794053803b08f2103cb0280cf093e39b402d8c1a8103144c14c801101a61484197836101ae00ec23c825b01b6020406680d90ba2127c73686af0a2a18147fd9027078e06bc4e583b481b74e1403d40818c42096c0cc8361051e02043fc8153193e208418282a10665004606b80d300220a64663866d198a2ff411187610c42033431384a881af034c008851308f2148406b832f053230c469984031a762d940ad80db080630c40668621014e07ac23c80dd004a0f9c65183171af2402c12c808109be06f417c40dd86e60c7480540db82b6029c1bd802504424ecc3df40d3802200ec23c8bd701a62ea406bc4dd0dd1034e01d847505322de406686210a262f3c0088bd704b6148428f8af117aa109c0ad87610c4e020428481a50a8a2f4a061c62107421d6c37181c327fd0046008803b08ea0a645bc80cd0c42180c3ad8513179e148428f8af117aa109c313850901121b8429f8bd281131a7431083a107f500460088521065d004614c8603018602242f280d306f200ec23c845100220a0c73690270cda0dec26e921b0049)))) (q (q (ReplayFast.packedGroup 6 0x13c01480130dfe01140108053004a0a7c3b88a27077606d41008063039a0094022802100b60ddc238851f02320d2a031d6db0c65016e01086b90015014e014801300421ae46e7800a809f00a400980210b6e0a7a009c045053e00a400486b90ee2016c51385b707761d9c5be8b090406002c219800d17ee37349d38024801300a40048012805301e460580110bca013c1a8837d06fe2de461894b9005230b429f8c1a809f018c03c8c0b002207ac2f28479009e2de4053902706e60de40128083017a014a031c0791816180c302808300a6152c60d404f80f2302c00881eb08f209d40a6854d0a9e13a42a180250392306c88b8c3106ea368a009cc2f009e004a029c01318610116008829e802701ac0294011802201cc009945d00c6391c11e80250a6201a42f28b79185e029c0438bf3008a0c44151800d03224284a028ffe810f059c144818a808b004c039801100c614c40348c15185e1734a2e85cb0396391c0128bf306220a8c0228723058244d2034c009009d018ea2e807b160a027457140138022004c01d938d0225004e008801300f62c145848ea115c5004e009800b0a4a014c617401380e61ae40048761186217945bc8223014e180c475401180c6004c61880630026020c61785e500e6004460a85cd0692153c18e8b79004a0d841c4800e8023018c0098083185e51745bc806900220e24012831d024e549c17c401180e6004ca2e8b7906c2179405380111baa408a034c073002651745bc83610022018c0418c2f1402004ca2e8b7900c6020c617838900d1020e35c8c310d0e002c00886d8802705d400986b90106002a009c0090026014a041c083006a0cc2041c063006a1b64759800517ee0c3c0b4406382ea01cc1ce86ff0dc611e43ad860306c6018c010822d269e1ae43b8800b081e079c00686d91d664a2434286db0cce1a5c22d88e911be11c46e688970376187c30e808307ba021c1ca80d5001d021e11c8a0d087e151ca278c2081074bd42fe406380e60d8c3ad86e302ea0e7403186b90ee2002c0f380110db23acc36d8c290cce2fcc34b845b11ca237c40881bb0c3e308c0418b792cfe009422993fa810717941b18029093e306a031c5e5045201cc1b18603185e018c5bc80a70052254460d8c23093e020c60a406380e60d8c30184790076018c1c391be80c7018c61740858b9a4832041c75b0b9a18f445a88c12915020647388b911ca234c2e6863880e702045ff807317f902060408083180102060408bfb17fa1b1c35c80608103020c0408c008107020c2488b6c810716f41a88bfd26661b1a040c6c717fa15347508b6c80a70084619404f853e004c02780530b964e0c5bd401380e6004c2a78b7a8027013c5838013004a049c1af401380e60b2c02786ff0a963074302801280f30eac14f407380120a7a035c009009e0084607821716121f4c966831517ee0db40b68b7c80d30094024c127063a01a2004c04f004201243b1806b16fa029c0048b0928a63c0c63d8893112222540be81f70f7a1f1c30b800d0442009400283171a9e2fdc1f38c00801308f40248021009e01ac5be80a71336267411892f518f6130c4498891112a07cc0fb80c90196002443e88d30f8e22e43778c2b0d3a1fac27c80730a4209442e695190d8600ac1f6863d0c361674a9081b280e70014ad69237004a0c445fb406b8042012401d806b271a2c22035c03b00c60124010803b00d60534b2982a70e7e1d045fb8307285205ac18582492b9e03fc15c81dd1d121534046821a80d70e1c031c5a70049012e1c38024809301240128e4701f201240128763009e012c18b8389254a080c72d876f08f21a4c2a586e90e4a261473695751a820c2c7818ff9001a2fba025c049004a0e2495282031c8e1d8c0278183000a012c17d82a717dd01263b1804f00920c742a7806306e64f92034c00509be0be2031c31d069201445b84049809e018c024811315c5012623785cb07d60d445b692f5111e207c024854116ed01260d286eb280e0cd40248b6a80c7013c09580f8809f132c010860b009e0a7c23c854f0c66054444887c711261ef4012837300d2018c2e591bf00f605dc18e939680c7153c319876106fe1b1c8a6806280d3132c010860b0a9e18cc0a888951172003429c85cd0c7a1814031c54b0bf9013e26587610042182c0278633053e11e42a586930bfa1ba48a686c6809f396c14f402188f20084301829f009e018c01d8387237e0d8c363827507ce2f441894063878218ca027c02109960a7c3018479004a19bc1ba804f0f0218ca027c03b004a132c90680050b9a0c7429c870300f50086010804f00c2153460e40618016103c30182310ca245742b480ab02aa4c5c032861b0c3a224406483630b32173c3f780f5115d013e14f8021009e014e0a1803b0321013e0108113009e00ec002404f8c06514c44a88b9112223043ae863d0c7e1b04398870680433a845bd804f16e200841a8837506c600945b695cb13e62b8c1538b6a80434bd401080250cde224444a88c111723cea010c021009e2dc4118875d2b962b8ca29888f112a22e479e80510d821af418b8b6b07ce2db437183650c6a156a028c00d0009013e3ae84ec80432dbc0108b710b9a354a010cb6f042e2b8c37f95cb00424b3201ec231045a01ea019c7610ed21d9c67b402f85e2) (q (ReplayFast.packedGroup 6 0x7c02380610a9e01dc01b808917563b4413d86b480c300940548479008e005c033805f140e1bcc24784ff00c2153463040678152017423c802d003e0224033806d07ca106c006c00d0e7201d40458b33016e01ec00780c1093e180c31b863500de2d645b280ef1c61022e7b584b480eb006c4e38b32804b0094016406d80aa020c045806900ea026447c80a1011e01b404a4045850e0112013c28701ad00260138008802f005c004405d80ba0022012cdcf0049019e00480670049004e1438012814f0a1c069407780ee0022043c2cb010d01be0378008814b02ec01240a3850e07ba050c2070049027e16582b2813b0b2c0e7409b8596273a04cc8850011025e14381ca812b229c004409385962f82048c2871a81023e0708008811b0a1ca50408b8e520022044c9f30049020e0b5802480fb594c012407985961be203ad58f004901ce723802480e30ba4012406b85ce0092034c24b0049018e177802480b30bb4012405584920092029c6830049010e81191a505be46fa01fd00b001e45c416f9164803f003400f8331007e0014021854f0df2001c0e74043804a06449c6950d0b06010c09892c70171010e8498191053e171414b849726f500fe00f8331053e0e3412582ed05c201540c88005006f1bcc00391c8803f003401f82cb072e0a7ca798423003e1b643cf953b003200dc08a9123000a0b2c9c680431c0a191c1364043893e01d201bc6850db2014c0fc9222803f00fc16594f308460e5c9c68391053e0d443b98059022a0a541498265148a04ec16580050df2007c055803700850166165839703720a7c810841508a2078c81094f3000a2c64a1481ed2b9e047a01fc00d004a0a7c170824b00aa0bbc17683510db2064401f8f7108460f9402c80b7093e02dc2a6806309fe0f4435a405980d20164002403f804a0bb40c882ef0db20a7c170824b00aa017401f406994521d14002403f853e0f7405b803f00d20e0420d90490b6101a60d8800480c701ec5798b671682028c5ab405386624a247214047801a00b2022c175053e01140204033a54a2614afd40298ec21884b27401585320112003c1b91baa001a000c2990001001e0148007014e11e40dc8033053e0a1c00b90191fce01f480b80150b624032019c053001a001c05381b90532000400481751452549c36c86b500660edc1fb80eb022d00ce0038053001a029c81183791dd234ea014c033053200cc02980a70052127c003800d044606e400480cd275e18843d193f7000200fc92d81752a4e545493c80630db21ad412c8b3106a500ce0038053001a029c014849f007e549c36c803302420d7c023819519f2063466f4063800e06e42a9403f9452064405b402980a606e47a74007800e014c00680290046029c0318351053e00dc02182ed29e6108c1f286b50db2088c7b28ce9122a34a2003c053001a00a401180a700c60d4414f803700860bb4a7984230372001c1c787772a1a00fc36c90211d3a03940d193332121010e00686b50db2064451480b71682523424f8b56804700a40318053001a029c2de8023053e06e401b80430d6a28a40c88324804706e423c80a700a6018c01483690b7a0a7c00681210046010c35a836d06be33da011c0232d9900a60148389004a014c14c8013024e00241a880a704461f2c0c2402980c611e4374805300d201ac1b08373004a391c5978299005101ae2de800d0b9628040508b6280d3018c3b784790e4a1ba4029800d081e029c0dc8069001e05d425a8299214254546a083e1056235e2034c06308f21dbc4c285bd0dd2014c00680a706c20eec14c820300120c2c0028ee9098d018e029800d014e11e40dc952700c60a640098a290e2259c43db8005096a09dc4e3406380a60034a938191014e0a7c01b8a29016e0f74029800d2a4e0644053829f006e28a405b82230846127c1f28f6516aa0e9c59c405b85320022029c23500161d840138009014e088c9d780530f5622f4b364053804e00241b893b6808b0a7c009c0130002172c29283eb0396391c28d823d001a064415f90a101be53cc9dc85a50afe1d52009c0f90003000403d80090026188403d80cd016e2d943ad86030a9a4e54578402980f60024009c03d28a10006292801303d60004014804517ae100c69d80a7001a0644a9386b4808b00a40048621001a0644a9380450af21b5c65640458c06003423c84fe8053050c13a4001802600240148479081e00343018191279600148788fc1000203f49064029847a00340c8923725064f2c06883bb17a21362009c009002600a40048045001a06449c692372a4e0d4c9e580d701a20d845004045a796194a014c009002600a4006938d0782034a014c72b0011004e196851b08f200a4009866d001a180c0c8938d2142023c5d44013805201140098ca12bae030a027d5cb0049004e006825b01864e34009869f17a90116ae587468053100c6998ca3198e03340b093ff001a1ffc9c6807117ad008611e833703bd004e93c93f3171d00466e6802480130a7c0098029002200241be837f06f61ae4012802116fa1d9c298800b001a2c240f38eb3024e30ac2728bf6804300242988021002600441be83510052028457140218022004c1bd802506fa00243b8802900b6562428f86ad000a0c3c5b58ea10c25004e014801300420114227829e808b) (ReplayFast.packedGroup 5 0x6741f5800d000e00ec005800927962f045d489332cd900460068003001619bc3ac8375000e00ec00493cb0c062f0404080290e5e116a007c30f00090006000800c8007003402d84790036007400187d502520034039807b0ede00e4052800f0056004485095271ff202443924011896a008c045400f801611f433c840f06c2003c8df80c121b600b41fc4003801a016c00d801d0006009403d4003801a11e400d801d00b6007c0088005045a00ac18b800307b6003402589ed0c060f5c01b84aa8007001418b80030c060034255818f0c2a194c03583610969000e002806300fe01640014011801a016c0058013045a00444a984a6804709dc04687b6803f007c006807300f600e437f80bf08f2001418b80230a05007e006847900ae00442bc801f0a3a004c015c02f0009007e23c8084803b003400d805b003e00740068013000e4f2c015402d800a12d486d806b05ee44f2001c40502f6000c7df8f610f123f0a015c00d000a11e4015812900722f5418b8023173500ae0028479005600b40198317005e065401b8603194500de006807d0e7e020c30a830b1d2e01ac05a81dc805f13fc01789c68067003400284791a76180c4e391bf00d60d8c1898cc4805b00340138bd50e560c5c5d4818f173500ae00684790096018c0138bd50c0613fa00ec00d003e016c00d93cb003900960c8805900890076006800b000e11e4012801d0082005c5a4812901461734301920c803b0034025801d0072098a012c00d0016006409489070061008e01980710c29007e008801b801a016c01a803b00161ae400d801f00e600c4015807f003a025c96380d1004a008c113872b0941009623c80570cda17342bb401f801a00d400586b90076149c00b9429084e007c011c00b0c4227b4a8c85590a9600c200fc00b08f2147428183170b9a4664115854b00ad006e006803500161ae401d805b000e006400b807300620674015801d279647e200cc00700164f2c4838bc0802f01ec00380b2801b11e402380a9002e0034016801f25064e340c896d12a4e428400c898526a62f44953809b00ee00fa00cd0a1002e5b440068cb50086003a00bc00d009e00b2006c0a9004a011c16e96d1001a00b400f805d000a01e4011860306ea006a006c0252da2011c16e80a90db20cc4944802d003e108c1f280050b5615d400c9527009a5b4400b81dd0866003407192c4804700dc2a78023013900de04f9120804b0094028802c804b009423c802d0152007c034805500c201c402f854f00a600dc12e80950345017e03895270cce02a402e8739002e0774182805f140e01942474061804a02a402e8479005a))) (q (ReplayFast.packedGroup 4 0x6c002400980260014009800b0002000c18e807b271a002c0048001002a00440064013801a00ec00184df00161ae400480010026006400d801d00f608f42e583eb012e021c00f896f012600840118649042a19b2011c5670005008628182150ac1007e006803b00160024001845d08ea029c467848a803b003401d80010026006400d800b0006109c024845d0fbe11d200dc00d001600240008003063a0c4403d823d07d6021c2818561042a122a00cc00d0076002c004801582fa100c10a80268027002c00186ff06ea19bc3018013069e17340184013801a00ec008c00b0002000c18e831100f6008428183c10915000600680010022001e01a80030b4e001a007c175000f00540064001801a004401a800300b6004c007800d00b6001c0008019003651749e58bd480374f2c69d4019801a004402d8001006a3acc19893cb19450006006805b001a180c3ad86ff002200d40668621000208a4313801788f2000c00290f12da23f0412f91e4802300340088019047a005c003800b0012000c00293cb0622006ca2e83eb010e2e6a00dc00d17ae328c0a184d68033003400b800b0d72002400c945d0516241c05140178dfe005c0184019800e002400c80b2802f000c005866f00121734014872f1e610046006803b0012001c00c80170022) (q (ReplayFast.packedGroup 2 0x1c0068009006a0014004800f001a002401a8001000601ec187805b00221d9c01e89ed002e180c009945d00165b4421183e5268a2254435833126ea143c24f85d88027003400480350002129c75984aa802300340048035000215e475985028017003400480350002122c759847c80130034009800928ba) (ReplayFast.packedGroup 0 0xd0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35902 : (runProg 6 (evenMask 217) (s35902,get4 s35902 0) p35902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h56 h82 h84 h86 h88 h104 h106 h110 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,Z6960,(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R Z4540 u112 112),(R Z7810 u44 44),(R u79 Z742 79)⟩,⟨Z1808,Z5453,Z1808,Z1808⟩,⟨(R u56 Z2767 56),(R Z6234 u83 83),(R u56 Z2767 56),(R u56 Z2767 56)⟩⟩,⟨⟨(R u1 Z207 1),Z3724,(R (R Z7115 u92 92) u116 116),(R u1 Z207 1)⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),Z4803,(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨Z1969,Z5600,Z1969,Z1969⟩,⟨(R u106 Z2997 106),(R (R Z6484 u92 92) u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3922,(R Z7418 u44 44),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1366,Z4957,Z1366,Z1366⟩,⟨Z2223,Z5759,Z2223,Z2223⟩,⟨Z3182,Z6667,Z3182,Z3182⟩⟩,⟨⟨(R Z589 u44 44),Z4320,(R (R Z7655 u44 44) u92 92),(R Z589 u44 44)⟩,⟨Z1532,Z5103,Z1532,Z1532⟩,⟨(R u113 Z2526 113),(R (R Z6018 u68 68) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R (R Z6815 u68 68) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,Z6984,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4613,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1855 104),Z5483,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z6282 u83 83) u116 116),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R u22 Z255 22),Z3771,Z7139,(R u22 Z255 22)⟩,⟨Z1235,Z4828,Z1235,Z1235⟩,⟨(R u104 Z2060 104),(R Z5648 u112 112),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u63 Z3030 63),(R Z6516 u44 44),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z459,Z4016,(R Z7458 u116 116),Z459⟩,⟨(R Z1415 u20 20),Z4981,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u106 Z2283 106),(R Z5812 u112 112),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u110 Z3222 110),(R Z6704 u116 116),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u15 Z632 15),Z4372,Z7689,(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5127,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6055 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R (R Z6834 u44 44) u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,Z7015,(R u65 Z70 65)⟩,⟨(R Z810 u112 112),(R Z4716 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1901,Z5521,Z1901,Z1901⟩,⟨(R u56 (R (R Z2884 u24 24) u40 40) 56),(R Z6338 u116 116),(R u56 (R (R Z2884 u24 24) u40 40) 56),(R u56 (R (R Z2884 u24 24) u40 40) 56)⟩⟩,⟨⟨(R Z297 u86 86),Z3837,(R Z7298 u83 83),(R Z297 u86 86)⟩,⟨(R Z1282 u81 81),Z4858,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2108 u42 42),(R Z5676 u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,Z6562,Z3086,Z3086⟩⟩,⟨⟨Z497,Z4072,Z7587,Z497⟩,⟨Z1482,Z5010,Z1482,Z1482⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z5906 u92 92),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3250 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z692,Z4423,(R Z7726 u44 44),Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5153 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6095,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3437,(R (R Z6876 u44 44) u68 68),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3672,(R Z7067 u83 83),Z152⟩,⟨(R u22 Z1032 22),Z4750,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5557,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u113 Z2956 113),(R Z6452 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,(R Z7352 u83 83),(R u79 Z340 79)⟩,⟨(R u82 Z1319 82),Z4903,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u106 Z2176 106),Z5723,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3127 63),Z6608,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4145,(R Z7631 u116 116),(R u15 Z531 15)⟩,⟨(R u22 Z1508 22),Z5049,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5981 u68 68) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R (R (R Z6774 u44 44) u68 68) u83 83),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u110 Z715 110),Z4496,Z7757,(R u110 Z715 110)⟩,⟨(R u106 Z1755 106),Z5422,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2719 49),Z6135,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3503,Z6900,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3560,Z6970,(R u1 Z7 1)⟩,⟨(R u79 Z746 79),Z4556,(R (R Z7834 u44 44) u116 116),(R u79 Z746 79)⟩,⟨Z1814,Z5458,Z1814,Z1814⟩,⟨Z2787,(R (R Z6246 u83 83) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z225 65),Z3739,Z7120,(R u65 Z225 65)⟩,⟨Z1141,Z4812,Z1141,Z1141⟩,⟨Z1990,Z5607,Z1990,Z1990⟩,⟨Z3004,(R Z6492 u92 92),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z414 1),Z3954,(R Z7426 u92 92),(R u1 Z414 1)⟩,⟨(R Z1390 u92 92),Z4965,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2236,(R Z5779 u112 112),Z2236,Z2236⟩,⟨Z3199,Z6672,Z3199,Z3199⟩⟩,⟨⟨Z604,Z4332,(R (R Z7662 u44 44) u92 92),Z604⟩,⟨Z1539,Z5107,Z1539,Z1539⟩,⟨(R u113 Z2531 113),(R Z6023 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3331,(R (R Z6819 u68 68) u92 92),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3596,Z6991,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z763 15),Z4628,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1874,(R Z5495 u112 112),Z1874,Z1874⟩,⟨(R u127 Z2846 127),(R Z6290 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z262,Z3794,(R Z7149 u116 116),Z262⟩,⟨Z1242,Z4838,Z1242,Z1242⟩,⟨(R (R u104 Z2079 104) u120 120),Z5654,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u127 Z3049 127),Z6535,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z480,(R Z4033 u112 112),(R Z7486 u116 116),Z480⟩,⟨(R Z1420 u20 20),Z4989,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2295,(R Z5833 u112 112),Z2295,Z2295⟩,⟨(R u63 Z3233 63),Z6711,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4380,Z7695,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5134 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z6063,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R Z6840 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R Z7030 u44 44),(R u1 Z91 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z4733,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1919,Z5532,Z1919,Z1919⟩,⟨(R u49 Z2917 49),Z6347,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3848,(R Z7330 u83 83),(R u15 Z302 15)⟩,⟨(R Z1287 u81 81),Z4867,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z5707,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R Z3095 u44 44),Z6567,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u106 Z501 106),Z4085,Z7595,(R u106 Z501 106)⟩,⟨Z1495,(R Z5017 u112 112),Z1495,Z1495⟩,⟨(R u110 Z2384 110),(R Z5954 u68 68),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3254 127),(R Z6735 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4436,Z7733,(R Z696 u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5163,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2659 56),(R Z6108 u83 83),(R u56 Z2659 56),(R u56 Z2659 56)⟩,⟨Z3454,(R Z6883 u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3683,(R Z7079 u116 116),(R Z162 u20 20)⟩,⟨Z1065,Z4756,Z1065,Z1065⟩,⟨(R u104 Z1953 104),(R Z5573 u112 112),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2966,(R Z6458 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z346 79),Z3878,(R Z7361 u83 83),(R u79 Z346 79)⟩,⟨(R u82 Z1323 82),Z4910,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5730,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u63 Z3138 63),(R Z6620 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4153,(R Z7635 u92 92),(R u79 Z545 79)⟩,⟨Z1512,Z5088,Z1512,Z1512⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z5988 u68 68),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z6783 u68 68),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4513,(R Z7766 u116 116),(R u15 Z726 15)⟩,⟨Z1771,Z5430,Z1771,Z1771⟩,⟨(R u113 Z2733 113),Z6146,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3519,(R Z6921 u83 83),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R Z6974 u92 92),(R u1 Z15 1)⟩,⟨(R u79 Z750 79),Z4588,(R Z7848 u44 44),(R u79 Z750 79)⟩,⟨Z1821,Z5464,Z1821,Z1821⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z6254 u83 83),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,Z7127,(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),Z4816,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2001 u40 40),Z5615,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3009,Z6499,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z426 1),Z3992,(R Z7433 u92 92),(R u1 Z426 1)⟩,⟨Z1398,Z4969,Z1398,Z1398⟩,⟨Z2241,Z5790,Z2241,Z2241⟩,⟨(R Z3203 u46 46),(R Z6682 u44 44),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4352,(R Z7676 u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R Z1548 u86 86),Z5114,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2537 113),(R Z6028 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3341,(R (R (R Z6824 u44 44) u68 68) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z6998 u116 116),(R u1 Z39 1)⟩,⟨(R u15 Z767 15),Z4648,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1886,(R Z5505 u112 112),Z1886,Z1886⟩,⟨(R u127 Z2852 127),Z6308,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z269,Z3823,(R Z7165 u44 44),Z269⟩,⟨Z1259,Z4847,Z1259,Z1259⟩,⟨Z2083,Z5661,Z2083,Z2083⟩,⟨(R u127 Z3061 127),Z6540,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4047,(R Z7568 u92 92),(R Z484 u42 42)⟩,⟨Z1465,Z5000,Z1465,Z1465⟩,⟨(R Z2317 u46 46),(R Z5858 u112 112),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3238 63),(R Z6716 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4400,Z7703,(R u79 Z658 79)⟩,⟨Z1629,Z5139,Z1629,Z1629⟩,⟨(R u49 Z2595 49),Z6079,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,(R Z6847 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R Z7053 u83 83),(R u1 Z103 1)⟩,⟨Z937,Z4739,Z937,Z937⟩,⟨Z1924,Z5537,Z1924,Z1924⟩,⟨(R u49 Z2930 49),Z6412,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3859,(R (R (R Z7338 u44 44) u83 83) u92 92),(R u15 Z314 15)⟩,⟨Z1294,(R Z4879 u112 112),Z1294,Z1294⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5712,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3109,(R Z6582 u44 44),Z3109,Z3109⟩⟩,⟨⟨Z506,Z4104,(R Z7607 u44 44),Z506⟩,⟨Z1500,Z5027,Z1500,Z1500⟩,⟨(R u110 Z2394 110),(R Z5959 u68 68),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3258 127),(R Z6739 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z705,(R Z4456 u112 112),Z7739,Z705⟩,⟨Z1724,Z5182,Z1724,Z1724⟩,⟨Z2700,(R Z6121 u92 92),Z2700,Z2700⟩,⟨Z3460,Z6890,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3697,(R Z7102 u44 44),(R Z166 u20 20)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4760,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1960,(R Z5582 u112 112),Z1960,Z1960⟩,⟨(R Z2986 u42 42),(R Z6470 u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z364,Z3882,(R (R Z7390 u44 44) u83 83),Z364⟩,⟨(R u82 Z1334 82),(R Z4917 u112 112),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2189,Z5742,Z2189,Z2189⟩,⟨(R u127 Z3154 127),Z6628,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4172,(R Z7641 u92 92),(R u79 Z557 79)⟩,⟨Z1516,Z5092,Z1516,Z1516⟩,⟨(R u49 Z2511 49),(R Z5995 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3297 127),(R Z6791 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4519,Z7775,(R u15 Z731 15)⟩,⟨Z1783,Z5437,Z1783,Z1783⟩,⟨(R u113 Z2745 113),(R Z6151 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3530,(R Z6930 u83 83),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R Z6980 u92 92),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z4604,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5472,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2806,(R Z6264 u83 83),Z2806,Z2806⟩⟩,⟨⟨Z244,Z3763,(R Z7134 u116 116),Z244⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4822 u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u104 Z2009 104),Z5624,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3019 63),Z6510,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4005,Z7445,(R u65 Z440 65)⟩,⟨Z1406,Z4977,Z1406,Z1406⟩,⟨Z2276,(R Z5803 u112 112),Z2276,Z2276⟩,⟨Z3214,(R Z6687 u44 44),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z621 15),Z4364,(R (R Z7685 u92 92) u116 116),(R u15 Z621 15)⟩,⟨Z1553,Z5118,Z1553,Z1553⟩,⟨(R u49 Z2543 49),(R Z6038 u83 83),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3355,(R Z6829 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7007,(R u65 Z66 65)⟩,⟨(R u79 Z787 79),Z4692,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1894,Z5512,Z1894,Z1894⟩,⟨(R u56 (R Z2880 u40 40) 56),Z6326,(R u56 (R Z2880 u40 40) 56),(R u56 (R Z2880 u40 40) 56)⟩⟩,⟨⟨Z291,Z3829,Z7172,Z291⟩,⟨Z1265,Z4851,Z1265,Z1265⟩,⟨Z2102,(R Z5668 u112 112),Z2102,Z2102⟩,⟨Z3071,(R Z6552 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z489 106),Z4061,(R Z7577 u92 92),(R u106 Z489 106)⟩,⟨Z1478,Z5004,Z1478,Z1478⟩,⟨(R u110 Z2328 110),Z5868,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3244 63),(R Z6721 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,(R Z4408 u112 112),Z7711,Z671⟩,⟨(R u88 Z1647 88),(R Z5144 u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2609 49),(R Z6090 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,(R (R Z6858 u44 44) u68 68),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3665,(R Z7058 u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1023,Z4743,Z1023,Z1023⟩,⟨Z1943,Z5542,Z1943,Z1943⟩,⟨(R u113 Z2943 113),Z6442,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R Z7344 u83 83),(R u15 Z320 15)⟩,⟨Z1301,Z4893,Z1301,Z1301⟩,⟨(R u106 Z2172 106),Z5717,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3121 u92 92) u116 116),Z6595,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4132,(R Z7620 u116 116),(R u15 Z518 15)⟩,⟨Z1504,Z5035,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5970 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6747 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z709,Z4476,(R Z7745 u116 116),Z709⟩,⟨(R Z1736 u42 42),Z5192,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2712 49),Z6128,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3465,Z6895,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3716,(R Z7107 u92 92),(R u1 Z199 1)⟩,⟨(R u22 Z1086 22),Z4767,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u110 (R u104 Z1964 104) 110),(R Z5594 u112 112),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨(R Z2990 u42 42),(R (R Z6475 u44 44) u92 92),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3894,(R Z7411 u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨Z1349,Z4953,Z1349,Z1349⟩,⟨(R Z2212 u44 44),(R Z5749 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),(R Z6662 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z576,Z4184,(R (R Z7647 u44 44) u92 92),Z576⟩,⟨(R u22 Z1520 22),(R Z5098 u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2518 49),(R Z6008 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,(R Z6808 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z736 15),Z4524,(R Z7795 u116 116),(R u15 Z736 15)⟩,⟨Z1789,Z5443,Z1789,Z1789⟩,⟨(R u56 (R u22 Z2757 22) 56),Z6162,(R u56 (R u22 Z2757 22) 56),(R u56 (R u22 Z2757 22) 56)⟩,⟨Z3538,(R Z6941 u44 44),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,Z6961,(R u1 Z4 1)⟩,⟨(R u79 Z743 79),Z4548,(R Z7815 u116 116),(R u79 Z743 79)⟩,⟨Z1810,Z5454,Z1810,Z1810⟩,⟨(R u56 (R u22 Z2768 22) 56),(R Z6236 u83 83),(R u56 (R u22 Z2768 22) 56),(R u56 (R u22 Z2768 22) 56)⟩⟩,⟨⟨(R u1 Z212 1),Z3733,(R Z7116 u92 92),(R u1 Z212 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4804,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u110 Z1970 110),Z5603,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2998,(R Z6486 u92 92),Z2998,Z2998⟩⟩,⟨⟨Z406,Z3930,Z7422,Z406⟩,⟨Z1367,Z4960,Z1367,Z1367⟩,⟨Z2224,Z5760,Z2224,Z2224⟩,⟨Z3188,Z6668,Z3188,Z3188⟩⟩,⟨⟨(R Z590 u44 44),Z4324,(R (R Z7657 u92 92) u116 116),(R Z590 u44 44)⟩,⟨Z1533,Z5104,Z1533,Z1533⟩,⟨(R u113 Z2527 113),(R (R Z6019 u68 68) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z6816 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R Z6987 u44 44),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),Z4616,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5484 u112 112),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u63 Z2820 63),(R (R Z6284 u83 83) u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z258,Z3773,(R Z7142 u116 116),Z258⟩,⟨Z1236,(R Z4834 u112 112),Z1236,Z1236⟩,⟨(R u104 Z2063 104),(R Z5649 u112 112),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3035 63),(R Z6522 u116 116),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z460,Z4020,(R Z7463 u44 44),Z460⟩,⟨(R Z1416 u20 20),Z4982,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u106 Z2284 106),(R Z5813 u112 112),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u110 Z3223 110),(R Z6706 u116 116),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u15 Z633 15),Z4376,Z7691,(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5128,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6056 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R (R Z6836 u68 68) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3639,(R Z7024 u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4719 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z5522,Z1911,Z1911⟩,⟨(R u56 (R (R Z2885 u24 24) u40 40) 56),(R Z6340 u116 116),(R u56 (R (R Z2885 u24 24) u40 40) 56),(R u56 (R (R Z2885 u24 24) u40 40) 56)⟩⟩,⟨⟨(R Z298 u86 86),Z3842,(R (R Z7320 u83 83) u92 92),(R Z298 u86 86)⟩,⟨(R Z1283 u81 81),Z4859,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u106 Z2110 106),Z5679,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3092 u44 44),Z6563,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u106 Z498 106),Z4076,Z7588,(R u106 Z498 106)⟩,⟨Z1490,Z5011,Z1490,Z1490⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z5935 u44 44),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3251 127),(R Z6729 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4424,(R Z7730 u116 116),(R Z693 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5155,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 Z2652 56),Z6098,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3439,(R (R Z6877 u44 44) u68 68),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z154,Z3677,Z7069,Z154⟩,⟨Z1049,Z4753,Z1049,Z1049⟩,⟨(R (R Z1950 u40 40) u46 46),Z5558,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u113 Z2958 113),(R Z6454 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3875,(R Z7354 u83 83),(R u79 Z341 79)⟩,⟨Z1320,Z4906,Z1320,Z1320⟩,⟨(R u106 Z2177 106),Z5724,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 Z3128 63),(R Z6610 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4147,Z7632,(R u79 Z539 79)⟩,⟨(R u22 Z1509 22),(R Z5052 u112 112),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5982 u68 68) u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z6777 u68 68) u83 83),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4500 u112 112),(R (R Z7760 u44 44) u116 116),(R u110 Z716 110)⟩,⟨Z1761,Z5423,Z1761,Z1761⟩,⟨(R u113 Z2727 113),Z6136,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,(R Z6917 u83 83),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3561,(R Z6971 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),Z4572,(R Z7840 u116 116),(R u79 Z747 79)⟩,⟨Z1815,(R Z5460 u112 112),Z1815,Z1815⟩,⟨Z2796,(R (R Z6248 u83 83) u92 92),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z226 65),Z3741,(R Z7123 u44 44),(R u65 Z226 65)⟩,⟨Z1148,Z4813,Z1148,Z1148⟩,⟨Z1993,Z5608,Z1993,Z1993⟩,⟨(R u106 Z3005 106),Z6494,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3966,(R (R Z7429 u44 44) u92 92),(R u1 Z415 1)⟩,⟨(R (R Z1392 u83 83) u92 92),Z4966,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2237,(R Z5784 u112 112),Z2237,Z2237⟩,⟨(R Z3200 u46 46),(R (R Z6678 u44 44) u116 116),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4336,(R Z7665 u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1542,Z5110,Z1542,Z1542⟩,⟨(R u113 Z2532 113),(R Z6024 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3333,(R (R Z6820 u68 68) u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z6992,Z35⟩,⟨(R u15 Z764 15),Z4632,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1879,Z5498,Z1879,Z1879⟩,⟨(R u127 Z2847 127),(R Z6292 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u22 Z263 22),Z3797,Z7150,(R u22 Z263 22)⟩,⟨Z1254,Z4839,Z1254,Z1254⟩,⟨(R (R (R u104 Z2080 104) u112 112) u120 120),Z5655,(R (R (R u104 Z2080 104) u112 112) u120 120),(R (R (R u104 Z2080 104) u112 112) u120 120)⟩,⟨(R u127 Z3050 127),Z6537,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4036 u112 112),(R Z7487 u116 116),(R Z481 u42 42)⟩,⟨Z1447,Z4990,Z1447,Z1447⟩,⟨Z2312,(R Z5834 u112 112),Z2312,Z2312⟩,⟨(R u63 Z3234 63),Z6712,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4384,Z7696,(R u79 Z647 79)⟩,⟨Z1606,Z5136,Z1606,Z1606⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6067,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3397,(R (R Z6843 u44 44) u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R Z7034 u116 116),(R u1 Z92 1)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4736,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1920,Z5533,Z1920,Z1920⟩,⟨(R u49 Z2920 49),(R Z6404 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3849,(R Z7331 u83 83),(R u15 Z305 15)⟩,⟨Z1288,(R Z4872 u112 112),Z1288,Z1288⟩,⟨(R u106 Z2164 106),Z5708,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3096 u44 44),Z6568,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u106 Z503 106),Z4088,Z7596,(R u106 Z503 106)⟩,⟨Z1496,Z5019,Z1496,Z1496⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z5955 u68 68),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u127 Z3255 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z697 u46 46),Z4440,Z7735,(R Z697 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5168 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2661,Z6110,Z2661,Z2661⟩,⟨Z3455,(R Z6885 u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z163,Z3684,(R Z7095 u92 92),Z163⟩,⟨(R (R Z1070 u81 81) u86 86),Z4757,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u104 Z1954 104),Z5575,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2972,(R Z6460 u92 92),Z2972,Z2972⟩⟩,⟨⟨Z349,Z3879,(R (R Z7372 u44 44) u83 83),Z349⟩,⟨Z1324,Z4912,Z1324,Z1324⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5731,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u63 Z3140 63),Z6622,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4156,(R Z7637 u92 92),(R u79 Z550 79)⟩,⟨Z1513,Z5089,Z1513,Z1513⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5990 u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3274 63),(R Z6784 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4515,(R Z7767 u116 116),(R u15 Z727 15)⟩,⟨Z1772,Z5431,Z1772,Z1772⟩,⟨(R u113 Z2738 113),Z6147,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,(R Z6922 u83 83),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R Z6976 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4589,(R Z7852 u116 116),(R u79 Z751 79)⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨(R (R Z2803 u86 86) u120 120),(R Z6255 u83 83),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3760,Z7128,(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),Z4817,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2002 u40 40),Z5616,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3010 106),Z6500,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z429,Z3996,(R Z7439 u44 44),Z429⟩,⟨Z1400,Z4970,Z1400,Z1400⟩,⟨(R u106 Z2270 106),Z5791,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3210,(R Z6683 u44 44),Z3210,Z3210⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R Z4356 u112 112),(R (R (R Z7679 u44 44) u92 92) u116 116),(R (R Z616 u68 68) u92 92)⟩,⟨(R Z1550 u86 86),Z5115,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6030,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3351,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,Z6999,(R u1 Z40 1)⟩,⟨(R u15 Z768 15),Z4676,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1891,Z5508,Z1891,Z1891⟩,⟨(R Z2855 u120 120),Z6310,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z277,Z3826,(R Z7166 u44 44),Z277⟩,⟨Z1260,Z4848,Z1260,Z1260⟩,⟨Z2095,Z5662,Z2095,Z2095⟩,⟨(R u127 Z3062 127),Z6546,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4048,(R (R Z7573 u44 44) u92 92),(R Z485 u42 42)⟩,⟨Z1468,Z5001,Z1468,Z1468⟩,⟨(R Z2318 u46 46),(R Z5859 u112 112),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3239 63),(R Z6718 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4404,(R Z7707 u44 44),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),Z5140,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6082 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3413,(R (R Z6851 u44 44) u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R Z7055 u83 83),(R u1 Z104 1)⟩,⟨(R Z938 u20 20),Z4740,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1930,(R Z5538 u112 112),Z1930,Z1930⟩,⟨(R u49 Z2932 49),(R Z6430 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3860,(R (R Z7341 u83 83) u92 92),(R u15 Z315 15)⟩,⟨Z1295,Z4881,Z1295,Z1295⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z5713 u112 112),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R Z3118 u116 116),(R Z6583 u44 44),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z512,(R Z4108 u112 112),(R Z7609 u116 116),Z512⟩,⟨Z1501,Z5028,Z1501,Z1501⟩,⟨(R (R u110 Z2398 110) u112 112),(R Z5960 u68 68),(R (R u110 Z2398 110) u112 112),(R (R u110 Z2398 110) u112 112)⟩,⟨(R u127 Z3259 127),(R Z6740 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u110 Z706 110),Z4464,Z7740,(R u110 Z706 110)⟩,⟨(R Z1733 u42 42),(R Z5183 u112 112),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2701 49),(R Z6122 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3462,Z6891,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3699,(R Z7104 u116 116),(R Z167 u20 20)⟩,⟨(R Z1075 u81 81),Z4762,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u110 (R u104 Z1961 104) 110),(R Z5583 u112 112),(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨Z2987,(R Z6472 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3884,(R (R Z7395 u83 83) u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1337 u92 92),Z4919,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2203,(R Z5743 u112 112),Z2203,Z2203⟩,⟨(R u127 Z3162 127),(R Z6654 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z562,(R Z4173 u112 112),(R Z7642 u92 92),Z562⟩,⟨(R u22 Z1517 22),Z5093,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2514 49),(R Z5999 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z6792 u68 68),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z732 15),Z4520,(R (R Z7788 u44 44) u116 116),(R u15 Z732 15)⟩,⟨Z1786,(R Z5439 u112 112),Z1786,Z1786⟩,⟨Z2750,(R Z6152 u44 44),Z2750,Z2750⟩,⟨Z3531,(R Z6931 u83 83),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z6981 u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),(R Z4605 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z1845 104),(R Z5477 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 (R u56 Z2808 56) 63),(R Z6272 u83 83),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨Z247,Z3764,Z7135,Z247⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4824,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2010 104),(R Z5628 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3023 63),Z6512,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4007,(R Z7448 u44 44),(R u65 Z446 65)⟩,⟨Z1407,Z4978,Z1407,Z1407⟩,⟨Z2277,Z5805,Z2277,Z2277⟩,⟨(R u110 Z3217 110),(R Z6688 u44 44),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z622 15),Z4365,(R (R Z7686 u92 92) u116 116),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5123 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6040 u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R Z6830 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3632,(R Z7011 u44 44),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z789 79),(R Z4696 u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1896,(R Z5517 u112 112),Z1896,Z1896⟩,⟨(R u56 (R Z2881 u24 24) 56),(R Z6330 u44 44),(R u56 (R Z2881 u24 24) 56),(R u56 (R Z2881 u24 24) 56)⟩⟩,⟨⟨(R Z294 u86 86),Z3830,(R (R Z7295 u83 83) u92 92),(R Z294 u86 86)⟩,⟨Z1267,Z4853,Z1267,Z1267⟩,⟨(R Z2104 u42 42),Z5670,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3073,(R Z6558 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u106 Z492 106),Z4063,Z7578,(R u106 Z492 106)⟩,⟨Z1479,Z5006,Z1479,Z1479⟩,⟨(R u110 Z2329 110),(R Z5871 u112 112),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3247 63),(R Z6722 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z676,Z4413,(R Z7720 u116 116),Z676⟩,⟨(R Z1655 u92 92),Z5146,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2610 49),(R Z6091 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R Z6861 u68 68),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z146,Z3666,(R (R Z7063 u44 44) u83 83),Z146⟩,⟨(R u22 Z1025 22),Z4746,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5547 u112 112),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u113 Z2947 113),Z6444,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R (R Z7348 u44 44) u83 83),(R u79 Z328 79)⟩,⟨Z1304,(R Z4894 u112 112),Z1304,Z1304⟩,⟨(R u110 (R u106 Z2173 106) 110),Z5719,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R (R Z3122 u92 92) u116 116),Z6596,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z519 15),Z4136,(R (R Z7624 u44 44) u116 116),(R u15 Z519 15)⟩,⟨(R u22 Z1505 22),Z5045,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5972 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u56 Z3266 56) 63),(R (R Z6764 u68 68) u83 83),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨Z711,Z4480,Z7746,Z711⟩,⟨(R Z1737 u42 42),Z5418,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2713 49),Z6130,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3467,(R Z6896 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3718,(R Z7108 u92 92),(R u1 Z200 1)⟩,⟨(R u22 Z1096 22),Z4799,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u110 (R u104 Z1965 104) 110),Z5596,(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R Z2991 u42 42),(R (R Z6476 u44 44) u92 92),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3898,Z7412,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1355,Z4954,Z1355,Z1355⟩,⟨(R Z2214 u44 44),Z5752,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),(R Z6663 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,Z4185,(R (R Z7649 u92 92) u116 116),Z579⟩,⟨Z1527,Z5100,Z1527,Z1527⟩,⟨(R u49 Z2522 49),(R (R Z6010 u44 44) u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3320,(R Z6809 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z738 15),Z4532,Z7796,(R u15 Z738 15)⟩,⟨Z1791,Z5445,Z1791,Z1791⟩,⟨Z2761,Z6164,Z2761,Z2761⟩,⟨Z3539,Z6944,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,(R Z6968 u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z4552,(R Z7816 u116 116),(R u79 Z744 79)⟩,⟨Z1812,Z5455,Z1812,Z1812⟩,⟨(R u56 (R u22 Z2769 22) 56),(R Z6242 u83 83),(R u56 (R u22 Z2769 22) 56),(R u56 (R u22 Z2769 22) 56)⟩⟩,⟨⟨(R u1 Z213 1),Z3735,(R Z7117 u92 92),(R u1 Z213 1)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R Z4809 u112 112),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z1977,(R Z5604 u112 112),Z1977,Z1977⟩,⟨Z3002,(R Z6488 u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z408 1),Z3938,(R Z7423 u92 92),(R u1 Z408 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z4962 u112 112),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2229,(R Z5764 u112 112),Z2229,Z2229⟩,⟨Z3195,Z6670,Z3195,Z3195⟩⟩,⟨⟨(R Z591 u44 44),Z4328,(R Z7658 u92 92),(R Z591 u44 44)⟩,⟨Z1536,Z5105,Z1536,Z1536⟩,⟨(R u113 Z2528 113),(R (R Z6020 u68 68) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z6817 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R Z6989 u116 116),(R u65 Z30 65)⟩,⟨(R u15 Z761 15),Z4617,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z5486,Z1871,Z1871⟩,⟨(R u63 Z2821 63),(R Z6286 u83 83),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u22 Z259 22),Z3774,Z7143,(R u22 Z259 22)⟩,⟨Z1239,Z4836,Z1239,Z1239⟩,⟨(R u104 Z2069 104),Z5652,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u63 Z3037 63),Z6526,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z470,Z4028,(R (R Z7480 u44 44) u116 116),Z470⟩,⟨(R Z1418 u20 20),Z4983,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2288,Z5816,Z2288,Z2288⟩,⟨Z3225,(R Z6707 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z634 15),Z4377,(R Z7692 u44 44),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5129,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z6058,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,(R Z6837 u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R (R Z7028 u44 44) u116 116),Z88⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4720 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R Z5528 u112 112),Z1912,Z1912⟩,⟨Z2912,Z6342,Z2912,Z2912⟩⟩,⟨⟨(R Z299 u86 86),Z3843,(R Z7321 u83 83),(R Z299 u86 86)⟩,⟨(R Z1285 u81 81),(R Z4864 u112 112),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u106 Z2113 106),(R Z5703 u112 112),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3093,Z6564,Z3093,Z3093⟩⟩,⟨⟨Z499,Z4080,Z7589,Z499⟩,⟨Z1491,Z5012,Z1491,Z1491⟩,⟨(R u110 Z2382 110),(R Z5942 u116 116),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3252 127),(R Z6730 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4428,(R Z7731 u116 116),(R Z694 u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2655,Z6099,Z2655,Z2655⟩,⟨Z3451,(R (R Z6881 u68 68) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z156,Z3680,(R Z7070 u92 92),Z156⟩,⟨Z1063,Z4754,Z1063,Z1063⟩,⟨(R u104 Z1951 104),(R Z5562 u112 112),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2961,(R Z6455 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),Z3876,(R (R Z7359 u83 83) u116 116),(R u79 Z343 79)⟩,⟨Z1321,Z4907,Z1321,Z1321⟩,⟨(R u106 Z2178 106),Z5726,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3136 63),(R Z6611 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4148,(R Z7633 u92 92),(R u79 Z543 79)⟩,⟨Z1510,(R Z5053 u112 112),Z1510,Z1510⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z5984 u68 68) u92 92),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3271 63),(R Z6780 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u110 Z717 110),Z4508,(R Z7761 u44 44),(R u110 Z717 110)⟩,⟨Z1765,(R Z5427 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z6139,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3506,(R Z6919 u83 83),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3566,(R Z6972 u92 92),(R u1 Z10 1)⟩,⟨(R u79 Z748 79),(R Z4576 u112 112),(R (R Z7846 u44 44) u116 116),(R u79 Z748 79)⟩,⟨Z1817,Z5462,Z1817,Z1817⟩,⟨(R Z2800 u120 120),(R Z6250 u83 83),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R Z7125 u116 116),(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),Z4814,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1998 u40 40),Z5611,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u106 Z3007 106),Z6495,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z423 1),Z3976,(R (R Z7431 u92 92) u116 116),(R u1 Z423 1)⟩,⟨Z1395,Z4967,Z1395,Z1395⟩,⟨Z2238,(R Z5785 u112 112),Z2238,Z2238⟩,⟨(R Z3201 u46 46),(R (R Z6679 u44 44) u116 116),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z613 u68 68),Z4340,(R (R Z7673 u44 44) u92 92),(R Z613 u68 68)⟩,⟨Z1545,(R Z5111 u112 112),Z1545,Z1545⟩,⟨(R u113 Z2534 113),(R Z6026 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3335,(R (R Z6821 u68 68) u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,Z6993,(R u1 Z36 1)⟩,⟨(R u15 Z765 15),(R Z4636 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1880,(R Z5499 u112 112),Z1880,Z1880⟩,⟨(R u127 Z2849 127),(R Z6302 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z265,Z3799,Z7151,Z265⟩,⟨Z1256,Z4841,Z1256,Z1256⟩,⟨(R (R (R u104 Z2081 104) u112 112) u120 120),Z5658,(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120)⟩,⟨(R u127 Z3051 127),Z6538,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4044,Z7488,(R Z482 u42 42)⟩,⟨Z1452,Z4991,Z1452,Z1452⟩,⟨Z2313,Z5837,Z2313,Z2313⟩,⟨(R u63 Z3235 63),(R Z6713 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4388,Z7697,(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),Z5137,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6071,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3399,(R (R Z6845 u68 68) u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R Z7035 u116 116),(R u1 Z100 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4737,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1922,Z5534,Z1922,Z1922⟩,⟨(R u49 Z2921 49),Z6408,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R (R Z7332 u83 83) u92 92),(R u15 Z308 15)⟩,⟨Z1291,Z4874,Z1291,Z1291⟩,⟨(R u106 Z2165 106),Z5709,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3097 u44 44),Z6571,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u106 Z504 106),Z4092,(R Z7600 u44 44),(R u106 Z504 106)⟩,⟨Z1497,Z5020,Z1497,Z1497⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z5956 u68 68),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u127 Z3256 127),(R Z6737 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4448,(R Z7736 u44 44),Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5171,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u56 Z2664 56),Z6112,(R u56 Z2664 56),(R u56 Z2664 56)⟩,⟨Z3456,Z6888,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3686,Z7096,(R Z164 u20 20)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4758,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u110 Z1958 110),(R Z5577 u112 112),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2976,(R Z6462 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z353,Z3880,(R Z7386 u83 83),Z353⟩,⟨(R u82 Z1331 82),Z4913,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u106 Z2182 106),(R Z5739 u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3151 127),Z6623,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4160,(R (R Z7638 u44 44) u92 92),(R u79 Z551 79)⟩,⟨(R u22 Z1514 22),Z5090,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2509 49),(R Z5991 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R (R Z6788 u44 44) u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4516,Z7768,(R u15 Z728 15)⟩,⟨Z1773,Z5432,Z1773,Z1773⟩,⟨(R u113 Z2739 113),Z6148,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3525,(R (R Z6927 u44 44) u83 83),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R (R Z6977 u44 44) u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z4592,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,(R Z5469 u112 112),Z1828,Z1828⟩,⟨(R Z2804 u86 86),(R Z6256 u83 83),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3761,Z7129,(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),Z4818,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2004 104),(R Z5621 u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3013,Z6503,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z434 65),Z4000,Z7443,(R u65 Z434 65)⟩,⟨Z1401,Z4971,Z1401,Z1401⟩,⟨(R u106 Z2271 106),(R Z5792 u112 112),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u110 Z3211 110),(R Z6684 u44 44),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4361,(R (R Z7680 u44 44) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R Z1551 u86 86),Z5116,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2541,Z6031,Z2541,Z2541⟩,⟨Z3352,(R (R Z6827 u68 68) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7000,(R u1 Z42 1)⟩,⟨(R u79 Z785 79),(R Z4680 u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1892,Z5510,Z1892,Z1892⟩,⟨(R u56 Z2860 56),Z6311,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z282,Z3827,(R Z7170 u116 116),Z282⟩,⟨Z1262,Z4849,Z1262,Z1262⟩,⟨Z2096,Z5663,Z2096,Z2096⟩,⟨(R u127 Z3063 127),Z6547,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z486,Z4049,(R (R Z7575 u92 92) u116 116),Z486⟩,⟨Z1470,Z5002,Z1470,Z1470⟩,⟨(R Z2319 u46 46),(R Z5864 u112 112),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3241 63),(R (R Z6719 u68 68) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4405 u112 112),(R Z7709 u116 116),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z5142,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),(R Z6083 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R Z6854 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R (R Z7056 u83 83) u92 92),(R u65 Z127 65)⟩,⟨(R Z940 u20 20),Z4741,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,Z5540,Z1931,Z1931⟩,⟨Z2935,(R Z6438 u116 116),Z2935,Z2935⟩⟩,⟨⟨(R u15 Z317 15),Z3861,(R (R Z7342 u83 83) u92 92),(R u15 Z317 15)⟩,⟨Z1298,Z4882,Z1298,Z1298⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5715,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6591 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z513 15),Z4116,Z7611,(R u15 Z513 15)⟩,⟨(R u22 Z1502 22),(R Z5032 u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2401,(R (R Z5966 u68 68) u83 83),Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u110 Z707 110),Z4468,Z7742,(R u110 Z707 110)⟩,⟨(R Z1734 u42 42),(R Z5188 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2706 49),(R Z6124 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,Z6892,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z194,Z3701,Z7105,Z194⟩,⟨(R u22 Z1084 22),(R Z4764 u112 112),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z1962 104),Z5586,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2988 u42 42),(R (R Z6473 u44 44) u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3885,(R (R Z7396 u83 83) u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1341,Z4920,Z1341,Z1341⟩,⟨Z2204,Z5745,Z2204,Z2204⟩,⟨(R u127 Z3163 127),(R Z6655 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z565,(R Z4175 u112 112),(R Z7643 u92 92),Z565⟩,⟨(R u22 Z1518 22),Z5094,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2515 49),(R Z6000 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R Z6806 u68 68) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z733 15),Z4521,(R Z7789 u44 44),(R u15 Z733 15)⟩,⟨Z1787,Z5441,Z1787,Z1787⟩,⟨Z2753,(R Z6158 u116 116),Z2753,Z2753⟩,⟨Z3533,Z6933,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3587,Z6982,(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R Z4607 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1846,Z5479,Z1846,Z1846⟩,⟨(R u63 (R u56 Z2811 56) 63),(R (R Z6275 u44 44) u83 83),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨Z249,Z3765,Z7136,Z249⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4825,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2029,Z5630,Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R Z6514 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4008,(R Z7450 u116 116),(R u65 Z449 65)⟩,⟨Z1410,Z4979,Z1410,Z1410⟩,⟨Z2278,(R Z5807 u112 112),Z2278,Z2278⟩,⟨(R u110 Z3219 110),(R Z6702 u116 116),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z630 15),Z4367,(R Z7687 u92 92),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5125,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z6043,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z6831 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R Z7013 u116 116),(R u65 Z68 65)⟩,⟨(R u79 Z790 79),Z4704,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1897,Z5519,Z1897,Z1897⟩,⟨(R u56 (R (R Z2882 u24 24) u40 40) 56),(R Z6331 u44 44),(R u56 (R (R Z2882 u24 24) u40 40) 56),(R u56 (R (R Z2882 u24 24) u40 40) 56)⟩⟩,⟨⟨Z295,Z3831,(R Z7296 u83 83),Z295⟩,⟨Z1268,(R Z4855 u112 112),Z1268,Z1268⟩,⟨(R Z2105 u42 42),Z5671,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3080,(R Z6559 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u106 Z495 106),Z4064,(R Z7583 u44 44),(R u106 Z495 106)⟩,⟨Z1480,Z5007,Z1480,Z1480⟩,⟨Z2347,Z5882,Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z6723 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z677,Z4415,(R (R Z7724 u44 44) u116 116),Z677⟩,⟨Z1659,Z5147,Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z6092 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R Z6872 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z148,Z3668,(R (R Z7065 u83 83) u116 116),Z148⟩,⟨(R u22 Z1026 22),(R Z4747 u112 112),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5550,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u113 Z2952 113),Z6448,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R (R Z7350 u83 83) u116 116),(R u79 Z331 79)⟩,⟨Z1307,(R Z4899 u112 112),Z1307,Z1307⟩,⟨(R u110 (R u106 Z2174 106) 110),Z5720,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6599,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z525 15),Z4140,(R Z7626 u44 44),(R u15 Z525 15)⟩,⟨Z1506,Z5046,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5978 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u110 Z713 110),Z4484,Z7747,(R u110 Z713 110)⟩,⟨(R u106 Z1749 106),Z5420,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2717 49),Z6131,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3498,(R Z6898 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3719,(R Z7110 u92 92),(R u1 Z201 1)⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),Z4800,(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨(R u104 Z1966 104),Z5598,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2992,(R (R Z6481 u92 92) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u104 Z394 104),Z3902,Z7413,(R u104 Z394 104)⟩,⟨Z1356,Z4955,Z1356,Z1356⟩,⟨Z2215,Z5756,Z2215,Z2215⟩,⟨Z3175,(R Z6664 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R Z587 u44 44),Z4188,(R Z7650 u92 92),(R Z587 u44 44)⟩,⟨Z1529,Z5101,Z1529,Z1529⟩,⟨(R u49 Z2524 49),(R (R Z6011 u44 44) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R Z6812 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z739 15),Z4536,(R Z7805 u116 116),(R u15 Z739 15)⟩,⟨Z1796,(R Z5450 u112 112),Z1796,Z1796⟩,⟨(R u56 Z2764 56),Z6166,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3540,Z6945,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3559,Z6969,(R u1 Z6 1)⟩,⟨(R u79 Z745 79),Z4553,Z7817,(R u79 Z745 79)⟩,⟨Z1813,Z5456,Z1813,Z1813⟩,⟨(R u22 Z2773 22),(R Z6244 u83 83),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,Z7118,(R u65 Z221 65)⟩,⟨Z1129,Z4811,Z1129,Z1129⟩,⟨Z1989,Z5606,Z1989,Z1989⟩,⟨(R u106 Z3003 106),(R Z6490 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z411 1),Z3950,(R Z7424 u92 92),(R u1 Z411 1)⟩,⟨(R (R Z1389 u83 83) u92 92),Z4964,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2235,(R Z5775 u112 112),Z2235,Z2235⟩,⟨(R Z3198 u46 46),Z6671,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z595,Z4331,(R Z7661 u92 92),Z595⟩,⟨Z1538,Z5106,Z1538,Z1538⟩,⟨(R u113 Z2530 113),(R Z6022 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R (R Z6818 u68 68) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z6990,(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z4620,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1873,Z5487,Z1873,Z1873⟩,⟨(R u63 Z2826 63),(R Z6288 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z261 22),Z3793,(R Z7147 u44 44),(R u22 Z261 22)⟩,⟨Z1241,Z4837,Z1241,Z1241⟩,⟨(R (R (R u104 Z2077 104) u112 112) u120 120),Z5653,(R (R (R u104 Z2077 104) u112 112) u120 120),(R (R (R u104 Z2077 104) u112 112) u120 120)⟩,⟨(R u127 Z3045 127),Z6532,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z471,Z4032,(R Z7481 u44 44),Z471⟩,⟨(R Z1419 u20 20),(R Z4987 u112 112),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R Z2293 u112 112),(R Z5828 u112 112),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u63 Z3232 63),(R Z6708 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4379,(R Z7694 u116 116),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5130,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6062,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3394,(R Z6838 u68 68),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R Z7029 u44 44),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4732,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,Z5531,Z1918,Z1918⟩,⟨(R u49 Z2914 49),Z6344,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z300,Z3847,(R Z7322 u83 83),Z300⟩,⟨(R Z1286 u81 81),Z4866,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2135,(R Z5704 u112 112),Z2135,Z2135⟩,⟨(R Z3094 u44 44),Z6566,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u106 Z500 106),Z4084,(R Z7594 u116 116),(R u106 Z500 106)⟩,⟨Z1494,Z5015,Z1494,Z1494⟩,⟨(R u110 Z2383 110),Z5946,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3253 127),(R Z6733 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4432,Z7732,(R Z695 u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5161 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2658 56),(R Z6106 u83 83),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3452,(R (R Z6882 u68 68) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,Z3682,(R Z7077 u44 44),Z159⟩,⟨Z1064,Z4755,Z1064,Z1064⟩,⟨(R u110 (R u104 Z1952 104) 110),Z5565,(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨Z2965,(R Z6456 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),Z3877,(R Z7360 u83 83),(R u79 Z344 79)⟩,⟨(R u82 Z1322 82),Z4908,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z5728 u112 112),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u63 Z3137 63),(R Z6619 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4152,(R Z7634 u92 92),(R u79 Z544 79)⟩,⟨(R u22 Z1511 22),Z5056,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5986 u68 68),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R (R Z6781 u68 68) u92 92),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨Z718,Z4512,(R Z7762 u44 44),Z718⟩,⟨Z1770,Z5429,Z1770,Z1770⟩,⟨(R u113 Z2732 113),Z6140,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,(R (R Z6920 u83 83) u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z6973 u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),Z4584,(R (R Z7847 u44 44) u116 116),(R u79 Z749 79)⟩,⟨Z1818,Z5463,Z1818,Z1818⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6252 u83 83),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,Z7126,(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),Z4815,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1999 u40 40),(R Z5613 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u106 Z3008 106),Z6496,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z424 1),Z3980,(R Z7432 u92 92),(R u1 Z424 1)⟩,⟨Z1397,Z4968,Z1397,Z1397⟩,⟨Z2240,Z5788,Z2240,Z2240⟩,⟨(R Z3202 u46 46),(R (R Z6680 u44 44) u116 116),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R Z614 u92 92),Z4348,(R (R Z7675 u92 92) u116 116),(R Z614 u92 92)⟩,⟨(R Z1547 u86 86),Z5113,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2535 113),(R Z6027 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3337,(R (R Z6823 u68 68) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z6996 u44 44),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),Z4644,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1885,(R Z5504 u112 112),Z1885,Z1885⟩,⟨(R u127 Z2850 127),(R Z6304 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u22 Z267 22),Z3800,(R (R Z7164 u44 44) u116 116),(R u22 Z267 22)⟩,⟨Z1257,(R Z4845 u112 112),Z1257,Z1257⟩,⟨(R (R (R u104 Z2082 104) u112 112) u120 120),(R Z5659 u112 112),(R (R (R u104 Z2082 104) u112 112) u120 120),(R (R (R u104 Z2082 104) u112 112) u120 120)⟩,⟨(R u127 Z3057 127),Z6539,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4045,(R Z7567 u92 92),(R Z483 u42 42)⟩,⟨Z1464,(R Z4998 u112 112),Z1464,Z1464⟩,⟨(R Z2316 u46 46),(R Z5853 u112 112),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3237 63),(R (R Z6715 u68 68) u83 83),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4392,(R Z7702 u116 116),(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),Z5138,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,Z6078,Z2594,Z2594⟩,⟨Z3410,(R Z6846 u68 68),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,Z7036,(R u1 Z101 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4738,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1923,Z5536,Z1923,Z1923⟩,⟨(R u49 Z2926 49),Z6410,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R (R Z7333 u83 83) u92 92),(R u15 Z309 15)⟩,⟨Z1292,Z4875,Z1292,Z1292⟩,⟨(R u106 Z2166 106),Z5711,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3100,Z6579,Z3100,Z3100⟩⟩,⟨⟨(R u106 Z505 106),Z4100,(R Z7602 u116 116),(R u106 Z505 106)⟩,⟨Z1499,(R Z5025 u112 112),Z1499,Z1499⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z5958 u68 68),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3257 127),(R Z6738 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,Z4452,(R Z7738 u116 116),Z703⟩,⟨Z1712,(R Z5179 u112 112),Z1712,Z1712⟩,⟨(R Z2671 u20 20),Z6120,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3458,(R Z6889 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3688,Z7097,(R Z165 u20 20)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4759,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u110 Z1959 110),Z5580,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2978,(R Z6464 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z354,Z3881,(R Z7387 u83 83),Z354⟩,⟨(R u82 Z1332 82),Z4915,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u106 Z2186 106),Z5741,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3152 127),Z6627,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4168,(R (R Z7640 u92 92) u116 116),(R u79 Z555 79)⟩,⟨(R u22 Z1515 22),Z5091,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2510 49),(R Z5992 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3294 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4517,Z7770,(R u15 Z730 15)⟩,⟨Z1782,Z5433,Z1782,Z1782⟩,⟨(R u113 Z2744 113),(R Z6150 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3528,(R (R Z6929 u83 83) u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R (R Z6979 u92 92) u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),Z4600,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1834,Z5471,Z1834,Z1834⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6260 u83 83),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3762,Z7131,(R u65 Z239 65)⟩,⟨(R Z1181 u83 83),Z4821,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u104 Z2006 104),Z5623,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3018,Z6504,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4004,Z7444,(R u65 Z437 65)⟩,⟨Z1404,(R Z4975 u112 112),Z1404,Z1404⟩,⟨(R u106 Z2272 106),Z5795,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u110 Z3213 110),(R Z6686 u44 44),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z618,Z4363,(R (R Z7681 u44 44) u92 92),Z618⟩,⟨(R Z1552 u86 86),Z5117,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2542 49),Z6032,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,(R (R Z6828 u68 68) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7006 u116 116),(R u1 Z44 1)⟩,⟨(R u79 Z786 79),Z4688,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1893,Z5511,Z1893,Z1893⟩,⟨(R u56 Z2870 56),Z6319,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z288,Z3828,(R Z7171 u116 116),Z288⟩,⟨Z1264,Z4850,Z1264,Z1264⟩,⟨Z2099,Z5667,Z2099,Z2099⟩,⟨Z3068,(R Z6551 u44 44),Z3068,Z3068⟩⟩,⟨⟨Z488,Z4052,(R Z7576 u92 92),Z488⟩,⟨Z1471,Z5003,Z1471,Z1471⟩,⟨(R u110 Z2326 110),(R Z5865 u112 112),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3243 63),(R Z6720 u68 68),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨Z669,(R Z4407 u112 112),Z7710,Z669⟩,⟨(R u88 Z1646 88),Z5143,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2607 49),(R Z6084 u44 44),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3418,(R Z6855 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R Z7057 u83 83),(R u65 Z129 65)⟩,⟨(R Z941 u20 20),Z4742,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1934,Z5541,Z1934,Z1934⟩,⟨(R u113 Z2940 113),(R Z6440 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3863,(R Z7343 u83 83),(R u15 Z318 15)⟩,⟨Z1300,(R Z4890 u112 112),Z1300,Z1300⟩,⟨(R u106 Z2170 106),Z5716,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3120 u92 92),(R Z6592 u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z517 15),Z4120,(R Z7618 u44 44),(R u15 Z517 15)⟩,⟨Z1503,Z5034,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5968 u68 68) u83 83),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6746 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,Z4472,(R Z7743 u44 44),Z708⟩,⟨Z1735,(R Z5189 u112 112),Z1735,Z1735⟩,⟨(R u49 Z2707 49),Z6126,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,Z6893,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3703,Z7106,(R u1 Z195 1)⟩,⟨(R u22 Z1085 22),Z4766,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 Z1963 104),Z5593,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2989 u42 42),(R (R Z6474 u44 44) u92 92),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3886,(R Z7397 u83 83),(R (R Z378 u24 24) u40 40)⟩,⟨Z1343,Z4952,Z1343,Z1343⟩,⟨Z2205,(R Z5748 u112 112),Z2205,Z2205⟩,⟨(R u127 Z3164 127),(R Z6656 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z567,(R Z4176 u112 112),(R Z7644 u92 92),Z567⟩,⟨Z1519,Z5097,Z1519,Z1519⟩,⟨(R u49 Z2517 49),(R Z6007 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3318,(R Z6807 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),Z4523,(R Z7794 u116 116),(R u15 Z735 15)⟩,⟨Z1788,Z5442,Z1788,Z1788⟩,⟨(R u56 Z2756 56),(R Z6160 u116 116),(R u56 Z2756 56),(R u56 Z2756 56)⟩,⟨Z3536,(R Z6934 u92 92),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,Z6983,(R u65 Z25 65)⟩,⟨Z758,(R Z4608 u112 112),Z758,Z758⟩,⟨(R u104 Z1849 104),Z5480,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R Z6276 u44 44) u83 83),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R u22 Z250 22),Z3767,Z7137,(R u22 Z250 22)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z4827,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u104 Z2057 104),(R Z5639 u112 112),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u63 Z3025 63),(R Z6515 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4012,Z7451,(R u65 Z452 65)⟩,⟨Z1413,Z4980,Z1413,Z1413⟩,⟨(R u106 Z2282 106),Z5809,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u110 Z3220 110),(R Z6703 u116 116),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z631 15),Z4368,Z7688,(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5126,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6054 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R Z6833 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3635,Z7014,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z792 79),Z4708,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1900,Z5520,Z1900,Z1900⟩,⟨(R u56 (R (R Z2883 u24 24) u40 40) 56),(R Z6332 u44 44),(R u56 (R (R Z2883 u24 24) u40 40) 56),(R u56 (R (R Z2883 u24 24) u40 40) 56)⟩⟩,⟨⟨(R Z296 u86 86),Z3832,(R Z7297 u83 83),(R Z296 u86 86)⟩,⟨Z1274,Z4857,Z1274,Z1274⟩,⟨(R Z2107 u42 42),Z5675,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3082,(R Z6560 u116 116),Z3082,Z3082⟩⟩,⟨⟨Z496,Z4068,Z7586,Z496⟩,⟨Z1481,(R Z5008 u112 112),Z1481,Z1481⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z5890 u83 83),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3249 127),(R (R Z6726 u44 44) u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4420,(R Z7725 u44 44),Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5148,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6094,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3436,(R (R (R Z6875 u44 44) u68 68) u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z150,Z3670,(R Z7066 u83 83),Z150⟩,⟨(R u22 Z1027 22),Z4749,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z1947 u40 40),(R Z5555 u112 112),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6450 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3873,(R Z7351 u83 83),(R u79 Z335 79)⟩,⟨(R Z1314 u18 18),(R Z4900 u112 112),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5721 u112 112),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3124,Z6607,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z530 15),Z4144,(R Z7630 u116 116),(R u15 Z530 15)⟩,⟨Z1507,(R Z5047 u112 112),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5980 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z6768 u68 68) u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z714,Z4492,(R Z7756 u116 116),Z714⟩,⟨(R u106 Z1753 106),Z5421,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2718 49),Z6132,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3500,Z6899,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3722,(R (R Z7113 u44 44) u92 92),(R u1 Z206 1)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),Z4801,(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨(R u110 Z1968 110),Z5599,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2995,(R (R Z6482 u92 92) u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3918,Z7414,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1364,Z4956,Z1364,Z1364⟩,⟨Z2217,(R Z5757 u112 112),Z2217,Z2217⟩,⟨Z3177,Z6666,Z3177,Z3177⟩⟩,⟨⟨(R Z588 u44 44),Z4316,(R Z7651 u92 92),(R Z588 u44 44)⟩,⟨Z1530,Z5102,Z1530,Z1530⟩,⟨(R u113 Z2525 113),(R (R Z6012 u44 44) u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R (R Z6813 u44 44) u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),(R Z4539 u112 112),(R (R Z7809 u44 44) u116 116),(R u15 Z741 15)⟩,⟨Z1798,Z5452,Z1798,Z1798⟩,⟨(R u56 (R u22 Z2766 22) 56),Z6168,(R u56 (R u22 Z2766 22) 56),(R u56 (R u22 Z2766 22) 56)⟩,⟨Z3542,(R Z6959 u92 92),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35902 ok35902)
