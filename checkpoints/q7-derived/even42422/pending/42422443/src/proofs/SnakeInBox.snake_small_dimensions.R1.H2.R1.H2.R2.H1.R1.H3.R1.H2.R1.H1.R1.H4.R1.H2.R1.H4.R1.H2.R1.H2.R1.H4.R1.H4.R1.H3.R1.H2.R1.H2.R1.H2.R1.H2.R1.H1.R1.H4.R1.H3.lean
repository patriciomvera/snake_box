import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s28843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 936857579513495608) (lf 57349)) (node (lf 6936696433977169445004) (lf 10200907800) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459221259480481796) (lf 860268901815189512) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1958095) (lf 7231970428395444469768) (lf 1958095) (lf 1958095))) (node (node (lf 84122371432583) (lf 981891931351760920) (lf 8117513262709334491216) (lf 84122371432583)) (node (lf 96218610196615) (lf 7084369465202851627036) (lf 96218610196615) (lf 96218610196615)) (node (lf 15101206735) (lf 1004413777510744084) (lf 15101206735) (lf 15101206735)) (node (lf 113643749955258445950943320) (lf 8560136003903971360780) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1140973581) (lf 864793393975787578) (lf 1140973581) (lf 1140973581)) (node (lf 96218744414351) (lf 100063880069164) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571222) (lf 1099000915765919782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 7748524305053594992660) (lf 3260675) (lf 3260675))) (node (node (lf 10268893331) (lf 864770297587662864) (lf 10268893331) (lf 10268893331)) (node (lf 11511056563710617518104) (lf 119858981978166) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 106390194929471084095537184) (lf 1098986074036666436) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3309885) (lf 1098992666072973348) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1204359) (lf 3375481) (lf 990910671452045368) (lf 1204359)) (node (lf 1564827) (lf 8264961083723387158552) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 936853734980976648) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332435) (lf 7748299120674179547148) (lf 8255332435) (lf 8255332435))) (node (node (lf 2885804043) (lf 1008913529384468508) (lf 2885804043) (lf 2885804043)) (node (lf 2751782921) (lf 8265105201110486532124) (lf 2751782921) (lf 2751782921)) (node (lf 14698602707) (lf 105015306240036) (lf 14698602707) (lf 14698602707)) (node (lf 8389615675) (lf 9002947933666353479692) (lf 8389615675) (lf 8389615675))) (node (node (lf 936836693155233928) (lf 105561438314560) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1369129474180055056) (lf 14630469676) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 15101272217) (lf 882810542271004722) (lf 15101272217) (lf 15101272217)) (node (lf 3326221) (lf 846767993437601828) (lf 3326221) (lf 3326221))) (node (node (lf 48932092846089) (lf 7084369458605781860368) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150619963546) (lf 8265069192104676802624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 1044957722653294666) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260743) (lf 7231970444888118886438) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 8560199080687033729084) (lf 2483200005)) (node (lf 6509830161) (lf 8043744270026546003992) (lf 6509830161) (lf 6509830161)) (node (lf 14832771269) (lf 1004393985764278284) (lf 14832771269) (lf 14832771269)) (node (lf 13724936103172250681444) (lf 1098955282677268492) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887652990688889487364) (lf 102265520603180) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11342758024) (lf 8264925063722461151272) (lf 11342758024) (lf 11342758024)) (node (lf 16443400341) (lf 115461539381284) (lf 16443400341) (lf 16443400341)) (node (lf 115457138689183988937637950) (lf 972858889278357524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013756563) (lf 1117010368419266646) (lf 12013756563) (lf 12013756563)) (node (lf 16443220147) (lf 9150404811357684154414) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956933029609626) (lf 108864469516344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440927) (lf 107756703383588) (lf 3440927) (lf 3440927))) (node (node (lf 3959660571) (lf 123154966773776) (lf 3959660571) (lf 3959660571)) (node (lf 12953559197) (lf 123159664394326) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 1098993770618060882) (lf 7986815079) (lf 7986815079)) (node (lf 3342673) (lf 9002983976757023670310) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4765048839) (lf 1008895936393117712) (lf 7969903275824812474438) (lf 4765048839)) (node (lf 1368227) (lf 819740897712635932) (lf 1368227) (lf 1368227)) (node (lf 44535523106831) (lf 1044957718492545036) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880247) (lf 7969795157547918180364) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239499) (lf 864786796906020910) (lf 3154239499) (lf 3154239499)) (node (lf 4094009387) (lf 8265105207707556298792) (lf 4094009387) (lf 4094009387)) (node (lf 1098999269854576788) (lf 860290894061338662) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2105473) (lf 891794094777892884) (lf 2105473) (lf 2105473))) (node (node (lf 86321931657349) (lf 9150269686876188377104) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 9150512897748741242926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 1004413780195098684) (lf 1826911) (lf 1826911)) (node (lf 3359023) (lf 1044938474622779428) (lf 3359023) (lf 3359023))) (node (node (lf 51129237069837) (lf 85772107743256) (lf 51129237069837) (lf 51129237069837)) (node (lf 1153027620231151776) (lf 1008923972597448790) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196222757368004648) (lf 765686706262540296) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440987) (lf 846774590507515954) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548869) (lf 3260777) (lf 1098987168514752568) (lf 548869)) (node (lf 8117414155484147122316) (lf 1116976278525018136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027664488512300269574) (lf 1004393985495842824) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040714415) (lf 7969930263337716285448) (lf 16040714415) (lf 16040714415))) (node (node (lf 92918464454789) (lf 107212585271320) (lf 8560280156475442823248) (lf 92918464454789)) (node (lf 127005338427527) (lf 8043645193033766928412) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027448465) (lf 1004417076045676564) (lf 14027448465) (lf 14027448465)) (node (lf 141303956283609) (lf 7674737324360576057356) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 2214731789) (lf 1116999922454822970) (lf 2214731789) (lf 2214731789)) (node (lf 1071961176664260750) (lf 1008908577555300396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526963769431) (lf 1004410480452206634) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326211) (lf 7748542319452104507412) (lf 3326211) (lf 3326211))) (node (node (lf 12282159251) (lf 981863889644126224) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 9150593966940080570422) (lf 33539064487979) (lf 33539064487979)) (node (lf 8302034753247350751392) (lf 936857586962661446) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440961) (lf 990910671452045348) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3539321) (lf 1098999263142838328) (lf 1335435)) (node (lf 1826967) (lf 8043645190834743672856) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 1004421473286946824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 747674506507878412) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 107213658357800) (lf 10403029131) (lf 10403029131)) (node (lf 57727112241161) (lf 837761893560320040) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 105015977410596) (lf 14698569875) (lf 14698569875)) (node (lf 16846315707) (lf 8117540246923703418892) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 14362001443) (lf 3422724115) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 1008919572671741996) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 1004413779524010034) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227925) (lf 1044926379994693668) (lf 3227925) (lf 3227925))) (node (node (lf 119307280507017) (lf 819734305340571664) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738222026781) (lf 8265123235300205346880) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 972891874627551295) (lf 1990851) (lf 1990851)) (node (lf 3195211) (lf 7969840207837843128358) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 878287698908119056) (lf 7969939299124273365052) (lf 10000343173)) (node (lf 12953329821) (lf 8265123213309972791320) (lf 12953329821) (lf 12953329821)) (node (lf 14832771213) (lf 122604942196748) (lf 14832771213) (lf 14832771213)) (node (lf 16712114419) (lf 7453232280287582666764) (lf 16712114419) (lf 16712114419))) (node (node (lf 86321394720907) (lf 1335340) (lf 86321394720907) (lf 86321394720907)) (node (lf 15570641032) (lf 9150404808059149271080) (lf 15570641032) (lf 15570641032)) (node (lf 16443449541) (lf 120959097602084) (lf 16443449541) (lf 16443449541)) (node (lf 2105567) (lf 7674593213570546450452) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 119859854671962) (lf 1220629) (lf 1220629)) (node (lf 16376103090) (lf 8264979110216524578862) (lf 16376103090) (lf 16376103090)) (node (lf 53332555816989) (lf 114362027737144) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178789) (lf 115454224302116) (lf 3178789) (lf 3178789))) (node (node (lf 10537361555) (lf 8265069165716397735952) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 136354072559706) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 1099000919121363032) (lf 16040927463) (lf 16040927463)) (node (lf 3277139) (lf 7305757423382114566186) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 9002947965552190685254) (lf 11208302727)) (node (lf 10773348923201055662114) (lf 927827290380140572) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 100949364644900102929432590) (lf 860278798225293332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150697582724241866934) (lf 936825693676175372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301985295) (lf 981891932828155950) (lf 5301985295) (lf 5301985295)) (node (lf 33538124898317) (lf 864786790262095916) (lf 33538124898317) (lf 33538124898317)) (node (lf 48934106587159) (lf 1004411579695415334) (lf 48934106587159) (lf 48934106587159)) (node (lf 8658034785) (lf 972858889278521364) (lf 8658034785) (lf 8658034785))) (node (node (lf 10268876933) (lf 85771570872336) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220062870) (lf 8265123225404600696878) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778319) (lf 1004411581708681284) (lf 778319) (lf 778319)) (node (lf 3277107) (lf 945864778902454308) (lf 3277107) (lf 3277107))) (node (node (lf 51129237020685) (lf 702645113075236888) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 14965792804) (lf 581699) (lf 581699)) (node (lf 15638257833) (lf 972852292208590856) (lf 15638257833) (lf 15638257833)) (node (lf 3277149) (lf 7748542335944778924082) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 990902974870536248) (lf 286739)) (node (lf 86441664369572614215221262) (lf 7084333434206809341976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 105012487716872) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105553) (lf 6124985642184786214924) (lf 2105553) (lf 2105553))) (node (node (lf 684626317392527492) (lf 878297595318222876) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322021408760414342) (lf 119857237147676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15101206673) (lf 1004423673115541524) (lf 15101206673) (lf 15101206673)) (node (lf 1153058410315284712) (lf 9002902897670079692812) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 79724190736521) (lf 963875879145463872) (lf 79724190736521) (lf 79724190736521)) (node (lf 3154485265) (lf 927847081589604396) (lf 3154485265) (lf 3154485265)) (node (lf 1549304248956297302) (lf 972882534281707562) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3211529) (lf 7748569341049868779540) (lf 3211529) (lf 3211529))) (node (node (lf 14429905047) (lf 6715398548333900709904) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 12483264570) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 1044943978019749958) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 1098999263142838308) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3391869) (lf 8560172059089269456956) (lf 1089541)) (node (lf 1318945) (lf 113259898847256) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 1044957718224109576) (lf 14698504331) (lf 14698504331)) (node (lf 16577880243) (lf 882782497342259212) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 11275624488) (lf 13624270987) (lf 13624270987)) (node (lf 31338833158153) (lf 1008898681950535720) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564352197) (lf 108856349286436) (lf 14564352197) (lf 14564352197)) (node (lf 70926889558109) (lf 765693303332306964) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5570256915) (lf 15033983072) (lf 5570256915) (lf 5570256915)) (node (lf 12550824083) (lf 1008926169741606956) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 972882534818578482) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375385) (lf 891806189405683748) (lf 3375385) (lf 3375385))) (node (node (lf 720660063086346376) (lf 9150422809263519252496) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723570860061) (lf 1008911877969543232) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 990906280049344592) (lf 7852597349) (lf 7852597349)) (node (lf 3342667) (lf 7969876236634862157862) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 878297594512916496) (lf 7969903274725300846660) (lf 1105927)) (node (lf 15100813465) (lf 1008889887736987672) (lf 15100813465) (lf 15100813465)) (node (lf 1613965) (lf 1004411577950584844) (lf 1613965) (lf 1613965)) (node (lf 8121147479) (lf 765688906225369100) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940485) (lf 117660831105068) (lf 9731940485) (lf 9731940485)) (node (lf 90068884478223274941366282) (lf 9150449844055423057960) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832672917) (lf 134153237332004) (lf 14832672917) (lf 14832672917)) (node (lf 2056415) (lf 7453250299084138692628) (lf 2056415) (lf 2056415))) (node (node (lf 1243008891726479364) (lf 5756068777307456864272) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16376103060) (lf 8265006131814288850990) (lf 16376103060) (lf 16376103060)) (node (lf 1567305453124927516) (lf 122610311200824) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3309861) (lf 134148203675684) (lf 3309861) (lf 3309861))) (node (node (lf 12550627475) (lf 981863891926204432) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 8265105228598277226574) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 630578717038575624) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 8117414162626811232298) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 878301993096364056) (lf 7748569370736682729546) (lf 11208417415)) (node (lf 1368103) (lf 1116978477548273692) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 122605479067668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926621122665) (lf 1098955282677432332) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892722831) (lf 864791194952532022) (lf 13892722831) (lf 13892722831)) (node (lf 33538124849165) (lf 1116988373152940076) (lf 33538124849165) (lf 33538124849165)) (node (lf 47834326425623) (lf 1004417077253636134) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018081) (lf 7453331363877431509012) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286293) (lf 6420223621556246741008) (lf 1286293) (lf 1286293)) (node (lf 66524816023607) (lf 7084387493895012302902) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 1004417079266902084) (lf 1827023) (lf 1827023)) (node (lf 3424567) (lf 936859778536783908) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736280076) (lf 92369177608216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 107764958093380) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 6936723444023752441864) (lf 8255266891) (lf 8255266891)) (node (lf 3408225) (lf 882808885621522488) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 990906273405468728) (lf 1204357)) (node (lf 1564833) (lf 9150368770466037219352) (lf 1564833) (lf 1564833)) (node (lf 1035941177349128326) (lf 891817738707189768) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255348851) (lf 6936642381429482881036) (lf 8255348851) (lf 8255348851))) (node (node (lf 756688309946753156) (lf 13087506460) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 31338833174565) (lf 7896134290838605381660) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668972421186) (lf 105014500835364) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153058410180968664) (lf 9002920912068589207564) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 720655664502898824) (lf 1008913531800387648) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362444841) (lf 1116998268757737516) (lf 4362444841) (lf 4362444841)) (node (lf 16711885015) (lf 1044957720505810986) (lf 16711885015) (lf 16711885015)) (node (lf 3178765) (lf 8117513229723985657876) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233365) (lf 8264925050528321617936) (lf 48930482233365) (lf 48930482233365)) (node (lf 138001260109995) (lf 119859653066816) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 972888576092618815) (lf 876647) (lf 876647)) (node (lf 3293509) (lf 909818389160460326) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 8117459208518689669180) (lf 4630585349)) (node (lf 6509830173) (lf 136349643374616) (lf 6509830173) (lf 6509830173)) (node (lf 1663173) (lf 1004384090159480844) (lf 1663173) (lf 1663173)) (node (lf 9224480056519836713138) (lf 945832893064970252) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 95668450738220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046897705) (lf 6862972514117985091624) (lf 7046897705) (lf 7046897705)) (node (lf 16443482323) (lf 122609103093796) (lf 16443482323) (lf 16443482323)) (node (lf 114852675792889672658288700) (lf 891794094777729044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013707411) (lf 1008919579315667022) (lf 12013707411) (lf 12013707411)) (node (lf 133602945163411) (lf 136347764326444) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855819) (lf 1099000916571226162) (lf 138003407855819) (lf 138003407855819)) (node (lf 3391773) (lf 97860293378084) (lf 3391773) (lf 3391773))) (node (node (lf 972865490711134344) (lf 9150449830861283524624) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 68723570745373) (lf 123159127523406) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564517) (lf 1099000918584492112) (lf 7852564517) (lf 7852564517)) (node (lf 3539279) (lf 7969930279830390702118) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764803079) (lf 878304191582781456) (lf 8117540277710028996676) (lf 4764803079)) (node (lf 303139) (lf 7084306414808068325404) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 1004418175020449804) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130791) (lf 7674611223571009454092) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 10939760684) (lf 1171471) (lf 1171471)) (node (lf 95668988559498) (lf 119858042454056) (lf 95668988559498) (lf 95668988559498)) (node (lf 990910679371776148) (lf 860285396503117862) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2023615) (lf 7674647256766074994708) (lf 2023615) (lf 2023615))) (node (node (lf 10268876947) (lf 6862873421732043227152) (lf 10268876947) (lf 10268876947)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853149) (lf 882810542942093372) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 936852081955274788) (lf 3309863) (lf 3309863))) (node (node (lf 14698373275) (lf 702645107706527768) (lf 14698373275) (lf 14698373275)) (node (lf 4362575929) (lf 9150593980134220103758) (lf 4362575929) (lf 4362575929)) (node (lf 15503777959) (lf 7969624018563054534664) (lf 15503777959) (lf 15503777959)) (node (lf 3211609) (lf 7969930282029413957674) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9739988966106397196292) (lf 10200834072) (lf 9002956974950468698186) (lf 9739988966106397196292)) (node (lf 88859811120685952419553314) (lf 95667980976156) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 53331750412305) (lf 1004410478975811604) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306077753) (lf 7674692288364302270476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 981891933365026870) (lf 13892706439) (lf 13892706439)) (node (lf 7449468967) (lf 12214255660) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748167) (lf 1004421475300212774) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248821441) (lf 8117414150532183326740) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838675991) (lf 8043537100045640073232) (lf 5838675991) (lf 5838675991)) (node (lf 35737953443865) (lf 8265006136212335362102) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555800609) (lf 990899682979577924) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211577) (lf 1098989367538040868) (lf 3211577) (lf 3211577))) (node (node (lf 88521223348365) (lf 783709901133545496) (lf 88521223348365) (lf 88521223348365)) (node (lf 178127595151426) (lf 122610311200831) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449960527) (lf 936823494652919816) (lf 7449960527) (lf 7449960527)) (node (lf 3514795) (lf 972885277557686328) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 945864778902454328) (lf 90117)) (node (lf 8117288054694580748428) (lf 927825091356885016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613957) (lf 1004384089891045384) (lf 1613957) (lf 1613957)) (node (lf 1958063) (lf 7305757404690416893960) (lf 1958063) (lf 1958063))) (node (node (lf 92918464454791) (lf 1008913529116033048) (lf 9002956978249003581520) (lf 92918464454791)) (node (lf 127005338443943) (lf 9150404801462079504412) (lf 127005338443943) (lf 127005338443943)) (node (lf 1712335) (lf 936830091722743828) (lf 1712335) (lf 1712335)) (node (lf 113643749955258445950812216) (lf 9002857861673805905932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 18143082815497) (lf 13087752250) (lf 18143082815497) (lf 18143082815497)) (node (lf 131403384971431) (lf 864793387331960876) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061472918) (lf 860285396771553322) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3285391) (lf 8117459186528457113620) (lf 3285391) (lf 3285391))) (node (node (lf 10268893319) (lf 9664036880) (lf 10268893319) (lf 10268893319)) (node (lf 11511308769138242404392) (lf 123157516910646) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 106390194929471084095471648) (lf 1099000917779185732) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 972892974139195428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3424633) (lf 1044953867785797688) (lf 1335431)) (node (lf 1826971) (lf 9150404799263056248856) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 945860934235734024) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332403) (lf 7969660049559096819724) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033287691) (lf 1116999920441557020) (lf 5033287691) (lf 5033287691)) (node (lf 7046766631) (lf 963856090486456348) (lf 7046766631) (lf 7046766631)) (node (lf 16309215443) (lf 122607492284452) (lf 16309215443) (lf 16309215443)) (node (lf 8255332443) (lf 7969939272735994298380) (lf 8255332443) (lf 8255332443))) (node (node (lf 936836693155217544) (lf 107215269625920) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1466419) (lf 15033172012) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 1004410480989077554) (lf 16711884953) (lf 16711884953)) (node (lf 3457297) (lf 909818389160312868) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210772) (lf 100065222246416) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227823600260169882) (lf 927847084676726848) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1099000918181838922) (lf 1990887) (lf 1990887)) (node (lf 3293511) (lf 7453331373773036159014) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 7969930291925018607676) (lf 4630683653)) (node (lf 6510092321) (lf 8265105198911463276568) (lf 6510092321) (lf 6510092321)) (node (lf 1712325) (lf 860280996711710732) (lf 1712325) (lf 1712325)) (node (lf 1675405039932162148) (lf 6272640659568023879692) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9887652997286160605194) (lf 107214866432044) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15570641062) (lf 783718702461075496) (lf 15570641062) (lf 15570641062)) (node (lf 14832836805) (lf 122609640030244) (lf 14832836805) (lf 14832836805)) (node (lf 2105595) (lf 990873288056274964) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 117660831416406) (lf 14161240211) (lf 14161240211)) (node (lf 16443138197) (lf 819750798014988334) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956382669815962) (lf 122608834625592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473695) (lf 108856349229092) (lf 3473695) (lf 3473695))) (node (node (lf 6107144219) (lf 136349106503696) (lf 6107144219) (lf 6107144219)) (node (lf 105565801365660) (lf 136353804124246) (lf 105565801365660) (lf 105565801365660)) (node (lf 7047274567) (lf 1099000918718709842) (lf 7047274567) (lf 7047274567)) (node (lf 3162451) (lf 846770192461004842) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79187223900077411688054791) (lf 1008913528579162128) (lf 9002920943954426413126) (lf 79187223900077411688054791)) (node (lf 1400995) (lf 837755296490553372) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 1098983321835044876) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781975) (lf 846753699786588172) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723147) (lf 878307492130979886) (lf 5301723147) (lf 5301723147)) (node (lf 3020251149) (lf 9150593959243499175976) (lf 3020251149) (lf 3020251149)) (node (lf 1761367) (lf 1004406082137194534) (lf 1761367) (lf 1761367)) (node (lf 8658067577) (lf 909808493555810324) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537345173) (lf 684626316519211024) (lf 10537345173) (lf 10537345173)) (node (lf 855784546461073558) (lf 927837189072076846) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794719) (lf 1004418178241675324) (lf 794719) (lf 794719)) (node (lf 3326257) (lf 972885277557686308) (lf 3326257) (lf 3326257))) (node (node (lf 18143888187405) (lf 8043483061248158040088) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750441922720) (lf 9150593986731289870426) (lf 140750441922720) (lf 140750441922720)) (node (lf 1621353597059760168) (lf 74770549080072) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3490139) (lf 7969840214434912895026) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 90119) (lf 3309929) (lf 936859778536783928) (lf 90119)) (node (lf 8117414157133615890572) (lf 83571205570584) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736546106338197510) (lf 860280996443275272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1958121) (lf 8117504215927661133832) (lf 1958121) (lf 1958121))) (node (node (lf 92919001325701) (lf 89620667007004) (lf 9003002014245277368400) (lf 92919001325701)) (node (lf 6715398561535624495238) (lf 8265006121918684200988) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1843409) (lf 1004418175557320724) (lf 1843409) (lf 1843409)) (node (lf 136905641238745) (lf 7748524300655548481548) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5435957261) (lf 107214866972730) (lf 5435957261) (lf 5435957261)) (node (lf 1071961176664227982) (lf 1116994970222805036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348761) (lf 891817740988891178) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 7969903248337021779988) (lf 3350935) (lf 3350935))) (node (node (lf 14429642899) (lf 1008885487811002384) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 105565599039546) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9445746397716005191840) (lf 1004418178912763974) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506497) (lf 1044953867785797668) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3187075) (lf 7305793462074738245692) (lf 1597579)) (node (lf 1564815) (lf 8265006119719660945432) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 990896930509520904) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 765688905285795852) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476770955) (lf 878297596123529256) (lf 11476770955) (lf 11476770955)) (node (lf 3825541157) (lf 864783491727196200) (lf 3825541157) (lf 3825541157)) (node (lf 16309182611) (lf 122608163455012) (lf 16309182611) (lf 16309182611)) (node (lf 16846119099) (lf 9002983962463372509196) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 1117005965339246636) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278171) (lf 1004417078058942514) (lf 51133398278171) (lf 51133398278171)) (node (lf 3277077) (lf 93462246801444) (lf 3277077) (lf 3277077))) (node (node (lf 119307817394325) (lf 7084387473004291375120) (lf 119307817394325) (lf 119307817394325)) (node (lf 68723839311931) (lf 9150566950839874437184) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 972891881539829840) (lf 1990819) (lf 1990819)) (node (lf 3244363) (lf 8117414160427787976742) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 756694357259911184) (lf 8117540273311982485564) (lf 13221568645)) (node (lf 15100813469) (lf 9150566928849641881624) (lf 15100813469) (lf 15100813469)) (node (lf 1712269) (lf 882810539720867852) (lf 1712269) (lf 1712269)) (node (lf 16712114419) (lf 7969741114352389636108) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731940491) (lf 1597484) (lf 9731940491) (lf 9731940491)) (node (lf 1400875) (lf 105564391079976) (lf 1400875) (lf 1400875)) (node (lf 14564237461) (lf 122610311200804) (lf 14564237461) (lf 14564237461)) (node (lf 2105535) (lf 7969741118750436147220) (lf 2105535) (lf 2105535))) (node (node (lf 10182728842672787832836) (lf 1117015865977405536) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134153036513428) (lf 9150422825756193669166) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725718605853) (lf 122609640030264) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195173) (lf 118753161838628) (lf 3195173) (lf 3195173))) (node (node (lf 10537361547) (lf 927820696397660176) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 14630748250) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 1044957723861254236) (lf 16577798375) (lf 16577798375)) (node (lf 3293523) (lf 7453331375972059414570) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355786375) (lf 89620398571544) (lf 7969939304621831503942) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 963856087935975452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644899552838074382) (lf 1004393986301149204) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2039929) (lf 945832893065134092) (lf 2039929) (lf 2039929))) (node (node (lf 9731956875) (lf 1008901984982138926) (lf 9731956875) (lf 9731956875)) (node (lf 4094009381) (lf 11677319212) (lf 4094009381) (lf 4094009381)) (node (lf 65426915254343) (lf 909832139229970470) (lf 65426915254343) (lf 65426915254343)) (node (lf 8658034753) (lf 990873288056438804) (lf 8658034753) (lf 8658034753))) (node (node (lf 1253525) (lf 8264843985735028801552) (lf 1253525) (lf 1253525)) (node (lf 9076653868811560468630) (lf 9150593962542034059310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 909834889686761540) (lf 1843423) (lf 1843423)) (node (lf 3309875) (lf 972886377069330468) (lf 3309875) (lf 3309875))) (node (node (lf 51131384569877) (lf 756688303235072024) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 122606687084582) (lf 614467) (lf 614467)) (node (lf 16712016041) (lf 990866690986508296) (lf 16712016041) (lf 16712016041)) (node (lf 3342685) (lf 7969930286427460468786) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 1098989367538040888) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 95667712540696) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 122604673761288) (lf 118211393151111) (lf 118211393151111)) (node (lf 140753462165712) (lf 6272559594774731063308) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 756683911430455428) (lf 878301993364799516) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 123155772080156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 1044957719029415956) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284696) (lf 7674755338759085572108) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88520417976457) (lf 981890282822516800) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362461225) (lf 963875879145439276) (lf 4362461225) (lf 4362461225)) (node (lf 1549291054346977304) (lf 1004421475568648234) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3260681) (lf 7969930269934786052116) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 6862972500923845558288) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 8265069188806141919290) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 1044957722384859206) (lf 876645) (lf 876645)) (node (lf 3195205) (lf 765703199876530214) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3416479) (lf 7453376421863937851452) (lf 872488965)) (node (lf 2214830105) (lf 117657945423896) (lf 2214830105) (lf 2214830105)) (node (lf 981897982089117834) (lf 1098983321566609416) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315731) (lf 891789696731217932) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 13087604776) (lf 11476885643) (lf 11476885643)) (node (lf 57728185999397) (lf 1116985074618040360) (lf 57728185999397) (lf 57728185999397)) (node (lf 16443449555) (lf 108864469516324) (lf 16443449555) (lf 16443449555)) (node (lf 68727329235005) (lf 801722100888141844) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570453523) (lf 16644595832) (lf 5570453523) (lf 5570453523)) (node (lf 16308986035) (lf 119855089664044) (lf 16308986035) (lf 16308986035)) (node (lf 104575551798932480008470554) (lf 1004421476105519154) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3424537) (lf 936842186350477348) (lf 3424537) (lf 3424537))) (node (node (lf 7969714099905612644488) (lf 837748703850086416) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738221912093) (lf 1116998269026631744) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 1004423677142073424) (lf 7047258181) (lf 7047258181)) (node (lf 3359055) (lf 7969903258232626429990) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1006706695) (lf 878301992559493136) (lf 7969930296323065118788) (lf 1006706695)) (node (lf 12953329809) (lf 1116976278794076184) (lf 12953329809) (lf 12953329809)) (node (lf 1810573) (lf 909832137485139980) (lf 1810573) (lf 1810573)) (node (lf 8121147447) (lf 6936741460621285212172) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537279629) (lf 119859854393388) (lf 10537279629) (lf 10537279629)) (node (lf 90068884532266470469812234) (lf 864783495753891880) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443482261) (lf 134155384815652) (lf 16443482261) (lf 16443482261)) (node (lf 2056383) (lf 7674611227969055965204) (lf 2056383) (lf 2056383))) (node (node (lf 1243008891927830532) (lf 684626311150501904) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1499191) (lf 9150449847353957941294) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 127558314950712) (lf 15101305051) (lf 15101305051)) (node (lf 3326245) (lf 882808885621522468) (lf 3326245) (lf 3326245))) (node (node (lf 14698111123) (lf 9150593946049359642640) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 9150548944137946316878) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 6272523563778688778248) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 8560136020396645777450) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13356032135) (lf 878304192119652376) (lf 7969930299621600002122) (lf 13356032135)) (node (lf 30239724216359) (lf 85770228826140) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 846758098034458644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926621122649) (lf 7231970430594467725324) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 11745222795) (lf 878307492667850806) (lf 11745222795) (lf 11745222795)) (node (lf 1433647) (lf 95665833492524) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 945860936248999974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018049) (lf 7674692292762348781588) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220741) (lf 7084306408210998558736) (lf 1220741) (lf 1220741)) (node (lf 31339772715033) (lf 9150422830154240180278) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843297) (lf 1004418178778546244) (lf 1843297) (lf 1843297)) (node (lf 3506487) (lf 945866977925742628) (lf 3506487) (lf 3506487))) (node (node (lf 86322065875085) (lf 8043537104443686584344) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 122608834625599) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 7969741112153366380552) (lf 7181262891) (lf 7181262891)) (node (lf 3440993) (lf 909830483788398648) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 1098992666072973368) (lf 1335429)) (node (lf 1826977) (lf 783709906368053272) (lf 1826977) (lf 1826977)) (node (lf 1035945575395639430) (lf 1004411577682149384) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852679251) (lf 7305577262904345001996) (lf 7852679251) (lf 7852679251))) (node (node (lf 1138699) (lf 927848736091652124) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 8043708243428550230044) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470404365078690807826) (lf 122606686879780) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056315) (lf 7748569336651822268428) (lf 2056315) (lf 2056315))) (node (node (lf 7674566190327676371080) (lf 1116998271643877440) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3020234769) (lf 105561438289964) (lf 3020234769) (lf 3020234769)) (node (lf 14564384921) (lf 105015306289202) (lf 14564384921) (lf 14564384921)) (node (lf 3244301) (lf 9002956945263654748180) (lf 3244301) (lf 3244301))) (node (node (lf 31337759285257) (lf 9150368766067990708240) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 123158187999296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1004421477716131914) (lf 942183) (lf 942183)) (node (lf 3342661) (lf 936839987327336486) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 8560181066288524214332) (lf 1409392645)) (node (lf 2214797329) (lf 8043708241229526974488) (lf 2214797329) (lf 2214797329)) (node (lf 13624713357) (lf 105012755988492) (lf 13624713357) (lf 13624713357)) (node (lf 2007157) (lf 972854491231846412) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 107214061027372) (lf 1155085) (lf 1155085)) (node (lf 7046766601) (lf 7084333443002902364200) (lf 7046766601) (lf 7046766601)) (node (lf 14832787605) (lf 114362027737124) (lf 14832787605) (lf 14832787605)) (node (lf 14020102025499227422780) (lf 909808493555646484) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14161191059) (lf 113262784905294) (lf 14161191059) (lf 14161191059)) (node (lf 133603213598867) (lf 6863008546213539004462) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 105015977410616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 891810587452260388) (lf 3522845) (lf 3522845))) (node (node (lf 972865490711117960) (lf 113259361976336) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11658900736126696652828) (lf 136353267253326) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 6778560549) (lf 1004421478253002834) (lf 6778560549) (lf 6778560549)) (node (lf 3211601) (lf 8117504232420335550502) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617368583) (lf 10939924496) (lf 8560262135479863541828) (lf 2617368583)) (node (lf 319523) (lf 92369446043676) (lf 319523) (lf 319523)) (node (lf 61028331806795) (lf 1004421473555382284) (lf 61028331806795) (lf 61028331806795)) (node (lf 16712130775) (lf 7969759128750899150860) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973575) (lf 13087244332) (lf 1140973575) (lf 1140973575)) (node (lf 102266058326154) (lf 123156577386536) (lf 102266058326154) (lf 102266058326154)) (node (lf 1098999269854691476) (lf 1004400584578973734) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1958111) (lf 7969795161945964691476) (lf 1958111) (lf 1958111))) (node (node (lf 10537312403) (lf 7084234350616960499728) (lf 10537312403) (lf 10537312403)) (node (lf 65424767508519) (lf 136351119769646) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843421) (lf 1004410481660166204) (lf 1843421) (lf 1843421)) (node (lf 3326247) (lf 945859281344233508) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 6420169582758764707864) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 8265123247394833252438) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 8117197971152999383048) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277145) (lf 8117504234619358806058) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740061023700435124228) (lf 13087473688) (lf 8117540281008563880010) (lf 9740061023700435124228)) (node (lf 88859811084653856798556166) (lf 7600842270470639566876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 184724396580942) (lf 891817739512496148) (lf 184724396580942) (lf 184724396580942)) (node (lf 66528305946681) (lf 7748479264659274694668) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892968591) (lf 1116992774085738550) (lf 13892968591) (lf 13892968591)) (node (lf 61026049810471) (lf 927841584031383596) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804250415255) (lf 990896932522786854) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162371) (lf 8117450179329202356244) (lf 3162371) (lf 3162371))) (node (node (lf 3691175955) (lf 783705503087034384) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023593) (lf 9150449851752004452406) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555735073) (lf 1004423676336767044) (lf 53332555735073) (lf 53332555735073)) (node (lf 3359035) (lf 945870276460675108) (lf 3359035) (lf 3359035))) (node (node (lf 103914654638221) (lf 819738698689380376) (lf 103914654638221) (lf 103914654638221)) (node (lf 178125514752004) (lf 127558314950719) (lf 178125514752004) (lf 178125514752004)) (node (lf 7449960495) (lf 972852292208754696) (lf 7449960495) (lf 7449960495)) (node (lf 3539297) (lf 990899676335603768) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 972886377069330488) (lf 155653)) (node (lf 8117414157133615939732) (lf 963853888912719896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834057990151) (lf 105012487553032) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911055) (lf 8560136001704948105224) (lf 16040911055) (lf 16040911055))) (node (node (lf 92919001325703) (lf 1116982327987077144) (lf 8117540284307098763344) (lf 92919001325703)) (node (lf 127005875314855) (lf 102265050841116) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027448465) (lf 936853735786283028) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445145505848) (lf 7969876222341210996748) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1140957193) (lf 981891933633462330) (lf 1140957193) (lf 1140957193)) (node (lf 855780147877691534) (lf 12482723884) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 105014769418282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 9002902902068126203924) (lf 3293443) (lf 3293443))) (node (node (lf 12282175639) (lf 927820693310373904) (lf 12282175639) (lf 12282175639)) (node (lf 11511308765289750265880) (lf 136351656640566) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 106390194929471083827036192) (lf 909835989198389318) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3375425) (lf 990907372917112868) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3449251) (lf 1098997064119550008) (lf 1597575)) (node (lf 1237135) (lf 819738703387082776) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 1004418174752014344) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 8117234002149041668108) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033517067) (lf 107212853706780) (lf 5033517067) (lf 5033517067)) (node (lf 31338833174537) (lf 783718697226567720) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430134419) (lf 12818251812) (lf 14430134419) (lf 14430134419)) (node (lf 8255266907) (lf 8117513225325939146764) (lf 8255266907) (lf 8255266907))) (node (node (lf 1204243) (lf 13825064995) (lf 1204243) (lf 1204243)) (node (lf 11289920815357227327522) (lf 16643981356) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1117015867454570648) (lf 891817741525762098) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3178773) (lf 936839987327189028) (lf 3178773) (lf 3178773))) (node (node (lf 84628054252200188107210760) (lf 8264961079325340647440) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 8265105220901695832128) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 945870276460675135) (lf 1892547) (lf 1892547)) (node (lf 3342663) (lf 7674692302657953431590) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 107212852977692) (lf 8117504244514963456060) (lf 4630814725)) (node (lf 10805813401) (lf 9150548914451132366872) (lf 10805813401) (lf 10805813401)) (node (lf 14027366541) (lf 860285394758287372) (lf 14027366541) (lf 14027366541)) (node (lf 1675407238955417700) (lf 747674507715854348) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9887652997285959254020) (lf 105564055535660) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 127554691580040) (lf 7084369471799921393704) (lf 127554691580040) (lf 127554691580040)) (node (lf 16443482329) (lf 118760074313764) (lf 16443482329) (lf 16443482329)) (node (lf 2105591) (lf 1098959680723779604) (lf 2105591) (lf 2105591))) (node (node (lf 14161436819) (lf 1008926176385433690) (lf 14161436819) (lf 14161436819)) (node (lf 16443220117) (lf 7084387489496965791790) (lf 16443220117) (lf 16443220117)) (node (lf 1810525) (lf 111055640977464) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 111055640920100) (lf 3490079) (lf 3490079))) (node (node (lf 3959644171) (lf 9664692240) (lf 3959644171) (lf 3959644171)) (node (lf 1564735) (lf 14362312790) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 1004423677678944344) (lf 7047274535) (lf 7047274535)) (node (lf 3195219) (lf 972870983906426922) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9597689991) (lf 89619862355984) (lf 7748569368537659473990) (lf 9597689991)) (node (lf 1466531) (lf 864776894657429532) (lf 1466531) (lf 1466531)) (node (lf 43435743043599) (lf 105013292859412) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781943) (lf 891789696731381772) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239495) (lf 11678277678) (lf 3154239495) (lf 3154239495)) (node (lf 33538124898341) (lf 819750793317302316) (lf 33538124898341) (lf 33538124898341)) (node (lf 48934106587207) (lf 882810541465698342) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658067553) (lf 936830091722686484) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537345173) (lf 702640709660016656) (lf 10537345173) (lf 10537345173)) (node (lf 1107989974220161190) (lf 8043744282121173909550) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778331) (lf 1004423675799896124) (lf 778331) (lf 778331)) (node (lf 3162419) (lf 909835981346619428) (lf 3162419) (lf 3162419))) (node (node (lf 51129505521677) (lf 8264843990133075312664) (lf 51129505521677) (lf 51129505521677)) (node (lf 1597507) (lf 122604673818632) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004648) (lf 846751500763168776) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3539291) (lf 8117414167024857743410) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155655) (lf 3457387) (lf 945866977925742648) (lf 155655)) (node (lf 270351) (lf 6715398552731947221016) (lf 270351) (lf 270351)) (node (lf 12027736550504384708614) (lf 860285394489851912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2105577) (lf 8560280116893024223240) (lf 2105577) (lf 2105577))) (node (node (lf 92919001391241) (lf 107212853051420) (lf 8560262143176444936274) (lf 92919001391241)) (node (lf 8486322024707362447522) (lf 864776898684125212) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15101206673) (lf 972882532805312532) (lf 15101206673) (lf 15101206673)) (node (lf 141303956185305) (lf 7969885229540465754124) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5435957257) (lf 12886237248) (lf 5435957257) (lf 5435957257)) (node (lf 3154485289) (lf 102262903357484) (lf 3154485289) (lf 3154485289)) (node (lf 66526426882073) (lf 1004411579963850794) (lf 66526426882073) (lf 66526426882073)) (node (lf 3457287) (lf 8117477200926966628372) (lf 3457287) (lf 3457287))) (node (node (lf 12282159239) (lf 1116971880478507024) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 8265006138411358617658) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005126304) (lf 1004421477447696454) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522881) (lf 1098997064119549988) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3219847) (lf 7674728343549600366652) (lf 1597587)) (node (lf 1826959) (lf 9150449835259330035736) (lf 1826959) (lf 1826959)) (node (lf 14698537163) (lf 1004423672310235144) (lf 14698537163) (lf 14698537163)) (node (lf 16443662515) (lf 76969572335628) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 878301994170105896) (lf 13624254603) (lf 13624254603)) (node (lf 2751766537) (lf 11274649640) (lf 2751766537) (lf 2751766537)) (node (lf 8929206034056095482002) (lf 107764957872164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138004951417018) (lf 9003001976861882023948) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 5570224147) (lf 14631067738) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 113258019799084) (lf 12282388627) (lf 12282388627)) (node (lf 67626206978123) (lf 945860937054306354) (lf 67626206978123) (lf 67626206978123)) (node (lf 3293461) (lf 846770192460890148) (lf 3293461) (lf 3293461))) (node (node (lf 119307280490633) (lf 7600896307069098344464) (lf 119307280490633) (lf 119307280490633)) (node (lf 33539064438813) (lf 981890280205271104) (lf 33539064438813) (lf 33539064438813)) (node (lf 1597603) (lf 972891875097378896) (lf 1597603) (lf 1597603)) (node (lf 3260747) (lf 8560136018197622521894) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 878294295977984016) (lf 8560262131081817030716) (lf 10000375941)) (node (lf 10805780625) (lf 981868289972715544) (lf 10805780625) (lf 10805780625)) (node (lf 1810629) (lf 1004410478438940684) (lf 1810629) (lf 1810629)) (node (lf 2007283) (lf 8560036924712169029644) (lf 2007283) (lf 2007283))) (node (node (lf 10537246859) (lf 113260637044780) (lf 10537246859) (lf 10537246859)) (node (lf 32438747504683) (lf 7600923341861002149928) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443449493) (lf 127556167467044) (lf 16443449493) (lf 16443449493)) (node (lf 2056439) (lf 765693304271880212) (lf 2056439) (lf 2056439))) (node (node (lf 1243008891927830546) (lf 123158389555296) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 16376021140) (lf 105564793733166) (lf 16376021140) (lf 16376021140)) (node (lf 68725987057693) (lf 118760074313784) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227941) (lf 120952453529636) (lf 3227941) (lf 3227941))) (node (node (lf 12550643867) (lf 8265105194513416765456) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 136354475212896) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 1099000919389798492) (lf 15638257863) (lf 15638257863)) (node (lf 3342675) (lf 7674692304856976687146) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208351879) (lf 107212584615960) (lf 9002956972751445442630) (lf 11208351879)) (node (lf 10773348921001831055364) (lf 981870486713892892) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092566125297862) (lf 1004400583371014164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528440393833) (lf 972854491232010252) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956871) (lf 1008913530592428078) (lf 9731956871) (lf 9731956871)) (node (lf 3020201997) (lf 927837185984806956) (lf 3020201997) (lf 3020201997)) (node (lf 48934106488855) (lf 1004413778718703654) (lf 48934106488855) (lf 48934106488855)) (node (lf 8657838145) (lf 1098959680723943444) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537312389) (lf 9150287701274697891856) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 1008901982364893230) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 1004413780731969604) (lf 1827035) (lf 1827035)) (node (lf 3326259) (lf 990900775847247908) (lf 3326259) (lf 3326259))) (node (node (lf 51131384569869) (lf 6715371531134182948888) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 105014501302310) (lf 680003) (lf 680003)) (node (lf 136355080093864) (lf 1044909887320260616) (lf 136355080093864) (lf 136355080093864)) (node (lf 3318163) (lf 8117504239017405317170) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 945870276460675128) (lf 1106053)) (node (lf 1319063) (lf 7600842268271616311320) (lf 1319063) (lf 1319063)) (node (lf 1035945575865442498) (lf 882810539452432392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990771) (lf 6567707499954620760076) (lf 1990771) (lf 1990771))) (node (node (lf 756688309476966532) (lf 878304192388087836) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1384489) (lf 136349911810076) (lf 1384489) (lf 1384489)) (node (lf 63228026216531) (lf 1098983322371915796) (lf 63228026216531) (lf 63228026216531)) (node (lf 1121531563521933528) (lf 7748542315054057996300) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 114908697043081) (lf 981891934036115520) (lf 114908697043081) (lf 114908697043081)) (node (lf 3154452497) (lf 981890277923356716) (lf 3154452497) (lf 3154452497)) (node (lf 1549304248486510616) (lf 1004423674591936554) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3293449) (lf 8117504222524730900500) (lf 3293449) (lf 3293449))) (node (node (lf 31337759301653) (lf 7084333429808762830864) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001394393259) (lf 113262583201856) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 1099000917913403462) (lf 942181) (lf 942181)) (node (lf 3227973) (lf 7969759143044550311974) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 7674737350748855124028) (lf 1409359877)) (node (lf 2214830097) (lf 119856968712216) (lf 2214830097) (lf 2214830097)) (node (lf 14027415749) (lf 1099000913752653832) (lf 14027415749) (lf 14027415749)) (node (lf 16846315699) (lf 909804095509135372) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 927848736896958504) (lf 13624369291) (lf 13624369291)) (node (lf 57727112224777) (lf 92367298592808) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564352149) (lf 122608834625572) (lf 14564352149) (lf 14564352149)) (node (lf 14020102025499227619420) (lf 81367618846740) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10134659219) (lf 1335420) (lf 10134659219) (lf 10134659219)) (node (lf 16308920467) (lf 1117015860944044076) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357961242) (lf 1004423675128807474) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490073) (lf 972870983906312228) (lf 3490073) (lf 3490073))) (node (node (lf 972865490711134356) (lf 105562780467216) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 68723839311917) (lf 117661569302606) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258149) (lf 1044949475577888848) (lf 7047258149) (lf 7047258149)) (node (lf 3457359) (lf 9002920926362240368678) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1543577607) (lf 837748699420712976) (lf 8117504248913009967172) (lf 1543577607)) (node (lf 15100813457) (lf 756690502258327580) (lf 15100813457) (lf 15100813457)) (node (lf 990906280788394124) (lf 1004413776973873164) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7986667575) (lf 7231889365801174908940) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537246853) (lf 123156241842220) (lf 10537246853) (lf 10537246853)) (node (lf 102816082649227) (lf 113260972589096) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443285653) (lf 860280998456541222) (lf 16443285653) (lf 16443285653)) (node (lf 2023663) (lf 7969759133148945661972) (lf 2023663) (lf 2023663))) (node (node (lf 86321931657363) (lf 6420151563962208682000) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 864786794288775214) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 134153237332024) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 891816085010481188) (lf 3162407) (lf 3162407))) (node (node (lf 12550627467) (lf 1008885489690476560) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 8265123242996786741326) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 630578718380752904) (lf 16577781959) (lf 16577781959)) (node (lf 3539287) (lf 7969876238833885413418) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1122313) (lf 864780748853870616) (lf 7969939306820854759498) (lf 1122313)) (node (lf 56628540203047) (lf 6715398554930970476572) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 1004406080929234964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621122617) (lf 7305757406889440149516) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13892706443) (lf 13087719478) (lf 13892706443) (lf 13892706443)) (node (lf 3154468903) (lf 837769590141796396) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 1004418176765280294) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105569) (lf 7748479269057321205780) (lf 2105569) (lf 2105569))) (node (node (lf 1237015) (lf 92368640737296) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 105565330604086) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555800657) (lf 972885284470063172) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522871) (lf 972888576092618788) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186389) (lf 8264898033328603856920) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 122609103093823) (lf 1728707) (lf 1728707)) (node (lf 13355992209000575352874) (lf 8560036922513145774088) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3473761) (lf 945859281344233528) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3342709) (lf 972892974139195448) (lf 1597573)) (node (lf 1269911) (lf 7084369463003828371480) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 909832137216704520) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679219) (lf 7453151215494289850380) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 963877533110681628) (lf 2885787659) (lf 2885787659)) (node (lf 57727112241189) (lf 9150512887853136592924) (lf 57727112241189) (lf 57727112241189)) (node (lf 12470512451469747699730) (lf 105014769303588) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615723) (lf 7969930265536739541004) (lf 8389615723) (lf 8389615723))) (node (node (lf 936828446616682632) (lf 1116999922857476160) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362444817) (lf 13825065004) (lf 4362444817) (lf 4362444817)) (node (lf 136903762043033) (lf 122607492333618) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260685) (lf 9003001981259928535060) (lf 3260685) (lf 3260685))) (node (node (lf 48929945329673) (lf 783705508321542160) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150620029098) (lf 136352327729216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 1004423676739420234) (lf 942187) (lf 942187)) (node (lf 3162439) (lf 972868784883171366) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 7748542341442337062972) (lf 2483134469)) (node (lf 4362346521) (lf 8265069170114444247064) (lf 4362346521) (lf 4362346521)) (node (lf 1810635) (lf 122604942032908) (lf 1810635) (lf 1810635)) (node (lf 68727597867123) (lf 990868890009763852) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 24740957921293) (lf 100066497314860) (lf 24740957921293) (lf 24740957921293)) (node (lf 57728185999369) (lf 95668786282536) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443400389) (lf 114355585286180) (lf 16443400389) (lf 16443400389)) (node (lf 14020102025498824769596) (lf 936830091722522644) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12013723795) (lf 981902379597906006) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 7084369475098456277038) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 107764957872184) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3359007) (lf 972875381952888868) (lf 3359007) (lf 3359007))) (node (node (lf 1269787) (lf 117657408552976) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 13825441870) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 1004423677276291154) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 7969939287029645459494) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764852231) (lf 13087408144) (lf 9002983993249698086980) (lf 4764852231)) (node (lf 352291) (lf 756690507627036700) (lf 352291) (lf 352291)) (node (lf 44535523139599) (lf 1004423672578670604) (lf 44535523139599) (lf 44535523139599)) (node (lf 16712130743) (lf 8560054939110678544396) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 878301994572759086) (lf 3154255887) (lf 3154255887)) (node (lf 837765199679471754) (lf 136350717116456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1098997070428668052) (lf 105014500982822) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1958079) (lf 8117369114535909539860) (lf 1958079) (lf 1958079))) (node (node (lf 10537312403) (lf 83572547584016) (lf 10537312403) (lf 10537312403)) (node (lf 65424633258023) (lf 11677958190) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101304989) (lf 891816085010505788) (lf 15101304989) (lf 15101304989)) (node (lf 3162411) (lf 972880879511109668) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 6715317487938654404632) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624304800) (lf 9150566962934502342742) (lf 106115624304800) (lf 106115624304800)) (node (lf 1908841) (lf 666607514057605128) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 7969939289228668715050) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061028098481635332) (lf 963859940656201752) (lf 9002983996548232970314) (lf 9740061028098481635332)) (node (lf 88859811120682653817520134) (lf 8264925057125391384604) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 184723389923344) (lf 1004411578487455764) (lf 184723389923344) (lf 184723389923344)) (node (lf 70926621024345) (lf 7969840193544191967244) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1187857) (lf 1116999922186387510) (lf 1187857) (lf 1187857)) (node (lf 61026049777679) (lf 1008906378532012076) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571270) (lf 1004423674323501094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 7453376399873705295892) (lf 3187075) (lf 3187075))) (node (node (lf 5838659603) (lf 819734300642869264) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023577) (lf 864791192335286326) (lf 66524816023577) (lf 66524816023577)) (node (lf 70925010313249) (lf 1044942878508122180) (lf 70925010313249) (lf 70925010313249)) (node (lf 3391803) (lf 972891874627551268) (lf 3391803) (lf 3391803))) (node (node (lf 103914386137229) (lf 837753097467297816) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459221259480481796) (lf 134155384815679) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 990866690986672136) (lf 7449731119) (lf 7449731119)) (node (lf 3162467) (lf 1044942872669356088) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 286725) (lf 3211625) (lf 990900775847247928) (lf 286725)) (node (lf 8117414157133615939724) (lf 1008889885857513496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504854511682) (lf 122604673597448) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911023) (lf 7969876220142187741192) (lf 16040911023) (lf 16040911023))) (node (node (lf 84122371432581) (lf 1116999920173121560) (lf 9002983999846767853648) (lf 84122371432581)) (node (lf 127005875364007) (lf 105563585773596) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709085573265) (lf 936830092729516052) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905775456473) (lf 7453376395475658784780) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 44531361882121) (lf 1008913531397734458) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176664260774) (lf 963872580610506796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1777753) (lf 882810541734133802) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 7674755343157132083220) (lf 3318163) (lf 3318163))) (node (node (lf 14429659287) (lf 963849490866208784) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 9150566945342316298294) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191888) (lf 1004413780866187334) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408193) (lf 1098993765584617508) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3506553) (lf 1044956066809086008) (lf 1204363)) (node (lf 1564823) (lf 105563317338136) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 972882532000006152) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 9002677717688710758412) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 92369915838504) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999399) (lf 819747494782402600) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309248211) (lf 14965735460) (lf 16309248211) (lf 16309248211)) (node (lf 16846315739) (lf 9002956940865608237068) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 13826023502) (lf 1812111379) (lf 1812111379)) (node (lf 11289920813158002606098) (lf 1015852) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 1004411580500721714) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 972868784883023908) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507029) (lf 9150404794865009737744) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738222026797) (lf 963875881695756352) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 1004418179583852624) (lf 1892515) (lf 1892515)) (node (lf 3162443) (lf 7748479278952925855782) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 878285499884830736) (lf 8560226102284798001212) (lf 9463472261)) (node (lf 10805813393) (lf 963853891463200792) (lf 10805813393) (lf 10805813393)) (node (lf 1810641) (lf 105012756152332) (lf 1810641) (lf 1810641)) (node (lf 1675407239156768868) (lf 6936723446222775697420) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 9887652997286160605188) (lf 107215269134380) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 127554691580040) (lf 100066832859176) (lf 127554691580040) (lf 127554691580040)) (node (lf 14832836757) (lf 122610042732580) (lf 14832836757) (lf 14832836757)) (node (lf 2105583) (lf 7453232284685629177876) (lf 2105583) (lf 2105583))) (node (node (lf 7748434236364146507923) (lf 1117012567442522202) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12617924756) (lf 7600896323561772761134) (lf 12617924756) (lf 12617924756)) (node (lf 68725987057755) (lf 122609103093816) (lf 68725987057755) (lf 68725987057755)) (node (lf 3522847) (lf 114354578456612) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 8043708236831480463376) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 123159932829786) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 1044957723592818776) (lf 6912794663) (lf 6912794663)) (node (lf 3227987) (lf 7231970447087142141994) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10134560903) (lf 107212048400400) (lf 7969930297422576746566) (lf 10134560903)) (node (lf 10773096719422698307588) (lf 10469343260) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100949364644900102929465358) (lf 122605478903828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577650871) (lf 909804095509299212) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723143) (lf 13087653934) (lf 5301723143) (lf 5301723143)) (node (lf 24741897609229) (lf 837765192095219756) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426915254355) (lf 1004410480183771174) (lf 65426915254355) (lf 65426915254355)) (node (lf 8658067521) (lf 945837291111645204) (lf 8658067521) (lf 8658067521))) (node (node (lf 10268876933) (lf 6420169578360718196752) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220161174) (lf 8265105211006091182126) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778327) (lf 891820491177246788) (lf 778327) (lf 778327)) (node (lf 3195187) (lf 936857579513495588) (lf 3195187) (lf 3195187))) (node (node (lf 33537050976269) (lf 9150287705672744402968) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 122605479125012) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 936823494652755976) (lf 16712016103) (lf 16712016103)) (node (lf 3244381) (lf 7969876243231931924530) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155659) (lf 3506539) (lf 972888576092618808) (lf 155659)) (node (lf 188431) (lf 6862972505321892069400) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 1004400582565707784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908945) (lf 666609713080860684) (lf 1908945) (lf 1908945))) (node (node (lf 6198790635083801870468) (lf 783715955829489692) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 117658213859356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712273) (lf 1004421474092253204) (lf 1712273) (lf 1712273)) (node (lf 9445854497302812360920) (lf 8117459182130410602508) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 82209907356971112272592904) (lf 13087801408) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4362461229) (lf 12885426220) (lf 4362461229) (lf 4362461229)) (node (lf 66526963769369) (lf 936853737262678058) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 9002920916466635718676) (lf 3178761) (lf 3178761))) (node (node (lf 14429642887) (lf 79173159059472) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 864793391358541882) (lf 103916399648939) (lf 103916399648939)) (node (lf 9445746397715736690848) (lf 1004423676470984774) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3547567) (lf 1044956066809085988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7969876248729490063420) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 864774699660869656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893197963) (lf 1044940126038065160) (lf 13893197963) (lf 13893197963)) (node (lf 16577880275) (lf 846753699786424332) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 864783498371137576) (lf 11476787339) (lf 11476787339)) (node (lf 7046766629) (lf 963862685005742120) (lf 7046766629) (lf 7046766629)) (node (lf 14832836819) (lf 122608700391460) (lf 14832836819) (lf 14832836819)) (node (lf 68727732084829) (lf 747678904554389524) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3422773267) (lf 14631329882) (lf 3422773267) (lf 3422773267)) (node (lf 16308953267) (lf 1008923970718318636) (lf 16308953267) (lf 16308953267)) (node (lf 51133398212635) (lf 1004418177570586674) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326229) (lf 882798990016725028) (lf 3326229) (lf 3326229))) (node (node (lf 119307817394313) (lf 8264979093723850162192) (lf 119307817394313) (lf 119307817394313)) (node (lf 68723570860077) (lf 9150593972437638709312) (lf 68723570860077) (lf 68723570860077)) (node (lf 133056343589026) (lf 1004421478118785104) (lf 133056343589026) (lf 133056343589026)) (node (lf 3293515) (lf 9002857875967457067046) (lf 3293515) (lf 3293515)))) (node (node (node (lf 882786900221427845) (lf 89619861700624) (lf 7969885260326791331908) (lf 882786900221427845)) (node (lf 12953329817) (lf 9150593950447406153752) (lf 12953329817) (lf 12953329817)) (node (lf 14832672909) (lf 891817738975625228) (lf 14832672909) (lf 14832672909)) (node (lf 2040053) (lf 6567806579146423091212) (lf 2040053) (lf 2040053))) (node (node (lf 86321394720901) (lf 113262784528428) (lf 86321394720901) (lf 86321394720901)) (node (lf 25841543503883) (lf 8265006128515753967656) (lf 25841543503883) (lf 25841543503883)) (node (lf 16443482309) (lf 127558314950692) (lf 16443482309) (lf 16443482309)) (node (lf 2056431) (lf 6936741465019331723284) (lf 2056431) (lf 2056431))) (node (node (lf 1243006692703223812) (lf 136352529088632) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134153036513428) (lf 8043645202929371578414) (lf 134153036513428) (lf 134153036513428)) (node (lf 1567320846489067610) (lf 122610042732600) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3260709) (lf 127550328602660) (lf 3260709) (lf 3260709))) (node (node (lf 14698127515) (lf 9150548910053085855760) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 15033401440) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 1099005867393450088) (lf 15638257831) (lf 15638257831)) (node (lf 3359063) (lf 7969840210036866383914) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 819744752580083736) (lf 9003002008747719229510) (lf 13355835527)) (node (lf 10773348923200854310916) (lf 1008892084880769052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8191291231262545068174) (lf 105013293023252) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440393785) (lf 990868890009927692) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11745239183) (lf 107214061666350) (lf 11745239183) (lf 11745239183)) (node (lf 4094009357) (lf 1008901980485435436) (lf 4094009357) (lf 4094009357)) (node (lf 65426781003847) (lf 936853736994242598) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105593) (lf 7305757411287486660628) (lf 2105593) (lf 2105593))) (node (node (lf 10537312389) (lf 756683905188560912) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558553) (lf 1116988373421981742) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 936856487451033668) (lf 1827031) (lf 1827031)) (node (lf 3359031) (lf 1098987168514752548) (lf 3359031) (lf 3359031))) (node (node (lf 85837127663781805736280084) (lf 7084306412609045069848) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 122608700391487) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 747672308692598792) (lf 7449960523) (lf 7449960523)) (node (lf 3375457) (lf 8117540267814424346674) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 972891874627551288) (lf 1138821)) (node (lf 1319055) (lf 8264925054926368129048) (lf 1319055) (lf 1319055)) (node (lf 963883583311200390) (lf 1004410478170505224) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986913395) (lf 666609714423037964) (lf 7986913395) (lf 7986913395))) (node (node (lf 756688309946753158) (lf 864780749122306076) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2751782949) (lf 10469998620) (lf 2751782949) (lf 2751782949)) (node (lf 50033618214931) (lf 1099000914557960212) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153058410315186392) (lf 7969903243938975268876) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 114909770817673) (lf 1008911880586788928) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362461201) (lf 1008911876090232876) (lf 4362461201) (lf 4362461201)) (node (lf 15101272279) (lf 1044940128319766570) (lf 15101272279) (lf 15101272279)) (node (lf 3326217) (lf 9002947938064399990804) (lf 3326217) (lf 3326217))) (node (node (lf 31338296188949) (lf 95667175669776) (lf 31338296188949) (lf 31338296188949)) (node (lf 102816351084699) (lf 117660629778496) (lf 102816351084699) (lf 102816351084699)) (node (lf 827459) (lf 1004418179181199434) (lf 827459) (lf 827459)) (node (lf 3260741) (lf 891803990382542886) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 7969885255928744820796) (lf 2483101701)) (node (lf 4362346525) (lf 123155503644696) (lf 4362346525) (lf 4362346525)) (node (lf 1712331) (lf 860268902083624972) (lf 1712331) (lf 1712331)) (node (lf 16309182643) (lf 936825693676011532) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 1116999921246863400) (lf 13624500363) (lf 13624500363)) (node (lf 3825541129) (lf 6715398561528040243240) (lf 3825541129) (lf 3825541129)) (node (lf 14832787653) (lf 111063492804644) (lf 14832787653) (lf 14832787653)) (node (lf 14020102025499227619388) (lf 846758097832935444) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10403094675) (lf 1597564) (lf 10403094675) (lf 10403094675)) (node (lf 133603213631667) (lf 123153624596524) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 1044957721042681906) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522841) (lf 1044928579017981988) (lf 3522841) (lf 3522841))) (node (node (lf 972861642219094152) (lf 7600923328666862616592) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723839311901) (lf 119860592590926) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 1044957723055947856) (lf 7852564549) (lf 7852564549)) (node (lf 3490127) (lf 7748569350945473429542) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 837748700024881168) (lf 7969939303522319876164) (lf 2617319431)) (node (lf 15101075617) (lf 6420223628153316507676) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 936853735249412108) (lf 1695823) (lf 1695823)) (node (lf 16712130803) (lf 7305676342096147333132) (lf 16712130803) (lf 16712130803))) (node (node (lf 702640716170477700) (lf 123158389325868) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102266259726498) (lf 117659019165736) (lf 102266259726498) (lf 102266259726498)) (node (lf 1098999269854691524) (lf 1004396186532397094) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023647) (lf 8117333085738890510356) (lf 2023647) (lf 2023647))) (node (node (lf 10268876947) (lf 6715299469142098378768) (lf 10268876947) (lf 10268876947)) (node (lf 31339772796951) (lf 113261375242286) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810651) (lf 134155384815672) (lf 1810651) (lf 1810651)) (node (lf 3211559) (lf 909830483788398628) (lf 3211559) (lf 3211559))) (node (node (lf 14698111115) (lf 1116971880747565072) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 981897976786665550) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 6936606350433440595976) (lf 16577781927) (lf 16577781927)) (node (lf 3178841) (lf 7969885246033140170794) (lf 3178841) (lf 3178841)))) (node (node (node (lf 22541666230281) (lf 878307490654584856) (lf 8117513259410799607882) (lf 22541666230281)) (node (lf 88858040197222780681601030) (lf 7084333436405832597532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712209) (lf 882810540257738772) (lf 1712209) (lf 1712209)) (node (lf 66528306077785) (lf 7453331359479384997900) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745222791) (lf 927848737836482614) (lf 11745222791) (lf 11745222791)) (node (lf 3154436111) (lf 864791188308672556) (lf 3154436111) (lf 3154436111)) (node (lf 103367511432038939215052822) (lf 972882534013272102) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105537) (lf 7969840197942238478356) (lf 2105537) (lf 2105537))) (node (node (lf 3691192343) (lf 7600815242275805528080) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 8043645207327418089526) (lf 66524279136281) (lf 66524279136281)) (node (lf 70925010313305) (lf 1004421477313478724) (lf 70925010313305) (lf 70925010313305)) (node (lf 3178809) (lf 990902974870536228) (lf 3178809) (lf 3178809))) (node (node (lf 103914386186381) (lf 9150341748868272947224) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 122609640030271) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 765686707202113544) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 990895278289027128) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1098993765584617528) (lf 1138823)) (node (lf 1269903) (lf 8043600154838469885976) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 1004413776705437704) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 7674512144379207122956) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033271307) (lf 981891931620196380) (lf 5033271307) (lf 5033271307)) (node (lf 3825541159) (lf 8043744272225569259548) (lf 3825541159) (lf 3825541159)) (node (lf 12470512453668770955282) (lf 122606955348004) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615707) (lf 8117504218126684389388) (lf 8389615707) (lf 8389615707))) (node (node (lf 936836693155233932) (lf 105564056027200) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4362412049) (lf 14362001452) (lf 4362412049) (lf 4362412049)) (node (lf 16711950553) (lf 1004406082942500914) (lf 16711950553) (lf 16711950553)) (node (lf 3293453) (lf 91263223513124) (lf 3293453) (lf 3293453))) (node (node (lf 48932092846101) (lf 6863008529720864587792) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150620029082) (lf 12885917760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876579) (lf 1044946177043005514) (lf 876579) (lf 876579)) (node (lf 3211591) (lf 1044926379994841126) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 7969903270327254335548) (lf 4630618117)) (node (lf 6509830169) (lf 9150512885654113337368) (lf 6509830169) (lf 6509830169)) (node (lf 1663117) (lf 860278797688422412) (lf 1663117) (lf 1663117)) (node (lf 68727597867109) (lf 1044912086343516172) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887580933094851559428) (lf 107214597963820) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 128104447402121) (lf 7600842277067709333544) (lf 128104447402121) (lf 128104447402121)) (node (lf 14161584277) (lf 122609505796132) (lf 14161584277) (lf 14161584277)) (node (lf 1007735) (lf 945837291111481364) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 1008923977362178134) (lf 14161207443) (lf 14161207443)) (node (lf 12685041813) (lf 8264961095818015064110) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956933029675162) (lf 122608700391480) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408159) (lf 103358120001572) (lf 3408159) (lf 3408159))) (node (node (lf 1946378259) (lf 119856431841296) (lf 1946378259) (lf 1946378259)) (node (lf 12685107357) (lf 119861129461846) (lf 12685107357) (lf 12685107357)) (node (lf 7449944167) (lf 1044957723190165586) (lf 7449944167) (lf 7449944167)) (node (lf 3293521) (lf 8560262118987189125158) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4764917767) (lf 981891930814890000) (lf 7748542346939895201862) (lf 4764917767)) (node (lf 417827) (lf 783712100156801052) (lf 417827) (lf 417827)) (node (lf 61028331806791) (lf 1044940126306500620) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880279) (lf 6936777489418304241676) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 878304193596047406) (lf 5301739535) (lf 5301739535)) (node (lf 3020251173) (lf 11275305000) (lf 3020251173) (lf 3020251173)) (node (lf 1098999269451923604) (lf 122606687027238) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9445859000902036996286) (lf 882786895388934164) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1220755) (lf 8264825971336519286800) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855638) (lf 8265069182209072152622) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810589) (lf 1004411581171810364) (lf 1810589) (lf 1810589)) (node (lf 3195179) (lf 990895278289027108) (lf 3195179) (lf 3195179))) (node (node (lf 51129237069845) (lf 7084252369413516525592) (lf 51129237069845) (lf 51129237069845)) (node (lf 140750441922748) (lf 981902374833176662) (lf 140750441922748) (lf 140750441922748)) (node (lf 1621361843598311524) (lf 747672307484622856) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391835) (lf 8560262121186212380714) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740061028098951421956) (lf 963877532842246168) (lf 7969939310119389642832) (lf 9740061028098951421956)) (node (lf 100617059377319) (lf 9150368772665060474908) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513262256791076880) (lf 909808493555867668) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 66527500640313) (lf 8117414146134136815628) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9346855575561) (lf 107214598537270) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943849737030778894) (lf 1116992771199516716) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191327264458147414166) (lf 1098983323579875366) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 7674737328758622568468) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 837748699420786704) (lf 5838921751) (lf 5838921751)) (node (lf 66524279021593) (lf 117659958689846) (lf 66524279021593) (lf 66524279021593)) (node (lf 106389051217826615441096736) (lf 1044957722250641476) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3522875) (lf 990906273405468708) (lf 3522875) (lf 3522875))) (node (node (lf 121508719730829) (lf 864774695634173976) (lf 121508719730829) (lf 121508719730829)) (node (lf 1459221259480481796) (lf 860264503768612872) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1958119) (lf 1044909887320424456) (lf 1958119) (lf 1958119)) (node (lf 3260771) (lf 909835981346619448) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p28843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20e43b74811902220623f4c8110fd11f6e40887da8fcf207c3f347bd903e1ef23d5c81f0f551c6e40f871a8fb320b43ec47bb905a1eea3bcc82d0ef11d1e41587468df720ac37d47c390561f0a360c83f0d81203e42186c0901b20ec360480390821b02400c83d0d811ffe41b86c08beb203c2fa47fd901a17d22d0c7ff0b411d1e3fe85a08e8b200c2d0474390021682108c74504211d063a182108e7b1d1c108470d8e820842384c73d0421018e386806280271c2400947058e0a004a380c70100251bee37d801287170f241c5438d87920e3229ac5650a6913ce2b384f289eb159c27a44f78ace13da235c56908d511a62b48468884f0fac213442b87d610aa212c3eb0849127e1f6849e8b03158c2c0457f8ac615fa88cc24322490f8e12b83e2a22f098488b50fd8ade43f2169c5f305a543d612990f4a1df18dc87750cd87ce433286ec3e921b943962b690e4a16b0f5485a430787aa0c1a23ac57108e90b6613182d885af098c16b453b8ada14ea219c3f3086511be2b8846e88db15c423644738ae211ca1b2c3d306c90da61e9836886d70f4c1b543a387a20e8a1cec3d107390e6e1e8839a85230984148428d84c20a32149c26105250b6e13182da895b0fd4256428b84c20a2a20dc3f1083514162b785048a0715bc28145018ade14021b1c3d306c50d9e1e98366867b099419e42dd84c60b7220cc3f1083110561f88414882f0fc420b44fd8ade13f227fc56f09fd0f7e1e783de87bb0f3c1ee458b8ad6162a850c6012141150e2b685428a7f15b429f453d8ada14f22a0c56d0a8116262b585888b0f15ac2c3458d8ad6163220ec3f10839441e13191068b5b16b488c50cf87a6433a8a2c6030c25450e193876502a14506090806d051d44fe40a8642a27b068c89dc7f30e672094399430985160a442e983088e7f1cfc10850f9a1f210023e9c7f90fa51dc64128770a273093409051378c86100489ac799103544ce09483fea263093c1f0512f8e5a206a896c5d70b9e1a4220ec0730bb21072895c0f701e600ba894c5a5004a0a3a893c3d30cba06141b351258ac61bb42c0512387aa03bc85a5121846e0ea488fc1c103dd1cee3c7873a8b0b158c2c2511d8b9e17b2562c5ff0b5d28761e9818506c527be3f98823904a208a4f6ca1d158a27bc1b889ec958b0df41bb8ac4943b0dfc1ba837b14392b26091879087ff0f9c021814f21f20ffa4fbcac913ed446e1fa83ef09b944662d2802505210e7e1e8839e95a3084c10e81b095932b441bc836f15912b46568837316f528b610d8229036127de51189f706da28b288bc069052144562eb85d30dbd0c9e12f8326a227202c38ac7ed0e29444602481ad0129443e1b48185031a0252886c3f10b9a1062885ce911d321164750510984c2173c14643a187a20e82883c0b705b50c2e1ea830aa20b0f3c12483dca20716cc2f2451589ca1452880c50d0a162f321f1c6f907c53b362d983fe9bab042c0868dd49bef37dc766819d1f8943fe36686c30d2d43f60c3850085a7097405282d28f331fb43cc472d8fda1cb287dc37f0c8543e63cd872f8f061cba87bc5a30d59428e2ec90a2a1eb03bc08f50f38dce0f6a878c25307c11d9609187248b1f0fc42b8856f083906ee37c81ba824720ac3b2411d8246085c08e41bb8ad6095c2c741b7836e08540dd50ef828a12b21afc3cb06bd43b634c879287fb00e41fe4339805e060c19c83668ec320e43b050eb8fe21ce64198738a163143c858428f84c20a3a851c261214543a61e786f307c5439e1e783e288e315c407d8470a1cb1a9c253853ea1c71e2c3fbc7f90fed04d60268135005d082e2b683d10d561b7a104c2090426082a870c12902a1437e2da826ca1bb171c030840ca1b701ec388c74b0d3320b438846958d321b1434a50d984b20ad413650d7855e0b7c13543f987ce0fe286ac2af1e9510061f384008e5709140da47038f2e1c0c395815083e7035c0f981f9045d434e0fd811301ad4346157826aa19f199c0c883668f4f1e9c4158790a19b16dc0218400a197183430586dea19304ac0a850c78b7209ba862c2390422160439e88390fdd430e0a890c18e9e42fe408872a8fbf08443ef88330e7d42f63d3882b0e3142ee0bc8651034a1a1485cc7350ff2209a85bc217042a0c2c36a8368a16b180c18550b1879605dc32983610d0a1dbc41c8820813302ac06b40978132005404b50ab8ad6163a09bc6870d1a1b7a003c007000a42c209ac137026a08ba3aad0ab0ea911c63048470a1670f5418450b18c3a0c9a857c18503611d6e2b884708e171c2c3ad47a38fda1e8a3cec82b0f4d1bf637e879ca15b001c00085c504f542ae41588048ebb20ac3ae50a98f3e1ea2403c187045d1f2638187c88013002400085c308151bfe37f88068ed31c0c3b4479f8dfe1e7a853c7ab103e1f1a3abc757105a1d9a3d7c82d0ead0c161ea83048e0f1c1c3d7475f8eae20b43af50a590561d52391c8130e45033e12380cf0405062e0c5818f005d060e0c68189005d06060c18181005d0f861e783e0a14701cc14850a18ada120c2168470a13f1dec41c882ea13b020c044802ea137085410e8206a1331b2436383f107e611d284bc5b10cf2190284ac261004a16941495093842e087c103426b84b209aa848c6cb0d8607341cf43fb87ce0fea847c24307b5) (q (ReplayFast.packedGroup 6 0x2d4a92fc3d107aa497a932c3d3079e498e58c836f15fd498666a912f87a20f5416b50fb8c3a04a489783270ed6048c396881521f6053a897c37306ea053c89786428e9b123c08f471b8e361d3292fc0ab05b949760f48150a183053c8608812a4b7010492cc14f218209b292bc5c3220549560d682c0a4a7173420d52518c4a04cc24e524f84de4936321924b90221d3a924c38919a9491e30e8642a48b05ac0da524387a60f54034828a93ef12244fb52178a1a485a920c3c90d421ffa91fc76f0f0948f6022923b87f245a4135523984c6098418351938dee423a31ac635232548de35086ba866b0cd40a3862b069948d60208266a4671bd424652318d8a140a917c255092248b637a90aaa457085c3ad47b58482037c3da8584a453093c1ee5227806e0ac42dc922580fa1c44136522380ae00e403e90ed07f548860ec86ab0a7d474637291d0a43f1bc4349521d81d603b4017438b83821a841c551c184ae470290dc25321d148661dc82cd22fd07c62a681f0a42f05e432884f4a42b0c8c31d834ea42716ec2005211a4220aec1568f4ea42337fc1578de2a41f20f42c047758eea1fea906c183005e0cb41b341358156098c09a514d8472070c2a4914d0b0144161bb9104a2b308e42a69158a4170ddc0bb865306c1482651b91b1a2022f02599c69f236129ce9048b330a9229ca904c5470a9a29b2903c0b305b548168fd8ad6a407064428249e98a8e27a2900c69f22b147fe11f81a4a3fb47ec5e1850f146547ee284850b147147e63288682a20b05dc89d41438782441209fc143027e08ba8fbc04b012947d612990e6a3e7005c00f8094a2771ba411f850f227547c612991ef8dee439a8f6c1cd077e08028f5c3d1039a08ba8f4c1cd0741479e35485ae94a7294c2a38a4aa3cb182407d8472a38f05fc8e351e381560b628f0cbcd02d3270c23c8bba82b305640b4802ea3bf011c06b51dd894214028edc05704f9472630491c8a3b31a7c35d51d7809202423dac4670f6a1fd20aec1c902ba080a8eac1910a05474e0c38502a3a3160486386b8a39f1dd440751598dca45628e6d12b0615472e1fa83f30a79472607d830aa38f19541af51c588e2441c88751bf885a46fa3dcc73d0f71470e0bf86551d99470637c858ca37f1b0c3638541237b087c3ad51ada1ce1b1436391aca37720d40f851b98df2156c2c651b78b6610028dac04d01ad46ce1e4877b0e120e2c0ba832306cd46c60e18534a35f087c2a051ad84fe0c2c1128368a3571764039841aa21f03ec88751a98dfe1e4a8d3c07504e21774163433986720b02125c24b22f946561e89194a34b431c2c051a3843e048219cc121059203b42f482930b5e198419c51a18fa21fca8cfd169080146763e787ef0b0943c637b90f0871b07041c6519b8392072c017519983a208ba1c6c3b10719465e32f86dea32b1aa41cf91938c621b7a8c8c5e5231f1bfc3a5518d8f16462e3fb8584a31301ac04851878df61d241375185846a460c1d890d2a30715343728582a3031b3c1d0517f83820e36350838ca2fb1bd42c6517b8c0603bc3099175024139661768e58900f15bc403455d8dea15728bcc6f70c2545de35d88190f0d05860b08155005d45d615f90b4a2e720043e884f6a277161489d81a482df03540b78202a2e301d413882c4a2df16ec8b6c04522d70fe413691698ea61e6a8b3c22503611cd61ed8735034945960c18368a2c71aac2a150d38d42153437290d2a2c306141b348358e7620d28afc18506d14576034828ea2b71804078811f087e1d6a8acd0d30b05455e2e7828e8abb092c2ae5155848a05941015153885a11c28a8c1d90d5615028a7c0ef2165453687581f0a29703bc8925149a1c6160a8a3c1c103e144fe89a83f8891b0954246858c8e6b1cd43c551258c0642ca887c609216543ce2e79116a1c31f243cb50df8f8644fa86bc69f0a69434e35d90c790321fc21f1c3cf07c515762ae858ca18b1ffc3f750bb8e121fba85bc24921cd42c60328067045d423e12790e69d9b084440149f78c0211ca4f6c5b7226d210e37288418a9a160241fc603060d20f63bf87fa83e701340f9433987a60ce241dc56321890c26130830890730f4c88748378a1a42ea419c377216120c601c8ecc905b27b44fb482b878e43ca1fec3e707f9209610c90b6903f0104863481384b2437a3fcc04721a51fb602190e085a316d486b426784b2099a12ec25d05a1160e2b18582880f0fa4203440d87d210321b0c3cb06c109f612d827c84f3096c13c427b84b609ea13bc25b04ed10a61f5842885ff0f3417f426d84b209b2134c25904d109be12c826e8653097c194432584be0c923f1c3c7211d0f6e1e383da8f1f010c1fd449d87da1272204c3e90811102e1f4840a881f0fa4207449987da126224dc3ed093514ce2b2853288cf15a4233473d8f1e1cf23c6c78f0f191dfe3c7877e8eeb1e3c3ba47378f1e1cda108c7f904211ede3fc87b68f071fe43f147358ff21cd2009c78300251d8e3c187628ea71e0c3a947218f061c8238bc7830e2d1db63c1876c8e0b1fb438247bf8fda1efa38fc7ed0e3d1f2e3f687ca8ffb204c3fe40639026018a3dac8130f691f4641287d0903320cc418477d90661df23ffc8390ffd1c2641c87088fbb20e43ee47cf90721f3a3d9c8390f651dee41c877a8edf) (ReplayFast.packedGroup 6 0x442414a82bf044e1b2c10c86d9180a32945a98cad099606e43498cc50cf6068451c4b53980a16dc95189ab88021e6c38b807b252e04342258cba823326ac08c84d519a104664d5811908a213541768c62823326ac22883d301c20f5488482bf0456086408c82271356132c0dc8d0516a635541a28d3a96a70f4c5a98d11062e254c1b7897c9a230f4c1ea89f906de2b925a9c3cf16a534161e983d522120afc11582190232089c0dc83cf225e341468883d916a726044ff85eb16a534466aa83431a3534161e88d1107b230446238d05020a0e244bf4d11844e08640dc83d1079e2c0c4ff83891a0a302c0d08d10935726ac6568d3d1b024a7c1a18d21068a35641ec83d1079e44bc58183891a0d4a3e2258d6e935726ac2dd83d301c20f5488482bf25464a3a4dbc75304d926ae1e980e107aa442415f822b04320f3c6028ca519a226ac08c929718760d1465483d905de26024d5c343194226ac1a28ca893570f4c07083d522120afc6028bed196632941e886dd045608641e783d9089611cc65d8121021a26ac4db838908b232748c88cb6a547011401c8c04a5432dd41bb8b9ca53f0b7c8978d06a53b04ac6e0c3d107a649d419e862d1b814a6e094812b194249d46605299813a027c68391911ad54a5e0828c3a87771acc1dd529580721004876807aa5270b7c8978d04a5230f4c1ea9109194a01142dd928f852a45aa932c2bd00721e6c3c987170dfe01f41bb910296a7064c1e983cf16a6499493dc37706fa2bda5a9c3d5079e0c741888a8d16a549de61b9277189d31ee03d807f00b2066c63d4d419a82311c02c927aa51b4a342da85b319594a366be85bb19994a2e3b8870ca5132a9418b8aaaa50f0f441e9813906794a1602481ad01214a0e0bc91f9250342e40d1527f9022190a93cc04524f209b293ec05900f94896020819b0562489293dc10500f5340e266869685a30b448978d02a4f31d2c37f9256a4ef0164938c19b00f949be04e80c0a4db2fb41e983d50b7a170c1498069183149863cd8753102546461e883d5016e0b728c5c7d3100534c601b88129a5b187430d8d31096234b2860d18f0bc533fe2f9842899f700dc01a8c6499ef462c3b94cf38526168c19e4cef8a1e2f6a61fc5b1187d33ae206849d0f921e82672c5b52322204a670c50b17c533562dc826c939b143428789cc939f273c4b0850b13a532662b480e90421255e4ab837112b531a609490c0987f18749244bed87a60f54072c5d900e60a4a070c0e119ca3264072803d17d903960728cef01c233942288439187e33ac04f8c6919aa1d4438f8cdd8216030266acc3f24da31a664c912f05ce3352072c0e108863392070cc99008a16ec0728c6901c210043cd87970ea62044136826f24c233841a28cdd19fe0dec938864299b316ec40fc04519b11f9e0d0807c8e5301ac20d41ff814a17cc21540e5a4f21ca467d81ff0e9e204464c80410ea21cb40a780e5103e1f9c67f481f81c249c4321837d19b91f9e64c804124f21ca467d81ff0ea21cb40a787e719ee067c66e47e78e52131467d40e599321ca40728cfa83ff07fc64c804101ca09ba0ffcc9907a20f3c930912f19c233541738c3f03fe0f0a394cc990082038412c872919fe16e43f38cf3103d1f9e64c927900821d44396926e8e53326402080e10e5233942dd87e70ea209bc679c31904d91f9e64c85bb00822cf2394c5450da6088432784c9097a33dc679853f24ee49e464c804102a21c9439487c30fce10e467585290aa2126c2848bc8a4df49dc0a852498cee190a66cd19f04dd2cf63cc8400951b0f4c1ea83cf167a0ddc50840e1993249bc9249279193201040a480e10b2a16ec2dc8ce519fe33640a887250f86133c546821904422482546ccfb0d9608641e78a8d099212f42c58cf31516151c24f4cd999323364070527783b60f441e781eb0786338266cc5bb19ca492466c844d19f5336664c85bb19ca07a45f6c451187d2486228820281cb16ec2268ce481c33264924804104de1d4493b8cff19b21cb464c804124f205440a7823304b22fb41e883c507a60f541e7864f176624845c78b7d16aa482c0e081770ee6084407280e10e09336693b8cff19324924020826f0ea21cb493c83d1079e053c0a8927b19b233841d88b8a99b30d0466e8cd9033e189467b84b319e549ee93b8cff19324924020826f0ea21e6439687490f8649e40a7815124f633740cf84c519ed49ee92492791932010467d854b0802127c67284bd19e549de9388c9924920104137874f10221d443969276a4e318749388cd8a4ef492493c83d3079e49dc5ba5279825604a4679927519b149de3218c990082053c1bb8cdca4eb0f441e99273828a18dc19e527187a20f4c30a861b067a0514679524998d23264924926fa25e0b7c66a5249a4e6492419f8cd9068a33fc30e8c990b7209bc3a788110c8649cc924834519fe337433d8cf7193216e413787510f32132c2008ce4a49332641e883d319c249849248cd9068604e466e8cff067a16e430a927304de1d3c408926f24e2190a939cc99007a011461f845119c949c63598cfb0cf6131c67b526f87a20f4c09c833d0c2a32641a18cff0b721912924d24919c149b664c826705563372935c26724d31c6c0605249a4c20f441e78b03225e4922930cc9905ca4982933c9b90622))) (q (q (ReplayFast.packedGroup 6 0x310c1354c27801226ac2da80e104d21d243a8874b0dfa1c7c3cc86ff185e309c93685e2984f00244d585b501c22fb46118d6708a2313c083926e983300244d585b501c22fb460c8075006e09ac3a8874b0e3e1e6437f8c2318c6359c2288c6f189d306662383c501c22fb41e883d307aa349460c8c271a15311e00489ab0b6a09a4621c74b0dfe318a613c2dd00d2009c6794c118ea609a2606c9ab055e00221e2c3c50233046436e86cb1821302e03d91130bc52fc61fb8c0d00110f160048c0b078a44bc5f882df18852fc61768008878b302c6238009135616d412c80e117da0f146468075056a09ac3a487510e961bf438a87990dfe308c5f88d671896309c1f485c324fa4a64206807b0bca08ec0bc86fb01fe04bc099873d0faa485a646cc47001226ac2da826f1816311c00489ab0b6a1d443cc840118431d2c37f87510e3e03844d5926d001216d46258c152532490c03480c1018a0a5469e80fd021635bc2238d7903d231dc9428d750cfe1792605cc47001226ac2da80e117da302c6108d670b86325460a9243052a323264ac9ab01c22fb46b385c3001216d415a8c8da18209aa610cc0b188e00244d585b5233e00244d585b504dd302e62380e118ae302c9218295001226ac2da8c1da4c21002605cc4718ae03848978009135616d45f684010f221e746468c19181610fc2258c1d184202942f98459085132363cd8753188e00244d58c5f856a204a62bd29f0011311e623800918a701146064c47801200dc01e8045135616d40708c2f0f4a1d4c13482950566490c6238451182930be07089ab001200dc936803d008a00045f68c531ace312c21f844b1ad630bc6b74c5381c226ac004803724da00f40008bed08a2110c21c8c4f18ae314c617c459081530062598696935726ac0048119008a00f46be845118bd26ae61780e11802490c14a81190012099c3a88c950f32317c64684511355325608c912f1a2e0274004803d185e1d4438f87990182042c6da8443251a26aa617c11900120b7c64a4c01823203845f68d9100121b7411583d5079e30bc01b8c01191a114421f844b1afa11d46cf8db5184611645ab8b950f361d4c187826e991b0464228928c980304646178c5f191a164c6004c8d8232317c67d8009185e00dc6468d111a2e17cc6cf84391afa09bc8b48c229a2333ec004803707a20f5416e809b055a3416082926904d533ee004811905ce32568978d16980304640708bed1b2201642c8928d088610e46da8d9f08b2027c600840a991b046462f8009185e00dc137811901c22fb46c887490ea21e743cc8c231afa110c21c8db51b3e1164642c09f0851308e0048037080126ae2008d7c801326ac08c80e117da333465985c31846321421f844b254616cc65b8cbb2486116414a80090dfa20142f14c239356046436e86cb187600fc6114c8588a232b2637c0e117da306468581052322030404f8d8498c7170c2f14c338e321e742144c27982a01646b349ab9356046436e86cb184732b4608c4430c253006854842893570fdc08c80e107a60f544d5924300d20a54149928d199a16f45ffc40116a71e4c37f85e293570fdc08c80e117da4a346668cb3180a016415d89aa823303841e983d52212173c15f82950526014408c8b53180a32946328cfb03364a6c03e8713217e053a5a9c11901c20f4c1ea85cf052601448848295057e309c5a985bb0b723034133875117fe1c5463b8c0118de325426487e71919303689782ed05be4a7c2288c4297ff038408c83d307aa44245a985b9182216ec2cb82bf184e09642e782930042014414a87490ea2308c6068c150df6114421c8bff013e3072611c71524e130461e983d522120a5415f8c112526308c388923496a70f4c07083d522120afc08c8c27052a2d4c1364c27808233ec6004b5396a6046407083d307aa173c149802122120afc3a8872d0f32318c6088c01186601042008c15181a13246138c7b833e053a606c129025637046064c638ea21e641fe80e102321d4438a8c2307a60f548848cfb0b9e0a4c028829517da489463d8c77020a043493b8445190930ae095814e98470f4c1ea910919f6173c1498051052a2fb49488c2a96a704641e980e107aa442414a8b5319f609b408c8b530ea21e641fe871507a603841ea910919f6173c1498051052a2fb46118c2b9a7a01ec6a084451a09308e3a7881118462d4c08c80e107a60f542e7829300a2489463b4c23889a18ec08c8c23069a49d426d4c2387a603841ea9109057e089c10c81190362173c149802117da0f4436c850709621414611866b0c86185419e8d2c98471b2c10c8525091616325a9c11901c20f4c1ea9109052a0afc600804104da1d243a8874f0f861cb43cc8811219a305463184b10986308c615861b02564324322854b093d04661e980e107aa442414a82bf02322d4c2dc8d111a363054951916a9a372d4c01b8d11023216e407083d307aa173c149805122120a5413687510e2a1e6403d83fd020a04349478c4a9a2304645a985b901c20f4c1ea85cf0526014488482950996318c01b844304da1d4438a807b00fa34140d0810d1b5534160868d4898c70f4c07083d522120afc6138c110cf61b2c36c863b0d262fb422186dd04561b2c10c8473024242ac8f08c2096a7046431d80e107a60f542e7829300a2) (ReplayFast.packedGroup 6 0x15345264a258a92152c5284a219aa6372c10d8223144205c41024a2184521b5c2b6834107820d9c5108a1f14520dc43278a4a944315ac2b68a25145628841b8864f149d28962a38a2f144a0dc43278a52948314946e344178ad615bc2b684171482290c5228dcb0a8e291a522c4170d9215ac2b786d7148a1314660c6910a4929162268d7f0ade105c6a986c90dae371c34b8a450cf6373c5f6c4d30972324c6df804317c304ac5efc78f153f2fb43cd4417953e2f7c223843d1b6e368465b8db7045a15bc10d85710236020420b8d9308b22ed25efc453153f15ac2b7856d1b962a7c5ed8bdf1542152c5f04bdf84462f7a54fc223153e2f7e8aa80d3196e2f7a54fca9f1b952a8e64a84de953f2a7c2b7856d15452f7e2258db695472f7c2a48aa2953f15bc2b685470a9a2a7a65bc56b0ae215bc4de8bc108f22ed2659c48f0c2532a62b5856f17813286335856b0ade143c8d84c8d80d2025263bc13b09592026408880898cb31946308c8d18ed32561fa90ee991b0abc61e4c778b6610043cd875304da30f2637cc51083a3102632c0451879315e035841698a731746e58ccb1af60bb42d982af24791af637286bc989f1aac0ec83a0800f16dc40a881b02461e6400384008abb122c2ae4c4b8c461a8419449e984c20b0a4f1c9e313d22792623c6ef0d2d1d96094861d029e1d9419449cf8b6619fc15385e4939b27344e74c458b624922621c38705b530ee030827a9823167424f474185e23042031c0630e811f2e56487cb0ed530de24e800d081930be178826e984f079c8644c1183ce430c1374c0d813e0302602c5c300b2102a2d0d27f0b412fb6397814e9713199c9014a81a1c21002070c3b10c8902860708a8101412dee37583db0b2f1d1434140e18142165c0048d21189631dc5bd8009052e0104094800901c209e25c1c5b90c3a09b4193875782461d2213ccb830e9209b42ca8591064e1d5c13c4b83a14a048c5f640e1a4be03825bdc3551a790e061c08d06959304cc5644b738b762cf6022826e9593189424f4a8d9932200a540c0450b763042511c5bb1357011420047458f1a20a21c4c3290eda1d121c0c2f5001102862cb8cad0702329202dc25b0142016c0094381994200241aa8c3b070216542db8cd124be32741c489ab144631942608cc10266309a511c1290086053c3b283269357497c64e800906aa0f441e983cf03260df45468b71059a2bda1c4d25f193a0f441e789ab071232a41e1834503b631940948043228526ae1e883d30c9e2dca1c0cca1167a31941c0800906aa1b2c36c8a2319a22a0466084b5198a1a4c33d81a1180a26ac1e783d316f60f545a08c3b1976045418b89a695031874004835507a60f3c09983270ed6048c3e58815093e1914321867b06fa33140b884c71502152c6644a2380120d54365821907a6130426984cd198233142c5862502660c9c3b587cb093a142c5c1438198ca00241aa86cb07a61b641c081331982130466884b5198a1a4c33d816b144526ae23b8cd10d9608641e986d9097612d4664858d198a1a4c33d857517110e06632800906aa0e044d58ac919a126ae00483550c3a26aa1c0c00906aa0f4c00092a31592334430e80070ece048c3d78779102a190c14f867b04ee0e04662830f035a27ea564c4c1198218941938ac907f12cf661d8ca1008604a40048355053e2cf40ed815124be1c9464e90a502460bd45f6c2790b360c9a59ec14907a20f3c1e1834693570c9c59e876a8b2f303461d859719a20d046528ca924be2fb464e4597981a32b42cb8c3b24ea330430d925f193a26ac613c453087e332465b80a50be614a424f90a7085526ae92f8c9d24ea330430d80052536319419f8ca5195210043cb88111356190a611c19b07fd3066852827a97db00241ea83cf17d9165e60685970b6e32b22cbcc0d24ea0f441e98cad19a218b419e8343024a33042cb8c6497db0b845f64597808616cc2ca85970012096c1e883d30c5a0cf401083411952333461d8ca524be327460c87250f861274271843f196e029437d806124a632ca60cc14f02a2067c0f58cc5098a3322606c009181a16ec2dc8c4b1b020d041a1925f1a7a356463b8d070532010460c82e5246a1d44396814f02a2067c0f58d75098a35e2608c4010f361d4c0228c1104d9308604882c09833049494e4c0d981a30448b64c158f324332608c29700113036625800907aa497c68382df05ea2baa5f6c2f507b22ba2506c37106fa28324d5c00907b20bd40b58a8c878b0b0441642d18cf2190a08cc6150c85038617a8d06801300244d585b5181a038401b811910261d443cc8c2318ae3252070cc0d17da002407083d307aa0b441e2804518224a1c2d1829300d2110c60a4c11801200f40208045181a2fb463b8445186d2fc604f852908550f166068bed0886002460689ab10261d443cc8bed078a2fc42258c2097e300244d585b508010f160048c0d1356204c3a88799001226ac2da8401253d0b461e28009135616d45f881191a4210043cd875305a12fc66068bed078a0024022803d1a4211146224bed80122fb46298bed225e00244d585b51822204c3a8879908022fc46834c1197da0b7c0044bed982200244d585b501c209a43a586ff17da318c6c44c11801226ac2da8c19185e30443d24c199356306461380090b6a)) (q (ReplayFast.packedGroup 6 0x16d401e870318a61c342b68d731ada14a4590470d880216d43cd875316791c0e01e85b505e20d146ad8d651ac6358429484010f221f0c56483431a3d14d638183fa882f14d43868dc7082e28fe2b5856f0326288632785248e1b28846bf870d0f361d4c5208ccf008a28fa520ca41082d28fe5108d7f0b7614d420b819304521b2410d86d7068a0d0c327826d1aa60f841b3829510591c365108d7f0e1a0fea510c4510a6a12f46df84c91b8e105c26a8c93033a30c424a8d9309ca133c6e5856f0436088c630820303d22a3a3bfc0610b8e102a29ac77f0a6a28823bfc5351afe1dfc51f8dc70dae1b243478bdd148e10e46d04a47892a364c20b8a471b9612dc6df84e5149211642208db6949315bc2b88ca117a5291e20b85291b7e12fc520cc93033e354a51fcc610436088c2b684c30962132c6e58dbf1926080c0f484391b4227362948a908fc315b42b884590a522a6a3bfc5351afe1dfc6d087e10efe368429a8d7f0d921b5c6e3868f086a30c46308417032608b42b5856f043636dc08d810713991f8661887e11b963184116821b0446132c649820303d210d46db811b020e25a23bfcc61186214d46bf821b044615b43bf8a3f1b96290425884cb1b7e324c101852919991c063e487009483105c6e38bdd033a14a464984bf1b7d28fe29a8a3e8fc3290420b477f9862318429a8d7f045a086c6db811b020e1f843bf844d1b95290626184d11b8e0674649477f8a521dfc6df47e18ada26fa3bfc417097e324c0ce84b11b8d14d629a870d808a333a29acdcf0b6e10043cb88110a6a186c3218dcf0a6a1c342b5856f082e064c335861b0b6e10043c887c3025612742868a408e1b373c29a861b0e1a16dc200879710221e6c3908c930fc219143bf8dcb098e29246e347e580ba1bea3f0cdcf0a6a186c4f6477f8ada15c4294854b1b42332421f84331a32318404d8a9f018914d63868dcf0b6e10043cb88110f22048c3cd841717f615bc2b0856d1b7e0fd48778d370c3a016c64984b50976371c3218dcb1b9e187420b850d0a1e15ac2b786450a9605c4550405b8c3a1cbc2db83e70fda04a432286430466070c6258329064e152c29a83b102ee1f843f287710efe1cf4905805b22fd1c366e785b708021e5c408879b0e5e1e4409183e7082e2fec2b7856d148e36fc1fa90ef1a6e097c30e8be31b962f7425a8c930fda04a4321823303be0c9c386854d0c891c362b5856f0ac215b42b88bdb17aa05fc90b80e70fa21c325eec4170d9215ac2b786d70ada371c3478be119c22f725f0c56b0ade15b45f04be39b9e15bc2b683f521de34dc30e8797102216dc20b856b095e371c3218be18a1a33ba523cdcf0b6e10043c887c30c36126424f812b1926291c6e58d531b9e105c36486d70d222f8428584c71b8d2f862b5856d17c6131c33d8dc694a705e411f850b0dca44f42c04a479b9e124c2a283f709ae16dc200861b0f2e204420b81930ad615bc321871d8cd614922c7c06b0b1d1a0609283fe8c43015c37d44958ade15c462b44178e3a31845108a530c761c746308bed1b42125420b8bfb0ad615842b68571148e371c29184b3099a13146df8c931b9604ac021852907f62f245e38bb70f22112c32886e90f8636dc340849f08b6208431087fe948f0fdc38e8c610ade15b45238c9300862f841fa90ef1a6e04a45ef4be18a0e114c26c4a538e3a318452985450e3a318424a845102d635fc6e7856f0ada324c26f8043219a0fd4877879b1a6e1cbc094814e94a7114c6e54a2188a235fa38ec71d17c235fc01f8a211b9615bc2b68cd11b7e0fd487784c11a6e324c0948a5299a31254510816b1b962fb46d08529092a02ec11191550ada324c666c1e915212f8624a8417045215bc10d8571097a132426a8dbf1b8e06cc2728c571b25288666684d3192600ec25c8be11b7d1c7638e8dcb1442291e0b584949443373c2b7856d192600ec51083f521de12dc69b8d7f0252291a510cdcf192600ec6df812b089a2882666c44d1afd1c765f68da1013e33ec6688cf3192607a4062871d217e3332679ccfb19a2373c6798d7f0b6e10043cd875304de333a67dc03b007e324c6bf8cf397da368425f8dbf0a5215ac2b684cb1b8e2f1c2ba84431b6d33461768cce999b00ec0f4815297db2fb421f8c60999315b42b88cc5816e10ca5f6c56d0ae210dc21c8db7086635fc04d80b7007e34641fd879b0e42337454fc2e7199d294e0f4814b217e1e5c1fd4a21948e35fa24aca21092a371c26384c3095e13146498d7f1b7e373c528c12b149b010c523ca9f219913be27884ef08ca118c7664a43803e035a24aca21089a141c20b86c90dae35fc5238dcf14861a3c2db8a4d0a12221c1fc87971022190c2b7856d092a18746df90ef1a6d29365238dcf0dae141c364868f0ad6293c524c67b1aa5291e6bf8bed144128f62b58571147928fe2208d7e81cf038c07386fa947b28f42848a3e948715ac2b68a49082e1b2436b8dc70d1e290a522c56f0ada3252521c50914950a161b38369065e0a142d74a219b9615ac36486d714421a446e78d530ade29145238a43149d291e2b5856d13c6086c111854702e2080c10280d30782282c4b1831d145d29162b5856d0d921b5c51086911b9e354c2b78a4b148719ec5204a219b9615ac2b68a2113c7278c512ca251492) (ReplayFast.packedGroup 6 0x1b5c08d8c8f0d1e19dc233c467152a15245e644678ada2f2208dc4b1191614a422180bb045a086c2b68c89023231f424a811b180504662b6857108b22eda071c7030bbe038c08c8467099612fc36486d70d1e03fc2b68dbb0a522f22233c5df0e06038c08c84bf082e132c23386771b7614a405d822d043615b42b88bb708d6363424a8c29088636bc08dc11b020e26fa235c459088636ba233c56b0ada37246e18529178e15bc2b68509177d118e54e8a9f1b91046620b8da308c6046433c8d4688c71b2436b8690823303fc2658d9a81ff15ac2b7856d17922f345e191fb0a92059454a40e38bbe1c0c20b8119096a16841f385b3007e038c07f8d971b46186c2008791041a1d1c12c8cb8841b15bc2b885c50b8633b420e8d8681ff00fc20b85b307ce12d42b785610ae2027c2338bf71b8603fc41887910f361e4c37e879d0e2e1bfc21584290a5a0aec1068d8b083a33d42e285e2841b170c02c8463041a1032233c03f17e21e9c20040ff896a2f4c61240e38bbe1c0c08c85a1007e105c2d984b50b32038c6cb8dc3013e17bc2f884010f2e204407f8c25096a370c2ce8a3c81ff12d408280fe841b179403e866d0ce2462c90b40ff81fe00fc2d984010f361c8408187930dfe2fdc2b080bf03c2330c15a8aa1252a19b433880551d9903fe2d9805301fe4a5415a8cc281c716742ef87030232168401f84170b66158420087910f361f0c390870717ea368c59e8c1f01c6127c007800d025a04c410685f908d6040c23380ff252a0ad465c44678f72119a081c03f03ca040c05f446b817611dc22a420d8ada15c45db40e3807e16cc20087930dfe1e4437e85990ade15c40718c051b0e107467682a90bc5038e3528bf5007e16cc20087910f36167c1f385070ac2038c654849708d6039c04e820c88d715bc2b8849717b2004c6c38057083a33b2106c0bb0be9038e2fc852b0d4a00fc2d984010f2e20443cd87210f221f0c37e859d0a8e190433686710ffe200c3f787b701c611ac2bd84f117b9038e10680e30e8616122bdc7b7042215ec2334b3d8e061c1c6d185df0232168420b859d167917d62fc845508ee17d239bc737101d2f762ce8599186d2f6624b84050df51d0e01f85490e852f4e0d68b878d9215ac2b786d719812cf601f85b308021e5c4088a3c8e8711e405f47078bbe1c0c08c85a1007e105c2d984010d9215ac2b786d70e0e334c3a18c35035a33023a1c79b0ea600fc62f47078b3a1c0c2ef81190b4200fc20b85b308021e443e18529093e00343cb88110e0e28f43a18642954316cc15a85e48e8716cc200879b0e2e19e43a1819318260ad403e47078b3a1c0c2ef81190b4200fc20b85b308021e5c4088707147b190c0d687438ad615bc38e47078e06177c08c85a1007e105c2d984010a52027c3c986ff0f2e20443cd87210ad615b46038bc70e0e19e465347078b3a16643208bc90bca148c2a68a3500ee02fa2d0c4171ada360c2d086791a7d004629483eb17e21eb438387c90e86004424f48178ade15c42e285c30e03339c20e8d688b43360c25a8d730c36105c2d88bef0a0e158465782590b42166432188170dfe0abc2f245a18a52186c2d883eb17e21eb438388110f921d0c3208499093e16fc2e085c30d5e1ac40be91728af30fac52081330e0115de0b585248233177c38184170d921b5c34781191ada360c6bb86770aee339c2bc8ce7045215bc36b856d128e135c8778d2306d62e1c1aa8d3e8af3171412d86770b620fac2948d73153628f430a85a08aef360c6bb867717de15bc2b8841d09d635a2297c52f0a5a3b32275c56b0ade15842b6857117762f345e48bc308ca118c2bc85770a5e14b427684eb1d99046636b87030d921a3c2ef84171542046454ec6790cee353a08cca9d02312b262b7857119f210746c64aa1882e2a842e285c302752a8620b8dc90dae1b243478119153f19fc6ab4a9d8b66166c2e285c3027600fc89b413b8ade15c4680841d1b29046601f85b307ce15bc2b681191b46372420087910f3a04ec26b83f521de34e412f8747179228f62b5856f0ae210845ec8bd30a92142c54e816514792a6e2b7856d18ed04ee2b7856d0b3a18545f88c771b85046601f85b308021e5c40884d70b6615bc2b6813b023212b22efc703082e15bc2b68d9d1b9a027c2d88a9b153e35ec2ef8dbd07ea43bc25a8d351b8a187433b91368bbf3674381809f082e373454d8a9f1af616c420087930dfe2a843358a490bbd2a863818d9d013e105c6e68a9b153e124c26b8d7b0b6210043c986ff154219e46a84aa1882e29242d885e515420aec6164aa18ad615bc0d68524953f105c6e685b10d921b5c25f84cb1b7a1a3c6e2867714920fac2b5856f0ada15c454f84e51b1e107424a8cfd185a096c02b82a90bca201440586fb0e2a125c670807c953f15bc5e14a9b94920004002803f006635ec61684bf099612546de8dc51b1e186c2728cea949315bc2b885c50b86291e67e841d1b1d17d623387b70be91c0e20b870319223204523809f14921f0c63385b5007a09bc3a8871f0f32031420081ed18f231d425e8341191629046364a498e92319c137c5b5007a09ba523c70305da319a520c52915911c0e26084d5082e1c0c6578ccb198632e42d9803f08021c3629487910f862b241a18ca28e07130426a80bb082e)))) (q (q (q (ReplayFast.packedGroup 6 0x43640318743056a16d408d90c08a5b19ac279c1930a490d5e2b785710e01018e24a8cb5092a018c6af811b0b6a0abc17590c104d1018e24a8063196a046c2ee83450bf204ee02085f481b707f48da406380c6169409d8357092a036a1abc56f0ada186c30e87e921de1cea06dccb504b233a4034813b0b62018c2d385a50b46046c2ee80db06ae038c2fc870300922a6c2ef87e91b0e0fb43a385f31a1a02ac0178125027228f439d4357996a04ec2d880410e1a19e4159924d04d9036e40a85b105a21c32031c58f196a018c39d870d056616d412c8a450fd20fb42c7811b0bba0d5c68686711ad213cc381843b1b0e17cc06d85f9068604ec30d8747067e1d246af82e504d113ce2c786711ad2018c39d870d056616d452287e90bba13cc01e826d0ea21d3c396881103c62b24264813b0cf214b2338c70d056619c21abc0630e761c3415985b50b1e33a403482610bba0d5c07185f90e06012409c80ab005e0fbc6b4804518390d5e2c7870d056616d4020826d0ea21e6406d84011ad1036e031873b148a1fa43868041056616d413687510e5a078c564858f01b6132430d813a83c704ac63d40db87de0acc2da804104da1d3c4088ce904c216bc31687a680c7163c674806900ea1c5436d822d0452158436b825f06461c341b3829105260a5465a90b30b6a33246c383eb101e04ec3688129008209b43a4875102461cb438f8a210fd218941938329147a0d5c38182ed013e1bec06280c10382078c06d8062947b02ac4184a218966053c0cf8ac89063048c40bcc4306511b4619185dd01c617e4381834501561b44111839f05b5203e36d86c90bba18ec1a683490292038c38180ab03fa477c08a86128beb16d415785f5231e09b23e9d0b305251cee2b785710e751c562b7857117e610745f5446ba49609b2106c041029d046e2e285c308d61fa438685dd0e2a046c15985f901c61c0c2c8859b22da205c21d820d09aa04ec3e98815103a1f0c3a9826d000a127c294844f149111ae2ee8715023617e42e285c30e1a11ac564867f0b22166c26084bf0276205c3dbc045226d1cee693841d19b51c56114821b08d605240da85c30b8a2b24386819f0dae177436486970cfe28e2235c5c50b861c3438a8a4508d61d0c39d80350fd204ac3db47e98ade15c467a841d1b151cee39d87150bba0d0c2fc473b8bba1fa42fc816b0e751fa636486d70bba1a4423587b98ad615bc0a48a2d0a4911ae364856b0ade1b5c2ee846b198211ac39b4769856609b239bc56b0ade2882235c715148a170c24a8d8b0e6e11ac3dc812b0b8a1c342c88193029e42fc396879710361f4c3b4813a8fa716442cd82d08e6f06b439d47158e2a11ac39b87b98082046a39bc73702351ede0cd85c30b8a16442cd8c23029e205c39684c910361e9e168813a8e6f17142e1870d0566164413687510f321c5439b85910d9215ac2b786d70bba149434887698992100440b473788d608a436b83670b8617142de8193145a12546748d27222e0a54634811a8e2b08a436b83670b8a170c38685910b7a177408d82b30e76064c0d68743006e09b43a887150e6e33a403e805105920a423a1c56f0ae2306c20e8c088e7713342ee8b868e6f15bc2b884148e1b15bc2b88d43083a337a383c2b51a611c0e2b7857118dd1a9614e82b51811046e2b78571023500062fc80e3082e13040008cc3187a10fc2288453197232bc66585b30e1a0fe22d0c0e30b423172000c6a50e0619042fc841709aa16d426088171ae6339c69f83431a4618940998355064e1d9c3b487af0e9e09f4000826c8e0717e426080e30d4a1c0c62c84511ae51c0e2b8856f083a1a942fc80e30e0613546264703887e11446b68d6908a6112c6bd8d71023314a408c46a58c82105c338c5b522d9190615784168bf3038c20b8c3908d6319c2da845118f2011420087930dfe17d62da82af0bc5177e2b68571015a10ca2d0cc65089a3132071c0e3199213cc21c85df0b42327a2efc03f195d168621b8cbf0872105c65791b70f361c84171859f821649ba2bec73b101d15ee8d491028a5b186c32144f3807a105c2da80e30ada15c417684650ea21c7c3cc8437087210cc200809b19ba35c224bc4010f361d4c232c03d0b6a0bb4868442188b21dfa0bec4e51a8505ee2e28057055209ea097c35519cd046e2e285c30207326c20e8cb481c7038c22386db0d92184a071c0bb082e15bc10d82230ac215c438180e3192232045f38203192e0fac04f85b1023631e401f84010f221e6c3c990a50f3a1c5c39086ff09c2141c23584210856167c2f785f1025e31f420e849518d6300c02b810305521bec881807d04fa05ec33686790ce21cdc0d1412f992e324463c85b1007e10043c8879d013e02ec10d82230406141c210842b0be217bc2cf859d084e0fac2b7856d08ca05f45df85b1007e10043c88405025e1bea0bec49309bd04be0be85b1007e10043cb87e910222f9c2b785610ada322c1fa90ef18da04bc24b86510c85125e27a87d50fa21cf440081e50afa1542210c46b0b6200fc200879710221e4437e83eb17ce15bc2b0856d0a5214b464583f521de31b412f861d248e19b433887470bde108440187d3092e13cc27a805f0815125e2b5856f0ae22f442a48a9888d715bc2b885c50b8631ac20e8c7c8237325c20b86c90ad6) (ReplayFast.packedGroup 6 0x1143b448218cce4752409c68b223917262e485cb0dbd200e2ac880286bf194c1af480f8156029c859480389421f823f4cbc7137e11e45db47e1839e14fa3efc6d50d9e18e456247a7843a0854101473b8ba2106238ac715021a042c6ec47159c12041474e470d8b8a09ea381c57101e208ba380c5490b011be643e887f0b5d14ce28485328d471554216868fa37e163410982170a821b3c3ad468184ae1be42c5467d81560b6a315c6f3211d177e12a8491023d163e11c81ee8a671ba48fc44658c3a0c9a08cc56b0ada2f1c548854d1795039e374823f233a485a000c0630436088c2ee8119000212f4073846518b636ec0718149089a080c2ee80e31b8a07a42b68533086a27346cd45339b5e1f8421c8d9a88cb000425e84650a6611346de4533800213542ee8063000213942fc812b099e17742fc811b00c60004073846518ba14cc0cf8d508a6700ec0a787250872110c37e8d9d1b661164203446580c6039c000846509ca15142b7821b044614cc54784d5040514ce272856b0ade15b45df8549178111960738001097a177462c80e308ca067c6a5446581ce177400084bd18b2038c0f4803b02a642fc3a7846481cf1144000c5dd01ce0002276c7c30939125e272925081cf125c2d9804308021e6c3a980e709da2914299812b1986204c1598d4a8a6716cc1ff44ed81ce125c2d983ff024a06cc211c12b025234ba0d9c56f0ada03fe31584ac81cf03fc0738069092e046403185b3008610043c986ff0ade15b40d9862b095a006421181931942025414a9256884716cc02184010f261bfc21141b3892e04642d9804308021e6c3a981b30b1e331a211c11b0bc60abc66341b3892e018c2d9804308021e4c37f81b30a1a13942ef9256836715ac2b78bc10ade143c3278bc281cf125c08c85b3008610043cd875301ce052c61490d9198d052e0cf819d1825039e0a48119043608a40d98063092e16cc02184010f361c5c39787910ad615bc2b68571146628d45188a3710f219f434080e7025636ec32791fa81cf10141f4814b01ce1bec11c81c3084613b461482bb24f913b62b084ed09ca2fdc3ef85328d0315b42b7862b0d0212b233ec1490ade15b42a2854909b2052c31581250959125e24b81190ade15b43478d730c5612b465781250b6a010433e8d77033e34fa347c497025632bc02085b500c604646bb84e50ade193c5e18ca10cfb0abc92c4497823235dc03185dd0bf213046b984e51aee1b242b786d70bba1a5c69f867f178504662ee800102321324657840d8082046c2fa41198bba103424b867d023216cc021812b08021e6c397875304da1a3a24bc497056619f408c85b30bba30f4071803b025610043cd872f0d1f05442628c3d03d2332a24bc1190b66329c0228497189119f608c85b30966177462c80e3007610043cd875308cb119466146718f9e20822efc2af1985046603185df008604642d984010f261bfc15c8c62823304642598d4a8bbf1774206c4cd0bf104662ee80010b66010c09584010f221e6c3e1872f0ea6054421f8453023209b465c8ccb081a29041a08ca28b1f0abc13644258dd24532206cccb03d632aa08cc2b9055e329a07fcc9b0b6a337c15980ff19ce1c048b540ff8bba03fc0718451188103fe031811919ce1c042d984010f22109467e840d19ea03fc67c84c51a02186c21e8ced0f361cbc3ce81230db608b42298447188233c4613809f08b2338c21485f319ae163c18582d68b1f1c341c3838f0652336a212c0630232339c38085b308021e6c39787910f861e742068cf50e1a163c2ef8ced0a52127c2ce842508b2112c67845df8232339c38085b308021e6c397843f0b1f1c3492e8c4089d714a46088bf08233110c2068cf501fe33e42618cfd00c633c408c843919d9103607f8cf90962339c2d987010962339c2b7856d07ea43bc66d870d0ad612cc680861d0b1e0ffa07fc0630bba03fc67384eb0ade15c407185f9188212fc21d8cf519da13945da8459088a33c207fc0630a0e046c36486d70bba16cc380840d0bf2326c12c85df19ea12ec2608cfd0d1e19c407f45df87d2139420087910dfa1f0c5ee87470c361894680834319b5103638085b300c62fac1f4811b0ad615bc2b0857108021e443cd87970dfa1f0c39788110fb61c0c67e870d0bbe33d4272849d093624a45da8bc1081a187c35180e700be19f40cf8cde8cfb052c28a867d038608e4108870910061fbc22f85828bbf15bc2b683f521de12e42ef470d8ade15b4095812919ea325466d47038e02018c2d984010f361cbc3c886fd0292046c2b5856f0436088c2b685450e062efc5e0840d0a9200340288059151e052c604820301aa034c0c980908e07151403185b302920fdc283856b0ade15b42728cf507ea43bc66d84e102520ffc32791008e03011464d45df99b630fc68044eb829215ac10d82230ada177c67e84eb19da10ec620820303d22a4c54886d18a8e2a5a2efc0630a0e1b242b786d70bba133c3478671178612dc2728cf489d7018c5f581490ade086c1118cfd09d634042ef84bd1882080c67a81e909ca2a3a275c5070d921b5c2ee863b0cee1a3c27545df887633b42b7856d089e33f425e85df19e919c6680867719f1177e2728529177d018e03181028b1f064c38e9136820715bc2b8810280c7018c3a180370b6a)) (q (ReplayFast.packedGroup 6 0xf7c87382310c0208542b18603115e34641de8b0d15e62cb458083c90382037423c817721762aea68cc6d51f9a0d9c19788db158922be37486c707be439c118850f074a0854301854d0b021fcc3f7873310461dec45790e11a3205dc467810d23fd233e28786e9119d34668698af4915f1b547e6836706460e2c1de88c3065e2b12454c6c721ce092410a86030daa346c45788a91a32436632a8ac4940b141c2848a050946140268cc60321c2436468c50e18d8e0ef486a821307c1436628786e9047e15342c087f321c22aa41d890d8a1c30c540d28ae4a1b3434c55448a991760c5445448af915e22e286ac6cf073e0e84132833305b200ac56250d185260b02861c6512481430628f864f243d080636783bf23d2478c10050ad88322e22854c485023d40be0e683bf1fa70cac1cf4fcd84c209941b24e518c9e1a4a6ffc2430dda0dc428485851b9e1fca6f6c333073d377e12b90e88fc3129c3f0448d8ab612326e7c82302fe18ec8fc4dcb8d9e1b54251864d0c71371e32486929b8318ec31c4b158a862c5227ac6c70daa13d20c7c50109fa063c20c4dbf87ea0fc427e4db7a4f6498a6dac2650c6f0fd431b85ae9b57142c58f4825a35a09fc41248cf999e44148d380c2919b233446785ae8cab0cbc1b3464b808e025227ac64b0d2105fe32a817f0d9e1b543e8877109e9368619b839e9b3f43548114be784c609845f34c27984e0abc6cf44f589ea471c24983230c71367e14b8fbe90f321e415b92109b2736241878d809b23263418b8af09a9335244c54d859b0a2baa6c4cd81062226d26c3c5450a9a151c5328b1501a6073c1014d85862e260a6c0cb4d063a265a68dcd1b14a9346668c8ab496ab02bc16c4ad39b022d54187830d15a52d565aa8319158536065798ab506262c6a41ac69f03861ae441a81ee9aff05e43288a8c97eb0ed45fa4acf9afe0c345674d7f96a20c64560482b876a0df44154bfb86fa2fea567c30f159d35e66bc8319061a2d326bccabd061e2b2a6accd590a491a765778313162d0e2615782971be909d634e8275071135d625885049adf0edc5374d6b955a359e6af8b0e9ac32ab46afc31315d535662508b889aab45748a04c31838230c26a9c1c102ee20ea6a8c2bb05420ab4794495b92aa0c3c4ad4b1195d20df45fd83a507560edc5738a5f039a0e7c191832b19c22b92576cb11062e2bb24fcc9f9062e27fa6a4cb17062e2bba6a0d2810d0534ee1c782d69a6f2aec59c87e314e12aee28786e90b09265655d897392e634dc18c830d132934de4c0831312f525ce55d896f12e20c3c4b94abb95760c6c18f831515d12aee944831d06222aea698c32b219d34b64cb830d12e9349618d8abc9a4306441b54d1f84661b8c2a6850f0d7b469435e4d1b92ca0c5452f4d19931e0c545794d178d8e423a0d2c1770e66208c0d282bb0185344659a837715f9343687585809a17342c71682df1ca1342e17682e31e5533ee1718e3099ef15542c34cf3876640ba678c2eb05de38ea677c54d076e2fda676c55b0b0d33ae13f82c299c708741b54ce182ee0d7a66fc32306bd337611c83ad228d336e37691490d45335e3748cce89ef194427b4cd18f0a1a8a667c23f2416143c67b4ccd8ca60ddc3424cbf83220da2655c75304d532a6022826c983330643a44c9f8042024261dc5c7187532661db882a9927157c8aa4c8f807a1c6c9374003807a000c38dc71b04d532060e191bb23b131f636391f48afb158c2be81f090031a7c4004c7b8b8e0184604827a98ef1494257850498eb0e3c1a64c6f8dd61cd2634c071052131966328dff054637ba632c2bb05423e7a630c2b7053e377a39ac23d0e69317e17a8eb083ef02a40fb4c5980ce1412629c1d907453126039828e9887377c1518dec80ff43b403f4c059bd20a84793475581e630120bdc5c502f61d542f14c158dd608f460a474587b61d143424c418dda4532212c50f084930fe2a690d30b0130de0858e3a9863194c0bb8ecc984f3e2c1518f26984701a4033836a983f1ba411f850f0b09290e00a8a4283ef07dc06b475f8ebe09ea5fac24317e92f6600b8bd8983b2c941be8b0e982b482c91f83da98230dc44fd4c098eb21e8c86e4bfb847a2fea602c0ab06092fee2878bf497ef446487186a297eb1bb48c686a297e7444c03d4bef80b24a52557c4850241031e55889eb0a162aba061c6530d09000e063800301852fb6035910c97d707341cf4be781de0c125f1c387065230543b54bdd81de091c0904bd9803e02425e9c24704012f460358418978717142f18805101642943cc90ad08012e1e35091ce967b2b4c1dc8a58959304a4232457984be15e2550c5b318452a7e286928285a316c41684741807a1d0254ec54724012a6e2dd923c9533010463447b588f21ed254ac5b324f107c611c81f09493123c8ad484b915e212a380c2390e01039e28480e6947b010413649cf8b8a273a51bc03f080128d6291924494630f3464c416f8abe05ba419c6e91065204e15f881287170ec41c54a2184ae46e23f1c23923051a8e37687e28903120435149f781e227da4e6c2eb05be3f4a4dfc213043e047a494c2eb05be3f32457c3150622229a427c84f061e0c4c453484f915e0c34462484b90960c34427487f80360074562487d8b660ff243cd21105560ae46f647698b66) (ReplayFast.packedGroup 6 0x3a43ff86830c4618fc0df48c183b22302463c549038620ea447c557244121462a686e923b1150e1fa9221129111a61fa83f30a7623a20d2c6c723ea0692212cac50fbe372c24984a7242e2ccc5b241a58c061b1c36a81a506ee439c10a8249084a29d4448888f21b1109636383df074a439c10a82130462039c2128b3f13222d0c374850f017a43840f881c1167510961d286dd0d9e1b6c36386d51f9a0d9c1b491151b6a195456283f310a2150c05e88e9084a23b20d2c60301ce21fc0d28469028629f2234c6010286259c53a88c708d229ea0d2c87f01ce1b1c2fb82330c0243840d2899916da2d7c59f8b490dc61a842b480df079630c20d2c2330ac61ba428781a507be0e94468899d1322264c2a686a10796194c862858091a3143c3748233017a23440e081f1168611a45b141f18a9a34340f848d196762d1c234c47908d1069628786e9046623444b8899d034a2642468c31b15862afc55b8ab90a9a037c1e58d5290ff050c07386c70daa438416b90e71f9a085432a887f158a00ac06b8d0a918f259c18d8a569183155c87248bf8a8a439245cc3bf06662faa3f0c5590fc118e636786d516ee2dc425383330c7121de1bb846886bf21dc1bb88f281cf039c1af85eb0bfe13d4435c8cb119216ba1afc35f0d8e47d443548a99efa0a5c7dc435f8c0622a457540e781ce22e41af87618c160234164435f8ec20d7a45ec023083122e63b0886a915f05ac0db48a993060c54556488b9b0a2c3a435c6031ad520060ab81b08f670984160476f848211e42c247619a2e039a0bfc2ad1be5039e073817f0d8e12341afcb0f0c06361217fc2150b1909d6367833312c906fe3298177079a1b8c119876f0e121ffc905835f037e09d2100c1770ca635020bfc3e301cf2804592886b0c0617dc36a80e7162e235446b8b370c021bac1be823d158a2ca42b4817f13de2c241d583db0f0a4904329865115fa2cbc0c8865482ff15a458b823d06fa1bac59b8aef0d9e17dc53783b707b61e243c587850ee21d840bf8afd02ee194c1af8a3124820c8c0de81c316122cc41d182d9016e129c2a1417f81d21b3c2fb86d5065e19541b28175043a09c451882ff03820b2c1d18b0881cf21ac07386cf047e143c0bf837d24f62c6c4fe824702e240bc463417f90d6039c3d9817f048e2364301824702e2080440086e90ac617dc457888b117e22a446148af8dd2158c45e88c11153194c1d589f89117180c12381710402200456289d907562bd45018177047e37fc55d8b0711721fca100c1cd0401200628786e9047e2c6c4548d87115d05fe3d9886b164e143c37485630bee23441e38cef14c2223444581770ca62b140bf832306660d7c5c38a6282ff222c4468ac50c9a17dc6e587df14d6129c0bf880114d9234628786e9047e2994454854d115d1ece43580e70f662c9c36a8fcd0d9e40bc0b882470a1e1ba411f85630bee231c53483f507e2230c5c483ab11a21a8c32892410f0929a60b88ac5065e19344ec83a5069527661238a68918f1ba42b185f7118a231c6c38b03158a160419787ef1b96276246cc8d911b6233a0c6c36706ca06341474a6997f6280e23b815c8f6721ac07386030daa17fc5018ad311b2236c3d9848f1417195410a822503122816090811f01964272501c50f13fa33bc53349fd8a1e1ba411f86cf0daa23144638a65158a1534197864d0b02372c31c87f31626124c3e8921693f3490466849ef839a0efc86a49d9a1862c4a4bdc7f110321ad24b2d0d5073a075416c48cf891e0572466c225024106962a681a5115f1fcc2c0486b8d8e47d4073415d81a6157c08e811f137e0574101804924391ed6112811e8f67236446d85ae8a63123c08e40e781ce260a234c23f157627bc46740e78c0621ac45d88cd1a9208fc4ca82950bee180457680df08f22aec3f987ef10461ecc23480e71b6e22bc467831715ed039e30188cd1a9208fc3008aed08f22aec3f786e90bee143c3da841f01be158c36786d51f9a25941be8ae9118e0f34562865502ea08740c887091626039c24985311629259630188cd1a9208fc3008aed08f22aec3f987710d9e259418b8b1115e5259636a8fcd047e2aec3f988230d9e231c5628655065e064458980e70a66124c6e048cd93f2254a45dcd91163122e63b88cdf1b9522be11f8abb0fe6143c37488bb11722b945628ccf1b9e31ea454c771118a231c57b8ac502ee373c1af8b130646372a435c6030d8e21ac4c68a09166a18041208b2b08f2439c1ef8249074a29c48708b0b1672434c69b486b8c061b1c2fb86d510d6262c57788d511ae281c300823b079a2b14594856921ce08541248a6f21c22c2459b81c10dc61a8432a8afd02ee194c546486b8c061b1c36a86e921ce0f7c118821504920e94454895310d621b44ec8601158a43845018a0513fa282c23c90d30b0922a636383df074a439c12482310dd2158c30186d50a1e22a44bd89650c020f34870898512fe263c07481c10d4215342c0883b0fde05dc8d9897c91531b1c1ef83a521ce092410a82310c0618044548377119a298457d90e108f22bd44578b00919b17fc30083a50daa3f341b38d19077a0cbc4668ac508f2223446188afa1a62aea454c6c721ce08c41248601042a1b5445488af111a222c5348ac508f22aec3f98823119e195453048af8d8e))) (q (q (ReplayFast.packedGroup 6 0xdc4563499195562acc1b88aa692e32aac4f5837d156525b65538ab113d64414559496b848608e452c4967814a33fa4b2ce7d1eba0b9c7e7496386f60dd457b496182560ffa1c4cd510712310a4adc5d3051d256601c89ec92a30a6c4a849578c3619124aacabd15960c3c556495180ae248a494cec103363d2a491c03721b609b203fc3fd007201fa48ec04313d920f604e82e724d50e9e1d38a87161e0eb45c547b5907a1ed248ccdb713fd0e9e1d383b307522c121d3ca67074e2a1248acdb718222822432cd750a491f8e43287e28f6b20843da486586fa219242bcc1d14010d7e1af88568b1f070c2a4858e90c71164493435f90c60df41af49118a1e2e6a437c37d06e221ba142cfcd050923f61738c8e91e72c8c2878a00907b208411e823713c91f8e541836f13cd0e363f1883d0719221e3c686a290af215c44348ed81220b12475ce69020a37e2471c06104f92106371850f10811d1632983770e8a17740bb837718de45c460a48e19fb60bd47dd48d98a8e2a2213ac32b04ea0e7a46bc3b711ab194c1b8874491a305241a848cf808e0242466c8cd12ae0df41bb89a0919b26e44b0836f134d23064738317121d22fe72582f51cb521fe873821506d121c6234836a90cb277c1b889dc90c70d7c1b8887090c33b0401e8e2290af24741b788fc90ab03c4854448784aa03c4243811e90a309940a0909c907703c423747458dd61d12410c243047208fc4ef480d904220022e8c5d1082920068fe92088fbf05e40bb8b7e8fa3085446647b5945608cc54546c7926624c4284892a8c7f1b7436786db0d8e18fa3b0c0a9014e08ba061c603018505a60378418818705a406187610d8e423c4ca46238c460c44696476182d21b1c8fa87608f0b0c345ac47618c0635e4073463fa22a0a4a31cc37117e917de0c08801005d05a606180e702d2180c363908f1b2505a63b080c381ce05a40618603091b284c1878a2682d31b1c8fa8168884b084c8d14275843a0d9a061c0c301ce109418781690d8e47d45ce41bf92523d641708f32818705a424781bf01ce05a4212830f018618fc543817101a6091c4df8202837f039c212830f018618fc2af8a86834b11645ca40c382d21b1c24680e70c06109418781a504ea18040b486d5091e030c5d0891712322b3c56287851762076c0df82d70c722e320dfc5690dc608cc1e685f711820ccc5d48dcb03861a7c6bf8ba4818705a40738603084a0c3c13a86010f6a030c491891f17462b14074850f0dd2076c1e681bf05ae2e3c31cc3c3059a3f0a0dfc8c106662eb46e588c702f22e9a061c50f0dd2158c11980e7061e1b3c42a854d0b021fcc3f787f1103221443e881bf01862b120dfc26304ca244c629890081871b3c3e886390c2a208c3b885f70ca6030c670920b1b9e1a0c2d8825f06460bdc0df8dcb12211ed628786e9046618040738425061e0f3436a83770f6a20344918ba316fa2b14074832f0caa19340ba87df118e129c5d6480d81ce0c3c374860304ea05a436788550a9a16043f8881910a218e43e8c3f507e624543c5c5570a7518e636a87b5091e17fc562864d0c721e2c1978215044a0624502818c8f6b3f34478478b8daa193432a863884eb17fc1d283ad0772248c48f8b8f04ea16ba3c2c919122e0ddc5058b78884b05a463e8603084a2d6a234c2150f6910960b486c7091a180c234842516b911a63018b58884b10940b4860301ce1b3c287878b06fa0ed45fb85450a8e11a44728ac50d9e2fdc2a3854508d216ac3c28a788f1723844718a770f0b091c467442582d2180c363880d091a10923c1c81923b1109611980e716a22db4375882b0f121e2c3c287d10f061dec47588ed158a18045af85690bee10945a49241071619441918dcb16cd109647588ed158a193419988c1084a152c5b4480d8c062d7428786e90466039c1dc854d0b021fc43fd88190f1a21444158b4f11c2238c56288c1246e2d120b4c83b02d2039c1888603101a258c0a1895110ae0f8c4af485782d2039c41d831112c21b8c301880d10aa43844ac48558a9a215a41dc60302d2039c406883b07c6285a41dc0e712aa203450d883b0286276a41dc601142a11e405e854d0fc61fc439c8cdd21c2283a406c95b06220c7450841698c0620341f18603101a18fc073883b062205a40a1896c82d3180c406863f01ce20ec18889d701ce0c444e9860102d2215242bc3b92432427c91b485581ce0c444e987e30fde1dec90c90e1136120ee301880d0c7e266c1f1860316de039c5b5883b028629fa41dc60116c211e405e854d0fc61fc4870873919ba2d2a406c0e7101a0c4418789b4901b3604073463f87c60692311cd25132d06960d286030d8e188c8fa860101ce0c441e686c70bee1b544ea886310c227243718ac50ad242dc870896b21ce26bc10a92190d4219543be89a50ca62032311c0e7034a0c44363862323ea1b1c85b89688c47069430186c723ea143c374823f01ce0c4436390e10c460ddc87382150c7e26a44cf854d241e486231fc6d50caa0d9c7e68ac50646219c42c838b0a9a483a311d0e10c02143c37480e706220f3436385f710fe188c4328867139626cc4d48ac501d207040bb90e7118e20ec10988bf13a1188e28786e9047e158c1e6854d0b021fcc3f7877110461dec90c885510ae267c4d6865319c2) (ReplayFast.packedGroup 6 0x107681b904308b240fa202c5eb188d09e632e836684ef09e43a4800d214a09da1c0d12f0702341c00483d307aa0f3c2028cad052e0b7c5528ae915ca34f41b885eb15e11016202800904e20b0a202c0091afa0a8c89783811a0e0f5465682df15490fae21f811e87170f5c48a43258d1617b2169c10b1375054e0a98cca842315bc2b8841482a708446bd845102a635ec108c32519b1054e2b883eb185a0c940a9864117da363c21c821118ba3674116821b08ee1164085811f0ae226120a9c41d1af6054c21c8d9c82a70fac616841d1af612546c7856f0ae2054c2dc8dcd088612f42648db31b7a37140eec45909ca2ed20a9cc5d013e0fac616841d1af612546c7803d064a096413587510e3e0b4c0a981dd1b990b4e04f84951b1e324426584bf1b8a36f427280c101fa32dc108c4431b6507765148325007a09ac3a788110ea21cb43a487c30eba027c1f4825917f215ac2b085710ebe1c143a0925b02a21914501806100be01746b2823303ba1c2439f82110fde1df43b9884124162e0c69a838b148a0b4c6de8d15093a0e3c2028b9282a71d4424a8d8f07d21dfc0a4875f0e0a01840008cfd057e054a20ecc5d007a0c942dd923a87d7317401e832507d637342dc841d1b3a0ab413587510f3210d42008d7a886b332468a843511fa041c6d9441d87d637342dc8c5d055a027c01e83251a090fae62e803d064a0964156810507d6363c1f4841d1b3a027c5358d7b018217d45234a6b864a2a6a20eccc91a2a23f42dd84391af50fae15685f5007a0c942b78571083a33f41f58d9d1992345417a809c87d70ab419283eb153635ea1f5c09f07d604142fa803d064a09640608a478e321bec3af877f89aa32422fac56f0ae2015c02c8a46864b17d45358325185a29bc6bd85bb0db608b42b7857123c60c2c156841d1b1e01642259295021a36ca192c571064a363c2b78c56864b0c943bf8001082e0a7408d8a6f1af629f62dd8b5314451dfe1768c5d0c1e36cc5378d7b008e10fc6ce845914461e443c986fd0f761dfc67e8069057e024c07e847c94df11442fa4325864a29ae16f8d14864b0c942fac2ed18b90c9622880ab14d635ec1928d35071e0b6a192c3251b9a1d7c5148be305b50c965358dcd0db608b410d8c910bea105c1768c5d015607f48f1867d236a0c2c1c3838f08a2112c69a8d7b02420afc8798a2306a61e44091832488d716e423589568beb17740718c5d023611446bd80450be929ae1758d648ebf04ac094875e9453187430d875f9a6a29146de46bd8dca1af212ec61b093d027604e8a290b2616443af825c945309ac50f87490b321d7412e4a1f983209aa496c54d047247423c5c21521cd192632485ae8c0f0f5430386de8c0b2b1430944158b9a10522b4c1d70f15154e12a85888a2f145c1be8371143d145e514837716ed12061158472882318142088472885b11dc28b892d085a33dc23b8517125a10b424086c50aa6477410a8588890315a42b38bb5085a1204496478b83a600ba216c5690ac62ee4496842d094229aa216c92d085a11dc49685570f1524b653e85670aca2efc537892c94e345dc1ed492d8a2e11dc4968501042a48b2537c51708ee1b14676492d94fa145c23b855b0b0e1624362821507ea15a42b28567177e2edc49684a30a0610442d74a6b8ace158c5e0446f88da11bc36791ae8f1714ec29e86cf23791a3e0ec91628a2f145c2b28563178e145c2b48563177211dc535868f0f161d6c236821f09f2155c29e478b94d61a3c36784a10f151a3e2b385631782145e2ad851714e229ac23b868f0a2e29ba353c6a70b5d29ae2b3856914fe10b45da8a7f085a145c5354a7f94e2145c53ec5650ac62f1a53dc5690aca158c28b8bd494f3172c32f85ae94eb32ac3d24a718aca159c5df4a6f8ad2159c5da4a6d8ad2159453643258c3a0c92056c0a7015a1d6a3e0c07b0e2e1f02536c09f084d29ae2b18569177129a637a858694cb18941934a638b8a015c3c89265214a476a530c24319b5284630189ca80e701cc5084a1b84a2162250ac5e70b5d28462ec8418941f198c2814a0b872a0b6a502c60313eb42d44fa83068377122c0dd4a038b72493a4fec01f01e60a4485a462f8c6618bc36f49f98cbe1b7c319850493eb03cc16d4169a21a17340b4807321691ef62e782908f2b1ef43ca46298916184a313c6290c4e1b7a4f7c15b02da44aa4f2c3b70b1d19666a78d4d045d195e32c86570b5d277e37990b693bb1bd430944f782f2143427b49db840602ec05046098cb6140a2e8d1ab061618242e849d9a47200bc89580690615275e14b82ab1f3d22f62d388bc93ab2324465802e81ff138407f84d880df106c037875a93a701ac04942078cfa081c16d49d182924482000c001082d272e2f589c98dde184a4dcc5bb0256496a0a9c5cf00d2012c2649117191a024c0c2824d036905360a980050299081e05982068cab198432a49b386ee33823f0c6a70fc122e635488b89363199c65f49af8bb23122297c5650a5d13be2b484ee935b01ac62c4993932626b41ba837b16e926b65c2836d173926a67d882991ec5269e3748580934b0a7c15c8fbe934300640108094933f006c0118094933b01ac39d499b95c62b8428689f49333492c323495b80d2256a4cbc1e902a2003c05f45d38ba60a324c9cacb15ba)) (q (ReplayFast.packedGroup 6 0xfbc20e8ff8924f0fbc20e8e0711660ab47b1441d883a2ccc473890f005a0094015801d13aa0c448f8885c883b2d9414a8b63083a2a6c7ae83d91e9510761f883f3063a0c3c42e88e7157e123c0778927083a1d341d9889896c72d9c5a58b65052a0fc45b78b630b762a6c5b6831d1bb22fbc7464b639bd22dc45b18f8896df2d9c5a583a5119602ec18e885d01a648bc44c8c4112612d9e0168025005600745b3889916de034c4ea831d10b92dbe5b38899070e2d9414a802b16de1514420892f16e22a6c5b682df05b6396a5b8c3f307ea3dd42948f8296df2d9c44c8b65052a157c7c48ea916db0bb454d4b6783b60e1c1eb83c283e31b940f84b6591660c644654b6387e23dac1f98f75088e114c7be8e3b08b2041c493883b10b92d860168025005600744ea8b6106de0df447a840512652d861f78e0707e2413c02c887b244e06dc82e8163068a33cc44c44058cba10120bfcc05052e05fa471c3f307ea1b0c29d894891b7171c471488f91fe2e244a1485f88ee11e45af892690b315142a6854710bd15fe23b8b5f0dee47d4433847912750f7e37b83df07ae2ccc37b857f11de47d4433831111b515fe37b888f07ae2ccc37b857f11be47d442c8311118515fe37283a5046615fc3f88819246d2d7e1f883f308d91216242883a95f72b3c57d88a496a7050c4494b518286243a5a7c02d004a00ac00e89d496970fcc1fa89030d1e24ba42fc8491082217a5a4c3ef07ea2d160b884d896870f041ee4b33928a243a57dcafb12992cb61f783f50c9e135a594c89317122272584c31b11952bee2a48948928b00ac37b888f05b6241e8f78217224920d64a28907076220d2567cacf0a9615344a24acf9142151c44f4ab3830e13fa54ec65b1b7d274e1958348935f034c104499d87e20fcc300847488db1804236455d8aba2262420c1cf2395201e12183ab15391e5632e8367042a43a23c2c65d06ca44b40c641c98392056c10246718ca20df490b86710d05092612483c104091dd611f88410eea26ca39dccf11eb9122685191c8866f31d41a840cf866e033c035873b0912448c10b91ef155a1dce4ba831d15951cee06790a300e61a742418d3123891ca612291ea8c0b260c18f8b0e866f0cdc2e685d913ad17561768cd8866f033c5e8910f2392428c2ea869d01f6267491c860505b60fc486783370b5d1a768d591c918ad181603583f1002e47cc4e983d5049a021c40380b3165a4582244d1c90e760c2a13cc32b04f1121e3ca847c88233d841518f20819f033c1f5c097232626521b5cb090c2504fe2ea836881ff0cac1b540cf819e04fc8f982d9135e0fac30284870ae601ac04a804b0092267c4d0864b07e203c455f848910aa11a412380ff08221dcc2d74411905a342c57d40ff8ae6104429290a1087a03fa067c13f23e60b644d783eb0c0a2d0c243806b012a01243258c57091e15cc4df89b1105a342c559855f019d18161f580c316662d1a2eac5d50cce1ca2243c06b027e267c3258b3307e22ca424384190b4618143c28b22890f03c42438485023e094c567869c96530fac061806b027e192c5998b45090e2ca42449178968b0fac0618b33168a2ca45a3c48f22f12d1609f806b0832168c4cf8b3307e2181624886f50c092d0e59989af13ad277624889dc827f04fc599899d19651b2e1d59236827f093409f86cb10aa22f2365c13f0d8a021c12683f10c22047c078921d18ae129459d413f82221b2c3628087049a125403583f1087e2afc45e8c57030e1d84017813f1677146c87e4b3387d62c262e685ec95f720b46b38ab287d7123c1f546338b3a126228ec51d052e2c2228ece4d055e38a21f5c49500d60fc41f591110dde2674309868b0b9a2fb439480f10a3a192c4cf8a15023e086431a834c87d701ac1f886ef133a184c2e68bed0e5203c455f8633049a0faa4cec601133918ce377864b133e11a408f8a1515f608643198918965f143c0bb837723fd2cb60a0802e96532b3c5584b07960e0f8258dc30123320b6a58bcc371ef903268cd8247045e047c0648182962b3d741768e7c956727ac5588aab14aa2acc55a850f19dd2c4e2ad84d89623203c8ef425584aa047a4cdd20513352c3632e836a95f7196c28049d793ae0ae457d49d7961a275c7944b0d853e2bea584c2a31c7d2c1e10b830a960718741944b018b662f0a57dc9d71e3e0a8c7a749d7855e275a57acf8d1eba0d147604aed8d8a1b543094ae385b60b5c057830a95c3114c1024add82160bb401e809f24d52b1e155916e958703bc1854abf81e21804244875a957b032c2344a1b8a42286a55dc18518d12ae687c814c80ef2ab44c1807714012ade3338d208af715ec43e4aa5834249f23f3c057054a1f9a545c117035e2f62544c291221201b48594a83809201a415f90f3012a449c2f64a7f8c36280a537c72d029929ae13f830a94cb19748af4a4782ee4a2c4d94a298a9632024c2c601082611ca48cc56f232d24562d185ec8e9b091c069874c911f0ef41ef44a18942223a3bfc0ef0bbe12a6229923283a7074c254853c87230e4419e477d8b7230ba103d09b212609148f582068e7b0f2c0bb873c8ee71984197836a8ebf1bcc1ef475d854a0aa434247418dee0f7a39fc6a91bd91c162e991090c2519060998a648beb04cc5c14435886611521c5c38b1231) (ReplayFast.packedGroup 6 0x9240e6890510e61a7c2a385ad847e1b1a277c84105cb0fbc46985470d29001e13b802b098a134c5a780071d823b6c1a08ef7076a0b9459982d91da907fe31d857307ea07fc26684ef074a0d042d68afb1e323b7409986810d3e1f2c625468184ee24b48e8823f10d116b6372827707e20fcc1fa91cb0a760874366869b0a0a0d9c496889d112621a445181790ca20ddc11f8d4089df1b942b983f107e60fd42d68ef11dde31cc77a8ef90a9a2b3c43491cb0a7608fc0de821d043e1b3434d86cf0a0a11d444e84ef113516b6372863b0ae609dc2d68afb0d0221a437cc89f047e1a7c363c97b0b011a061f78efb07721a0234acefb0d03336476145ad87e60fd434791cb0a76084c3618681075616b2340c895076e16b61f0890e8b170ee41d7889483ff15cc13b83f307ea2d3c0ff85ad06860d147f78fe30a9a2b3c1d7868f112909de1f783f107e60fd4283869504ee2e246df84ff153a0bc436286cd042a162c29d84d709b21b1c1a28afb0d022d947fb8ffb07c23d342dd890f076a207a340c6810a0e09dc1788a9d1112143c4a746c787ea141c34a83ef16891a0628383f107ea09dc27f82150d2a36fc362858b129a1a541fa83ef0a0e09dc17883f109fe08546df86c50b16220c54e894b09ae13641a181490c760fcc366853b043a1b8c5a48afb11420d14119839f106909de13b83f50a0e1a5454d42778d2a141c5a486950a0e1b1c3b4893f0d02243c2d285a90df20fbc1f983f5113a135c26c8b2d12820d141a1837d12860edc7f88ff31fc23fdc79f82771fe91da634a8507165a21ec28689328d8f1de449546958ed224ac34a87790eed1a563b4855b0d8e141c34a46ed8dda1b9c4a647798a1621ea35ac6b50d431a8434f89048eef156c49847698a0e0bc454e855b10f624c428789328eaf0db4530434782d60d1a34ac3ef07ea193c5b74625807a29fa2f0c69f0dce1ae2178c3f107ea2aca174cb4f05d20bc41728e5a85d32d3c71d82e91e69001e0ff855f07e2001c7b583f31eea07fc2a2863b0646134c223855b068e3df45af83a508b224ec49c889b04721af2003c00703fe2d3c01583ef07ea134c229849f05b22ccc17683191cda3a147118ea306fa26e224fc2df05da396a1c2c2230dbd07fe2f081ff07de0fcc828905907ea415c34a83f1209e001c01285a514821f3426c870b0eda2d8c3208fb106a60dc4599829283ff00ac1f983f5070a3dd47c18f8902661894294849f0f9a1f1c3b687ab065207fc1c382db1e690e165a785ad068a0bac1c24277808a16ec13b4385808a16ec1f983f520920e1481f45e187de3d2c7fc85bb008a1782003c757000e0fbc1fa8f4b1ff2407481280450c4a27b23abc64f07de001c7a58ff90eae001c1fa901d0c4a04cc7a583ef1ff216ec5a7802b10760a54654874905be20c47e24757a0460abc8b745e187de0fcc1fa8ff9203a403c13b90208b5b0fbc1fa84d8870b412c13bca811481001e003827707070aac14f8f2684ef001c14a8809169d001e5a7802b07ea001c13b8b3307060b643bb81230c823e0c16f8fdc84ef001c2d68323169e1074012801d061e09dc3ab83850bc20afc3f243858b5a001c5a7830f04ee1d5c20e8025003a0fc41fa8f831ed619043b386ff0ef2495c1c28f8b03260afc04a427787e20fd413b8f830ed23daa13bc5bb008a09dc654475787ea3c9c7de85bb0c821d5c6544007969e00942d2835306aa205c599831d000e21341489122902f2d3c015909505b23c9c16f8f94800f0d542d68007083a0fd41b783d9102e0afc7e08f271f7a3ea44dc83451d95205e1fa85e11f063e2c09985b307fe2bd22f0cb4f00560fd42dd82df19521d243a581230dfe17848468fdf0266189440b45e180560fc41fa92570bc241ac7eb859b0266205a2d6cb4f083a00ac1f783f107ea413c82b8f630266189434a88ad06a60d547d885ad057e416c16f85c30b6a3f542f08831100922b61f786951ec60fd482b83f1209e0c8c20e86410ece1ebc37f88db1f6222b415f905b0b8616d42f048ad883a009400e87e5916e22b489380948d2b0fbc1558f62800f2d3c00386950fca2026894831916651f9634a861d07de0fd44d485b70fca0d5414c8f830c821db440e86428fcb0aac7934695800e187431d8323116e1a541a687e5101216dc4d28f27249a32a24d2c41d0b4a2a0a404c41d07de16945b647e5864609c41aa88ad03fb19741b24007800e10741f783f107ea0a540fe904f20ae416c15f8fb106aa1da65b8864083fb0a54003861d083a16dc0fe8643102a207409187530c820d546548f27057e3e2a0fec295083a0fc41fa906b1f06423402282bf04da3ef43a48355214a236a003c61d0c760c8c1a481fd0c76177434a861d07de22dc15989a51ec616b41688353000d07f631d911b07e20a540fe880905a23dac40e87530ed107f65a7841d00560fbc7b182ed1d0a1f940fe91de9013495c40482d096e31d9c3d788da96df05ac26e4863839a0e6a41dc5a50bd91f961f783f320a20fc4827841d022a414c41d88628147028c3f24b6d95063ec25b3c259007a027c8c34b6587c20d7a5b1c0610b8e09f41aa83431fcd2a6e1f78a9a96c31e745f84a9b82d61362493c6e5118d2306460885c813b00f404e441d91962a6c493841d00560fbc7b182df16c23f5459982d89537))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ec17e8b4f12660c7442e824d011a03bc857913911ea11dc31c42fd87ae05ac46080250b4a093404690af21a10bc618788e684f7001c121d193121d07fe49b893105e222cc4998007048a09ec0ff82431686243a13dc37b06ea2ccc4879129216e1b148af88f483ff001c13d892b024e001c372816b04ee0fbc1fa892f0a8e16043f988230a6618ec0ff42f1913224cc49885a50bda22cc13b82e5166644a44eb42e586f633ba13dc51b05e1049e2ac8840800f001c49881270ab908062b385651279049e0038127126107be1f883f30909049e0ed802b003a049c06b81c58ab648ca093c3ef07e6156c2458454800f21ec49b8127000e07141008b33121e09dc2a686e5047216043f7877b03de251c474827b02920b94482921911a50b961de82e511f21dd4191834a85cb0ef4195834a84f709dc2a686e5047216043f887390fe61ccc1f883f504f6241417281a314a605dc36342e5877a0ddc4e988f884f70ec488f41ef84ee153437282390b021fc439c83ef07e60fd42ab84df239614ec0a481bd04261b0c27781ee840309dc2a686e5047216043f8873907de0fcc1fa8cef06fa251c34785571212274426f41c5838a0e942a686e504ee08e42c087830fe1071646886e50a9a09dc11c85810fe21ce44f2858f121e0e943a04127800e0fbc1fa812704f621a2093c00707de0fd4093827b1145049e11f89370dca001c2b9856304ee0fbc1f883f307ea049c39887330f9e1fcc60f858108ee151426f81710b162b3c34791cb0a7611bc44a821d0d9a226c920850508be13dc44e4127926e001c1f783f107ea049c5c481c504f615cc13b889d02f247fc03a8525083907161be8b33121e050c0e291f11091071644883111119049e093837716a60d7a093c23f0dca09dc1f783f5038a137c2a285810fe6208c0938b2f0abe224a0e2c277029205c40d181771125049e11f86e50ac609dc1f283ef07ea1dc409381c505ca05dc32989b3199a482c0d1868304be04a42d882a90b8a015c0a480352192137c3928545214a048c3a385810e1a08043f785fb24810b961f783f5112609ee0b881ff8abe137a0e2c61f0c7a1a0a093c77104ee08fc09381a302ee23d2093c277047e1b942b183ef07ea052401a84df0a8a16043f787fb03fe049c0a887250246071449781c711ea080632989b316061a0a0e2c3e507e60fd43478559112a211444981c50c42482a0ffc7dd0a8a00d413b83f307ea435c497868f0ab222542c5889324821a144d9873d24160bf42df812900a60aa413d81510e5a1d62003c27707de0fcc31d80071112253c37481ff0abe080460f847708aa034c4338b5f0ede24ea100c7f3104608041be8b5083ff001c4a786e9111208fc31d8277114a07fc2a285810fe6208c100837d121e15fc1ef41ff8dd208fc2b1827707e20fd40ff8b33121e23bc1e682e5104e08041bb88ff1712250c0bc83a90fde0f6c46380d901ba03a4433893b213247d21edc3cd1292238c8e591f5037a219c06e8708875315fc60f42e58dd208fc13b83f107e60fd43fb8701183e252423b91cb0a7611bc0de821d0d9a24ec518850502f2250a100c6e904ee0fc41fa820083ff1ba411f827707e20fd41be81ff04031a0c2998653111d07fe13b882710521fdc3c6870107b6150c1d4890a800f18ec00381ff05ca080459983e1111a09dc1f983f5076e33bc2a6868106fa1a6c34f853b11010f861f983f511460edc2a686810d361a7c29d89468403001c0ff82e50dca18ec2b9827707e60fd423a853b15f60804487882122321fcc3f887fb104620643c683e11146251c1db85e087c309dc1f088690b160df434143e1876e32642f0837d1101080637b82e5111a0b9431d8201074a00ac1d883e105b2230c10983a088eb15cc23a91cb15f621b431d869b0dca09dc2d6458b87e20fd43288653165111d6367869b0d9a1b942b183f107e60fd40de821d043e141423a858b0a9a21a44518891113a226c11f83cd02f21944174458b87e21b341fa821d0a0a084c361869b0c7609dc34084ef121e44641db87f310d2228c44e882306fa14ca277c3a507c10b9631d82e50dca15cc2b1827707e20fcc1fa854d159e21a4451868f239614ec11f8895037a087410f86cd0d361b3c1e484750a0a226c44e81790ca20ba44488b3310560df42cb42e98bfa2a32172c6e504ee0fcc1fa82010772162c434868f0df108061f983f50d021a6c34f853b128e227c68f888083ff18ec13b8545098a2d3c1008277169e15140158b33121e0b6422982e90aae1a044b283bd0d41001e003863b0abe07fa100c243076a1af20ffc1490dca09dc42081ff0a8e1a544a38881047e08041da882b06fa1e243c3882310321a0c35f86b684031a5442085471666243c47483c10412034c188885883ff05243728277119607fc88c8581121e090411f83c1135e211a0ffc8410dca1fc43fd88190f1a07fc11f8201121e09240e686b484030ed441585e1128d07fe42088810d3e1ae41d783b510e6243c0e68248800f001c0ff884102e213bc10082e48d2b21042a388d284032104372863b00561a542a38947110208fc100837d1666243c47483c10492073448282cd05b23b3a100c27707e20fd454f82010d8f24f45c488f88d2b00ac77c83bf05b63b0c16f8ed689df2104372863b04ee13bc1d783b5121e) (ReplayFast.packedGroup 6 0x194662d82ed198d19266cd85291b7509260b882488c7b007c049463983d6358a310cd1305be331a30fc5b10b6a334a2fdca451a4517de11e87448bc3272c2d7c5eb09eb13d423745ad879e1bdc31745aba3e220b218fc317063e2b020fdc1fb01310bc6095849c8037006c14a82f0803722c40fe885b06220c5c462802304c2006c8c98c208b53088410c89da8b4b091c069855f0b2f14cc101458f816e0b6207cc0f9005d162e1eb8d79063a03bc4ba457f81a62f4a2bec059021a2fcc63145738b4e17b21d4c69f0a8e1ffc3f783a88193302446d4007800e03222b4c0072399159e00386488acb001c3534563800e29e22aec0070ad1150e00389d88a67001c8cd4521800e195a28fc00713dd1466003916489ef001c50a4285800e0a12277c0070bed0576003815c8923001c90e4485800e48320b0c00702c105660038158826b001c09a4475800e479a19cc007067111be0038ac48307001c0c14181800e06020c5c0070315117e003909c805f001c017441d800e16ba1fac3f505be39621facf3305c638da1f9c61d14050fc62ad8a1a87df1dac3df847c87cb1eec23e43e18d9e184a1c2c22107090bf637382fc87bf09941308b0c84f308e413c41f1847207c21e3c2a514c507fe25181fe84031bc4100439b81f226121cbc60314d50e460a0839086bf00f43be435d8156282a1a3c42d190d0cf62168cbc85f710b46d642cd800e0bcc0fe912a80b7159402d427b8076265a13cc6e5187d094601e883c84870f5c3f141ff8b4642b20e3c36f182906f6437839711f500a6128858c803b00a400d81ff048606f413d801d0a8a48cc0de801d126a0d1c0e388970a9a245a0e3c1ff061e07f20dec24303fe0cf413c401d803a07fc1a381fd037a0c3c48041bd848607fc0fe8263059a3f4422981c6803b07fc0fe830f078e0994131839b039a02ec1a38897126a0074489854b06be23c410981bd073a1b0c34d824303fa0f341308453089616347f28fd11f56245c1ae82fb0dca15f21e3c243038e07fa121c93503fe0d1c1328263076a0ee41218863112d0e5e1b7837111090dd642781fc86bf09941308263073a0e6c3668ce2868f43c413c433d81a6071a13cc27905e2008c130801b18410bc642581fc84f7035c0e3427984ca0d1a13bc21721cd090e462891f075e2402100c55b0a3e161a0ffc5ab0b4e21aa0fec8e503df0984131883e838f098c0e081c39c5e0b8c79641c185be0bb4729419182d60d3200ec1d9003902a600380f107a6064433383670e062144054811e82f3173c15f9116824f010c2db90fa81d3146430440dd979e2a4c2a58bc6817b012c049402d800e1aa450a402b9cf241140f48ef2803b099413186ab0745001e05e800701d2049c36a801d10ba009624789ca803b00ac0168025003a275407e80dc817b001c0bc802d004a00ac00e8689017a27540e0885d01bb037418e890e8383001c0e1921b228a0bc448740bd800e24dc05e8277005a0094015801d08ee27540e0885d243612444878bf512610706015802d004a00744ea8477126e02f413b80fd01ba243c5fa81c081bb070c07480dd004a169400e89450526464c47641c3800e17ac074417981d2001c2f58277052a02f4003866b07de0fc47a58ff9200a2a5481140e981d20374459885d000e1bbc01285a50522448c8fa890f0626239a06ecb4f02f2037418c88b28383122c49840dd800e243c3798b3301ba44a43c583c881bb03742f5800681bb0b24003890f01ba009400e921b0121037600380bd04ee0094015801d224e29940c280dd083a10140499129049a452c07782db072e196206ec523000d02f606e8007038202f443d808d0bd60b220e0c0bd005a0094015801d10f62174121831d13a9037606e885d01d32c2445940dd81d2001c45988f506da0372074c007017a21ec1268185146902f605e837501d2243c1bc88b302f3001c327865d024f1bbc2f5869081d3049c074890e824f0dd405e40dda436243a06cc4c508a902f605e80d9225222cc1bc8373121e001c37790e7042a0f2447a40d9817a2ccc1bc88b2817b009400e8193012202f4599836f11ea09fc16040bd84ee009400e8193012203641f883f503fe02f45c4890310ba239c4958127047603742b381790e121fbc0e0893104f616143728936838309dc20e851f000d05d63ce8966824f071c0e0892f024e226205ec85d11ce0364074890f11ea001c01285a5052600b42d4833d00560b7400e890313be226406b88cb059a02f472783551c8503661af836f11ea001c32e835f06f2036445990c1070e2d2c00386ed065607f413f8279043a05d41fa83f30d1e0fc45c48201047a0f1c0f7894d0d3e0f7c4508afb03860edc384882f0d750f7e01583bf05b20e6a0f7c0070dda09e40ba83c704ee231c003832b03fa09fc13c821d00560b641cd83bf11220c3c44640d981b20d7c074c36f11e903661af836f06f20364003832b03fa09fc45940d9800e07bc32e80d90dde26741f080e907be22d21f0c0070dde22ac1efc5eb07b7193c34841ef91ba0374074885303de23da1e4c65d06d10ea6372858086eb486c003435f921e0ef43af800685d30f34174434b8ca60dc434142fd8d96431c88c427b90be21720ffc3c9079a237a003c3ef07ea001c0b581ff0a422c4a0ffc00702d609dc49881ff126e)) (q (ReplayFast.packedGroup 6 0x10043cb879310221bfc65381f10002077c4e784cd198d07c665380a5082e1b242b586d70ada1a4466986790d062f245e68547212d077e65380a5082e16cc20087930dfe1e6c397811b054e273c2f28cc70cf2334c25986ba82a302940a885f90ad606542b78577014a054420b85f903be187c0ca8075045215ac2b7821b0ada06e423188011496293c6638dc90a8e266438341df832a01d40528417045215ac2b7821b0002133415481b9032f200435e4195814a1b2436b8d030d21054605286c90dae05240a88195032e30043484197829205440ca8a45043608a403a81b1006a029420b822d0ad615bc1118525100234cc32c8129029e2a843968d77103612f46e4861d05a1065610d822900ea06c405286c90ad615bc36b812f1a960f1c6b984c90d2e20046dd4151843608a403a81490362029420b8493025e000415481510a520654327821b045201d40d885450ad615bc292843909b1065605286c90ad615bc36b8d47078e35b42648697100219220a8c229014a0004138821b029206c42b682c713e504be05285450d9215ac2b786d70d22149426d40a5825e1144052412f814a151411183c50996086c35b41198f3a1f0c27540a5878a15ac0528151035a15bc292866b099a04646c184b51ae6186c35c856d0ae232bc2dc8643102a20740918753025e0cfc6ad86b306be3134225843f1ae235b4294845917ad04be69f82290dae0d9c6918179025e19020a8c3c5014a133408c8d83096a35cc30d8d3f0ad615b460b815102e232bc01b85b90562065413686b30e9e278c6ad8811067e190c69183770be9065601b82b108d505460b580a4823302940b58119032a0f1405284cd0ad615bc292866b19a61a0c4ac8c068233054414a8195023202941e281ad0092323414f8c9a82a306540528151032e1a0c2db83c50ad606b42b785250cd6190c2db913e832f0f142668cd282a306541e280a5099a334c0ca83c50d7215ac2b785b70d06301c01c83fd13da1e6c335871702a106562dd916d055604620a8c4f324f90466052811918261ad46534119878a13346ab84b51a96186c2b5856f035a14943358657194d029635c85450232137c52280a5041a0b3c1c382cf008608a436b8a4506ce05e40a88d391a020d540ca84010b76334a0cac1290ade15b43c8879b214a048c39788db064e053c14a861503262684256415184521b5c522836702f20f142b7856d0b6e43343cb881104be054409284ad0b461854321866b0bda0a548b68ca282a343343cb88110f361cbc2db80430a0e1b6c116856b0ade15842b68571149a05440c98195032e07a40ef81eb0a4a19ac32186470616186430b86b103e228a45b482e917a9097e8668791024604a412f42cf84521b5c522836702f231c464b8c6d18d616dc1aa82cf1356319a167c61d0ade15b43c88797214a048c40888db08ca190c14a81250cd62454256420d814a08a42a2811909be29141e2856b0ade086c0d8820d059e325c636861d0e3a27b2167ca45059e0e1e6ab8d1d0b6e1302167ca450ad615b41678129181e34e40cd85b7144a2ae2167c387059e1c943c8814f219a066c61a4387981e34e40cd8a4c859f048c167825f8c3a097c56442cf986a066c5ef425f8b6e4334526879706ee49fa052c2290dae151408c84df148a0d9c35c83e90ada15c469f8c791b06348c12f812908460b3c60b805903361d940a783870e4a1bec04d84331ada027c0528c4d0cfa3422167c1291a7e1ae40bc8ce70b8e01841aa84650ece1ebc14f827c82330464167842398f2010465742cf80860114633420d841a010c01c8c02841b31e401a8c1682330464657811918f20f142598d73025634fc34586b907d215ac2b782590a4a064c516820d10261c9485f8ce7214a1d3c0308299187648d437d82f3059e026c16c8d088233046436585bb135645b43cd872f052a0f1434584b30ad615bc292911d032618e41a0c20d0682108a365c3c50d1612cc2b5856f1986319c095852503262f7a31ccc71053231aa0a6c20d029a04ac31c46bb998630ac63341198a8a086c111820502311ae61088cb5042235a42dd916d078a08446a18545045215bc36b856d052a0a641588ce91836204c0bc806906ce4444551462186aa1902152c1a1054a488a1e2c2290436491411682290ad615bc10d8223078a20043108658878b0f142f386b90bd6267c20e46218d7608b436d830b0dae08a41b4856b0ade200431086c90436439c1c543c58d7608b4364821b21ce1b5c11483690ad615bc11181b90d7e20041e286588d7b1af466346c78452086c92246bf8d921b5c72846bd89aa45bc6bb46bb8d7a0afc30786ba8d7b1b2436b8e5122391aee116821b024208a40dc85cf04c215ac2b7856d0ae2107435c8801185236bc08687e91382151c4e246b98d921b5c6e346b78406046235ac2ad22dd13061fc879b0e5e1fb40ed811887ff125465a85b307f21e4437e86a5198606cc09284c118ce43742b5910107fd1a9e21c86488a6b010c29a46a589ca437208cc56b0ada037408c85490da11a8601e8a028d2b15d42728bc08d1f003c12e46838c3618743418cc28d1315bc2b68d29192a365a342cca10c851a0e5228ca28ca30a748b646218c42478c328468184e21a941548c068ccf34a469584591a4d0f1e20b8001078e21f232bc5b70f6d) (ReplayFast.packedGroup 6 0x105a0a7c0a502a610f46d14125824a1e3c03e4125824a053c33581930f261bfc03e8417023616cc2f1414f8f261bfc03e814f082e046c881414f824a053c0c9c79b0e5e1e4437e81b900fa010c0a480a502a6334c25c8cc30d76064c0ca8151198d06562b8807917da32d42b5856f13361a9415f8c9a829f04943cd872f037201f402180a502a6334c25c868b1986331c0f18ca6824b06540a781250f2206e437e810700f202940a98571087a32e422c842119360afc56a41958f261bfc0a7812500fa16dc6318416824b06e465a4107824a01f41fb8079014a054c2b5856f020e06546d78525035a1314257819303e106e68b7807c832f01f40a483f709261372083c107032e049439b807d045a08a410d82230cb22b1c66341978cd601f405281530d921b5c34984c7095e06e46448c8b192e065c30d8c39007e27b20dcc07d0372247430d8d4b158e1a0a0dcc07d1aae2b1c669414f892a01e2092c56f0ad604940a78800833701a415f9156829f141c363414d876e2982092c5070d7d041e114821b146901f60528153089a01f2081c0a5098e054a03ec19500fa35b46b8812f189a01e424a8d6908b208b410d8571023e0b4a03ec0a5087a054a03cc10700f2077c60b4079820e0534614807d014a054c1fb8079186a19ec09284bb020501e603c8045020e01f40a782990e86053461480a502a612e461292130f221e6c3e1872f092e078c60783431805053e083807903be45bc60b414d80f201f41558107029a305c8b78078829b02942618152824b041c0a78c350c363092083c07d00f20ac48b780a502a6077c08384471ae1041e03c807d056245bc0ef81251b0616e40a680a502a6041c2298c4c829b248c4a8805906ad04960528153089a01f403c82b122de04940a88d76824b053403c807d014a054c25c82b1006e45bc2268d73024a31e438990bf03c5053605284d302a504963f38aa506ad01e6052815300f2319c269807918ce066c6038cc700fa02940a98cd30d0619ec2688959195d01e60cd8c07198e02940a9814900f2049425c8a45029a334a092cc0700fa066c66381a100f232bc01a814919861aec0958961054a1c942ca812509d901e660380350336331c03e81a1014a054c1208cc303c61c9439386fd0f861a643ec87e700f2133c669419b980e01f40528153042208340cd84c30cd632bc0dc84170d16334c341891c841b08443358c0718ce083420b868b0996334c657868312b1084605281530f72131c633420d980e01f415e811b0bba02940a9814901c630f42278caf0af60f1c33c8cd2837302940a98caf0b66258466184b9148a334c0d98ca2832f0294224815282fb0c6c23e414f980e305c02281968207301c31d814f182e0114909879710221e44091879b17ca300c26e8493020618740d9819700b62f820a7cc070b7202940a984d1096e300c61280410c3604ac0a7849d09ca306c3a18211082e046c33b868119c9053e095861b0f9a1f0c39788150d0a053a0a6cca318ce32bc0ce81b2829702940a98cc30976319a03ec21b045206e40a481b11826329c0528153045a15bc111820d0cb205340a584b900fa28cc6a5821102f908360528153098a0832120c0a5096e054a0dcc0a502a608b4114821b044631c40dc84c70cb101f620b800100fa1c1a0dcc2290436141c0dc80a502a6134c106cd57014a054c2b5856f029a12bc26385251a9631c4261866b0c36247469f414d845a08a4364856b0ade086c11186d70d2605320f8cc891b72369c5288d7083bf02942268152836716dc8994197982e27b461a4195814a111c0a941038ade15b46078c95184901f6388803700ae0a6c03e407997d2186c05285610206049402c8515093a102428980790ce604b409880df08f2090485d858282a302942628152825f02942298152824b330c2728102814b04bc0a884d5014a000420b8125194e34fc2da8650824b02940a88001025e13340ca81250326105c2b5856f054e065a0a8c12f032a04940c9856b0ade149409780a5082e118c0b8812f032a15ac233412f824a064c0a8812f148a0d320a8c151147e04920a8c0a50bf204940a8819f198e049405285f902a2067c36b8229000209c41b48417054e046c2b685b5147a1d2c8b686ff1aee12f435385e506ee2e020a8c0a5082e15140a88d3f0b6606cc27080010ca2329a0d9c125032615ac2b78525014a1b2436b83da82a304940c980a50d9215ac2b786d703be04940c980a5045a08a4364856b0ade086c11186d70d2e05364008658824b029409285f90ad615b40b5817113c5049605281f10002105c0a8829d0b6a28f492d8751024a1cb40d98341029907c6052841702a216d42a281f1041a0acc12f81491532137c8b685fa84bf02942fc80a5082e054410682b303e21b5c36486910b6a15ac2b6916d1b0619e40b5817113ce292c2a48a4e841b07c4052841702a216d469f8d57008a26ac3cd8753055e33520f8c5450436088c0f884510d6d07c605286d70d921a4420b84cb08c605ac51c41df899233020a8c151014a105c6538caf03be334c2288683187a038c0f482d114de206a0efc0a504521b242b5856f04361b5c26a84c90d2e06d44008cc682a3054405284170b66077c0218c07041a0fe489a81f0841b02942fc8195082e000426683ff198d077e05284170b66))) (q (q (ReplayFast.packedGroup 6 0x3c3c01e82ed08b2027c06087190e3e1e743a884290447164c135419d8ac613f2031c56700c5059625885250ac626b2063c0c702ca110c04b83f1045a019403490b504460ba418f847903390c7e18f8b9a85d3464c04b4223812e464c4b9419d93762b5418a8b56818f11441168023088601e40408bed00ce03a40328069216a047c2ef8253064e193c06384cb069a0d4427b83330785031e221822d003e019403490b502ca2fb403380e90102177c08f8253064e0b6410c802300f20674327860b0dde13dc30a85210cd600b40978439074e0f0c17480c71eae3d6c0ee8f54818f00f40e080c703820a5c5018fae833b08b40328069216a0204221811f04a6012c4aa82231c763c9c79a82e305ea067457442238706088a193c0690a4a20044aa83831e96088e14b8f9c81d303a411185ed0962172c2824165845a019403490b5003e110c19181651d923af414b8aad05be0b647694165845a110c26884cb0aa612fc26a80fd00d20c9c7be9087210a41fc45483290d660592194c5b908d6255c002803d102a3a743e1843b04ba14a4839432789a2110c2658553045a02045f680670446200426a80230dde018a191c22d00ca01a485a83ea8547420c25f8f1682cb05945f6822d00ce088c034844306460a8c4548adb088608b403488a915be296c2a6844d21090a8e116808100d2110c5f6880105462f145e08a8f15ae1534193921b172d0a8e194850b13c20a8c4f8432995b62a4c151c3291ece13947bd84bf096e3af422882a286530aac14b8f9a864f298414f82ab1e490c8e04b8323137a27144b489751382153428489c30c5629944da875713450596116844302c90c8e454897482cb008c03c809702ca019c39542f19d323aac0ee8e9085d339d473b8e7d03ba39ea168ca650bda172c8af42cf92ea11e456a42a7a16a2652016c3d1005a028a152c3cf0dee0492151cf7f03d238da14ece2d1e9a07a475a429b886214f214cc57501b908b605e804b045a132404a816b08a2123c04a824d08d206d212fcb25163e142459142418a9a151c54841d583aa08be0e8802e845b02f4247804b0452169c04a816b0b4a172c2e785a3049a20e48f8822d08a2047c115834d06a20e441e1807d06621242116c48f157a0602114c04b012a17b405e848f049a08a4228811e845309341128a348447283c30485ec843716242c382152461084621f8abe841b085c8b3420787a6061403e41f382ae059c16641f1849a03bc03e41e3890645e20efc2d503aa460485941b98c2211a20d9c2b522dd06b630084830eb611c45aa41a18c9a10720cfc5cf02f2183423a841d0cc2028a0cec0e723e626842a18d60832f143c3748ccd21722cba0cac3cf0f2a064e091841c82fb05f40c981a1033a3ad20c9cde3033e37720bec9291bd1000600085ac82bb000458d415380021ca2003c001000d04de000813682a30004103414f8002181a0a5c00113f104d60008760825f000431741278002189a092c0010b91048e00086348237000409a410780024652081c0012161038e00081f281c3000488a40a58002432a051c0010dbd01f6000822e80f3091c0ae40638a421a4a02fcf3d06aa3c9a02dc45900b21f0423e400f801e0014060400d871e0cac3e9400180b6040c02f857100f2000400680e317da01f4083803f014a054c21e8cb5198e052c65c83fb09ca027c22c87910dfa1e7420385990851016e02d805f801a175403e405b8002319a006c12f187a0004083807d00f202940a985710b7610f42d08c5517da31448b68cd9135611643c987bb02f900060528153087a017c095807d00b615c403c800117da010c08383e70ad615bc2b680631b462ff46ca8459001a0fec29a8791176e2ed45dc892509e2028c4938bbc80c7054403e805f00860fec3cd872f00c6366c0f18d4680c701f4021805f07f61e6c397857100f200045f6806303c6350c006c07d00be010c1fd87910f861e7437e810709ca116400682f080c701f402f804307f61e4409186fd02a200042b8807917da041c6c6842119f209840bc85cf06a61904699862d0839017e02d80a502a6017c21e806280bf016c03e805f1b86291469c80e10f22288c66940e18252041c02d857100f200045f68d9508b21bf4091879d0842003468080e1064d017e2b8807900022fb408380a502a612e46c58459024a1e4437e879d001a017c08d8d2e801b16742cd800c824b02940a984b900fa288c661411b825215c403c800117da362c08386fd024610841938cf501c30d4c0bc4063814a054c0a784b91b2d016e02d807d0b6e18ec2b5856f032e186c4b0852d1239016e03e85b7008610043c987bb0f361d4c3c8857100f200045f68125020e11dc052815300be016c21e8667194611f418d8b7280b701f42db804308021e5c408879b0e5e1e4409180010bba049403c80750ad615bc2b6861d036604a409384650fda0ca448e86450796038411986e300b620dc5f0827917b5017e37e857100f200045f68107014a054c2b7856d04ca0c8c64a8d8b087a1a242108cf502f2173c02ec32f08390036214800b081500060528153087a06540c98417024a0a8c5f4810700fa010c20b91b70f261eec3cb88110f221e7437e85b30236018c000845919a6102c341800b001a017c02e8c450c8a109c29a892708f5065665c8193881a) (ReplayFast.packedGroup 6 0x67417681d3021604c42c9831f08b21c648368b6120dd06767558ead1d4e442c1a082f082630bb417b40058b72074c002867b1d1a3aa475184590a5204c43d887cd044504c672585b90e161db43a98c3b0c4209a417988bf1cc20bac69d8b14800b00147458ea31d4a11642ba8bbb04022ee2002c5b90c36190c40a881d0f861d4c136800504ba127429484e31d520774747405f801e000c25f84cb018e0a545f6805f0b720674098843920c2417c33d861b0c8620743a9826d007a1144743419d801e017c00184bf099610e422184511d2641cc096907082630fa4007805f0b72096400184bf09a2132c06382bf052a10b421c8451026241ec83a8d991f663a5c30d80610b8e00f4176810b065104c62dc867b033a207409887531c92079601e826c833b16e43218647248e186c7f490770d660cfc81e4131902a207437e87530d4a09b401e8e94825b186c33d82ed0d41017e00184d517da017c21c906280bf000c25f84d500be10e483c405f80061354265805f087241f202fc00f0006135406382bf052a114421c8e991f6a00f417686a50f4a1d4c133400f80061354007805f08723de202fc00309a2003c02f84391eed017e5f6800f00be10e47b2405f800612fc007805f08723dca02fc0030996003c02f84391ee9017e063800f057e19ec02f844308723dc202fc4e50aea14443eb86fd0d4a10e4791400f88a2000c25f84d10996031c15f8bed033a003c71d8e3d1c5238e471984e50a52186c1694011a1be1262007c003033a12fc26884cb018e0afc14a8bed0886003c7bf8f891eda3e1422c810b03ba26ec23484fe801f0cf40088f6b1ece3da4085857500be117422d861b0cf6003c3e387c30f5620545f885930c85003e30d85291962290424c825d1e7613a42738131001e1ec43f58bf10a9e15442f886b103ca3b32007c721001e0bbc19f8f5480bf14a42ba810b013e109c3d487bb08fd004616e80111e4a04b479340118a5201842e380110b26086c5f884e50f621eb458b870b0e421f2413e8c3b04ba017c17982f5001e0ba479a42dd9ef63e0c22c810b0aea26ec2a98bb88023171c030809f0a52186c00885f305ba3df458b8f3508b2109c3d887ad0e161c843e4827d1876097402f82f3001e0ba669d873a85bb186c27282d389321f143cf86a4833b12fc26a84d109962fb47b78f911f0e3e342218f81025b11641a140038886031c14a819d099212c4096843900063c6c75f8f090b72074c2288e2083a70bb41af400397da031c14a82bf033a130c258812d000610e400d804b05a63b0c75c8eaf1d76116429484510c16383c08589c7065e074c29e91510eb215a40eb82dd18be30ea169cbed018e0a5415f819d0992130c0968439068e114430582d305da0bac16f8e191c2631d457142d384b20fb417482d31dfa3c3c7638c7f1c3a16e430d80610b8e042c01e83298d4209a41288a1f08d619d4337874905f21abc36087fd0e8d0b4e29482d31e0a389c22c82f786be164c19342d38b720d7c1348e1b0e92116416942e99e3a389478685b906bd0b4e3ce87c304471a3c213412d833a031c15f829517da3bfc7648ebd07d201842e3812d08723c1a096c4b11e22132478b861b0b72130c78a8c83068e114470f803d05da2d9c0088a03143e0ca4098812d0bde17c433a866f05ee0424766419d818e0a541748223033a3af47898f1109ca113478a84510872387c783803d05da14a4135c21b04d61d243ce87c30c662fc210dc5290b2616545f890a709310676226800304460ba4063829517da114421c8383043611640ce82d31c1d06761c1821b00360d5c176819c87073894786810b08b226ea1abc01b04360d5c2c9835f033b3884711819d03b90d7e085803d0e360c7a10dce1d1e163c24085857509ca270410d89bc86af11641938e211c460d0e0ee83418aea086c5dc43278216027c619831e84470ba4063829517da3bfc7808eb9064e3c142678f0308a210e470d8efd021600f4176831f0e321c7c3ce875104462fc2193c2e90c76113426d42e98006006c06384bd069a17a431b4003818e0afc14a8bed01fa0ba477f8ec91d7a114470f803d05da0ca47898327092612f425b82a31e2a16e433d88fd000609ac1f98ed303da1d2476c8ef3214a0e3c46d835324e50c9e14a80fd1d7a387c1948469011a13fc2268f130aa60c9c26d4329807a132426184b11e2e3c5478885b908d6000c135854b0e921d443e1871f001e0972174c45105d2133c2648553097a031c04680fd052a2fb423484ff0652193c4008e2310c20bb413387510e3e0c7c21c8f0a86533b0c75c8ec10d2a3afa193c64f10010ba6174844d018e023407e82bf052a2fb42288439137e0c9c7618eb91c1e3abc75d832f0eb21e0446d8c3b06aa0bcc759832905ea3ac469d8eb707b207b41dd432985de0b8c75b8d3b1d610c9e19382ed05d60b7c70d8e111c3a384c70c83290eb20cbe3d184208653236c61d835505e634ec70a43278b7209a43a48751214a1c7c1938efd1c3a3b1c01e88fd018230ec768809b05e60b62193c5b904d21d4438f831f1c22386c712874f10221d243ce90a50b7211644b38e1311b630ec1aa8e15064e0bcc69d86470d663862193ce250cf6388c258853d1c420ddc2948a3a863f00f460642e981fa031c14a8bed1d8a3c1422884391c4e)) (q (ReplayFast.packedGroup 6 0x2a601280071e5a0b8c71780e9022a3d6408984511ea604640648f610586040405491aa82033d54080843f1ead02a603980a901c904062d98c6308b205d440240e98e82364a012c00701920b7c0e0845122de3f1a003c01d05d60b8417780251c5603a408080070bd60b2408a85e0800f040417082eb004a327400e80c3000e183402081118246049c1a440078186040407490f105c20bac0128c9d05de38ac06383d9003a0b2408a8111008e02340418a270c264a8436286c3000e09d41d34101820203a2095c5eb0dde43fc202810981c20a4a074c741018e0f646c440d98a662b82012c0c707b20b6400f80af01660b5c06c90f1021203a42f582c3025a0092084c58f01b22afc87882d705b202cc17582ef23c638d406383d9018635e409482c300e638cc0d2848f1c6d03a656983b90e9a29dc18680e881b30b5c16c80b3015e44bc08480d9003e00742f582c9058604b44e5812b02631484623412d803a1b3c2378da10c7d0366084874105ae0b6405980af225e478c2c782ef018e0f6417580c324ce04a41648e3f0cfe19e439d8e4109920364095ca8b17b206a403e4129803a17a430681070839046608081098e822652063c0c705d60b841778f2b23c638b2080d0f11af103a652c830f14ad032606382ab053e0adc15c8f211bca066c7b040c79e7e0b7c1768fc323c6398a033c01b00ce035a05cc135005d018605c914d00c102e628b8bc880cf06043954023930225f41b8898c801f157429f4005a3a6097a001c0030292008c002800f0036113422880410c161834033834d06a20ccc09183c304420864101400f80361134221804b079e2884306860b0bd6464c02080010122049c0b284da800b47c4228844308d2008c041808d000a003c00181490096031c13283630171031e228844308d2008c041808d000a003c0018149009602e41b485cb018b198420e40c1843208ac08f40b9817217ac0de891b10ea0ddc47840b9937e10e403c8067069a019c1a883c3071e0cc424880b9005d019e32680418bd21072011c005001e000c0a48bed045a110c011806500ce03a4228844d0c160304191808100f247c402084c90a4a1a1c346802d07860d42020c04b0082172c41c85e71059030650d8255012d00460088982817f159429d4063809612c42928505135a11a4048406184862a1a008c0111639017e3698540800b114400240418bda00ee3778062800b2fb40028295045a003c03290b5003e110c00184390026010416c80611c5a3d1c7a28f2b0076116402f859e80c30a5c7cc8e451f363e4c22c85f3064d017e85e896680833d0c14b8f9680270b64685401188f22c8a002c439089a001400180130022110c7a34011808201843a8871f0022110c22890191cd2027c0f482ed0189004e2268005001e000c5f6801300be3d1480880610ea21cb438f84511cce042c13d405f88a2017a030c5b91479017e22c83e90292017c78f8e2d053a096c03085c70076027c08580bf0e321bf43ce86fb081e109c095812909c6149c7a48c951e71017e2dc804104da1d2456e86fd08423912009cfff1e862b742288e64800b003c21c8004801f01a42e782bf045100160018bed000a003c02f84c9097a110c7cd90011e8e402c80c9017202a096c03083e9008214a4272812b09361f34009809f08a239a202fc4432035003e267844120350016226842d00062fb400290131ffe3e646a29011099212f4807900d0aea1394007812b0d4a032423087a10f921f6c24d84970a22144c2958199148d00160018bed08a2017c26484bd000a3d0c80190071cca0104176812b013e042c06081190e31001622c800502623d340078f4a800b39b473580051cdd017e8048f51033a39c2007c47700bd000e5f68003001e110c0808439018e113c0968ee31dd63bb42648108818f2fb406382950006003c21c8443020211340968ee11dc63ad470b819d88b204c2096c4cb09aa12fc8129009203e404c002902882033b9426a901a801f000c063829517da003c21c801108863b948008f470996134425f85b9202e406480a84e50c3614a424c87cd08a21d4c0f28e688023110c805400f8006031c15f829517da003c00884391dc5004626584bf002204b40ce8101087240320cec4391ffd04b621c900e820311442dc84391f32399c352803d05da29d2008c4391e89003e0018bed001e3d0c75a84cb09a212fc7a58f4d000a3d22007c003018e0a542dc81d3001e004426884511cdd004670b844f1dd5003e23b800317da15140078011021212fc80181012039017e2ba805e8213151423b8ee91dc204062ba845900bf29a45dc4011899612c4773400f818e0a542dc81d30006003c26584511c2d003e2a280c7052a16e40e9800317da11447328e6d000b116423b83428007017c0078003097e135426884cb018e0afc14a8bed08861144002819d0022419c832812d1d1100462dc81011d3a3a6c74f867b09ca186c2948010820316e401e82ed013e09b43a487510e9e42943ce871f102229b418f80c5020204240ee908120fe36947db81e10cf630ec46d86a10c8e0be41ad83590c321ac476641dd8b7200f413687490f864294176861b08d6280c371867b1f7236a48428c3b11b614a40f086af05f2470c24c419d8546422c8438ea120d214a4272803d05da09aa002c41f000a) (ReplayFast.packedGroup 6 0x186005803f05de38dc00380611ba204343019179138a0ed44da407b88ae121c43e4061801600fc1778e3f000e007403086030c2645e4362804500f642d450285db043e1cfc20e407b803a01a403d8e31009602f4048816b050606841a8407b9c66170c0ce8031008602440b58e0e80c3033c16180070016066401f82ef019e0c04181807304fe1d6c71683d922f228445cf92a10772289c543843d02a100fe01f800700c2180c85a860d00af015c502403f801601847908f610b8a1044717807b007e069203dce2f08223d6408582c312e90186030860f0016023c6f28061003a173c20e800707aa01ec03991ab238a158c35480a480f7002c7ac8e2f006604140cc801d0b9e10740038f5523ca016404f807b0e1e1c5c37e879d0f3601fc2cc8591146e3d4c21c8f57037a321203fcf55081601fc0de409f80160adc79f408f80c2002c0cc801d000e0c0c1ea813280ff02dc2199107087a07648724061801638bc0308de5020a3d8415d82c912e901860058e2f000e01847a984431eb2042c21c8471137601cc0de406180163d8471780611eb201fc0478f550b8600fe01f819c811f00fc2d9843700e63d5c22b809f08021e443ce84290b32067203fc29506320c6c4da9229012d01862d9810b00b728dc3c986ff0f7611f422b805b18c601cc7aa405b85723cfa01bc0ab01c607e4038811a8017001c0e0860300c219f4005860d006e448c85a8057960e015610f812900a701142c58aca808b0c6418d89b4806f183c30680ab0cfa180c1ea801d0602173c0cf841d024e048c083821d084a038c1a7400b80c2112c00386030c261b0c0e080610cfa002c85a821f073e10fc10b80ab2246114417582f308a602a48a88037058a01147d090311c0216d40bd4045808a288c3cd871700a638147d69047021a015c03d4053833a16f42e28db51be23e947d58fa31f4e04342948978806f007402391df03ba15a2005c0070c06184c36186e10382018417582f308a610fc22884710152023c0058e05208e410401b810d00b601cc81d400b8b6a002c8168e01006e15f4039902a801716d4022819d144616642e185c10b7e1e443cd879d0ec601cc81a903920663574701810d252a01fc190800b00aa014c11e81d2811f0c04055867d07aa00740238069005e07441cf833b027a10740ae82830226035c0a9808e81530bac14a831b055e078481890472082033c511903b0f2611641f24061800e180c0e082ed05d600740309123140a42d48e48e4705aa087c10b829707ba0324306860f0252041c20e85cb0b9a082c21980a912ee0c7456640c980c2032417582ed1c8e3a042e28297088629f473940c985d60bb47408061000e42d410f8a050c06184c73c86c50d860e7c2da82eb05da01847238297000e0bcc5808e73087239dc72385c5216a03dc891860305e600742f1817b100a375c37e804b084215a473a81450d3a2cec0484061800e07040648060826718342e7841d024605e415f819f0bda0b6c89391f281930bac176860d0c060f5400e85cf083a049c74185b9025e39ec0918e5f0c1e03248b78e73089a10e473f84711cee000c5208dd70f9a00dc4db40c985da0bac306801d0b9e10740978e7b0246397c09981271d06183c73c829506360ab46eb8179033e033c1a9910701520fbc23240618192123c00380c90efe0bac17681c10602451408f86e10d861bbc123824d03860e5c73189bf1cf243c45638e73089a10e473f85410532018406e41c385d60bb474085b5055e032408e80cf1cea318c40587990382001c180811f049a288c646804b1ce5032617582ed1d020abc0f282eb05da3a0415780c90592001c17582ed055e032414082831cc6007420e81c3158e39ca0e1c04b012205ac3268350819339e40648069019e024c05e8e750062070c73941e5888645bc73941e1855e0ab47024155815619f48ef81cd08a642d4023821701ee0b341028155119d077609c820483a714bc21541c185be0bac003910f038210fc7e5914b224a20fc10b807307ba3f240e989cd0c1e06fc22c89bb063a2e520e9c4511f8e011415781c38b8606720decf5708b23d520d7c3b9173d06762d98bfe81d303a406e419983860b841778e2a82cb110c718412d9ea60b8479741199ec20bbc71f40c780ae171415d80390b66031a074c24116ba0c3c5cf40c99bae04344ba40c782f6178c1888bf2815f094c08f402580ae17146054007804a478c00380e9023a183c0ce8007804a478c01280e905b2005c00f80af01660b5c0cc80e902320234161848f004a0b5c16c80b3003e163c00380c91eae03a487880c71eb22afc0968073139605947aa41a588863d4a064c02523c60324074811d0c1e03240cec0e921e20b246bc40c9804a478c074802505b2005c00f80af01660b5c06481998332182c0944199812a183c0bac24d023d0326012800705da0b5c16c80b3003e163c73b80e921e203240638e810b6a35e404682c3157e04b40398e7518c6202c3cc81750886288c73941759cf2272c0b2c1a5061e04020a4c1a9035e01f2054ce771cea116473c4025800e032408c80251e5a0b8c71784511ea603a407e80a905920b046f280390c1e3d640a48f55087e016c7ab4149842201ca054c0e921e200940038f2d0232031c04680a903363c8417a85eb02032d34509837d16b5)))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc0dc8367094229ec074800d025a02340aa8045157e001c1d28061061e2fdc50b8b6b0bee2cfa030c7b5025a01d40068007074a01840a9407d8c26028c08b80af00f905962ef824702ca01f405780a282f70554061812d011a0034003817b025232cc36186f70c2226fc1d1832b00aa342a0bdc155025a02340478165848e215436286c30dea18440dc8525023e200c075843300f222f40b0408f82aa030c6594061973a2e7c5a68b7517322e545cd8a87032e347c33683cd0bfa0ea2022c7b500c20594022808f0a9a23620b2c007074a0184022808f0b021fc440c91d90a2e2eaa0b0c86518ee1152095c2c3188e1b64095415d83fa0c3c486415593d2123c2f04153801a12320a8d27309bd01b603682df05da395a065c0bd1a1619fc05b40c78196034c01783c303a2031a096c00d025a0b2431140d981b20b7c1768e54828b0e5416b40bd817a0b7c1768e5c827b10bc3ad413b801a364a096c12d04a643a40618b46825b0b240068d78825347c41e140438d860f82006c0432296003448380388203031405140f38ace1a42005c01f0015038630182f303fa0f5437785210145027e283880c8087001c006804323e20ef416d8017003e024c04f8477000e010c1de82db01e642d4181801f0782003417981fd07aa0e9408c86f723de21e410a810101c21a6c52d8adf22b22b6a080c41d0caa0a4204fc00700860ef416d80f3216a0c0c8bc4043808642d4006812c808700340948301001a027c02181750071010e0068101012e0c0c08080690602003404f80070e9a0f0c1c791f708d2184c37786c50232003400383a5191a01241b3834d0b56445c31d85bd00860c645138b9d17362e7c68f8a868267468490b412d81de00e2080c101001a04a624780388203003404f811d0071027e00380a9001a0bcc0fe80ab0cfa0efc3018101008e2c44005809f0c95010e021916f1ffa04ec76f40439e9e3d040218eb48203112c30186130dc2046421f80070cfa0efc054845306ba150405d800d074a21e456d8ad914b62b7c4b58a2881b333ec797406d9c660b8c798400d80da0034483406d8592180c006912501e601b40458543107e0a0c112821f05e607f40f98335083901b6006883f04fe0b2406c912500da085c10f914b05e607f400383c30a3e04a450888cf020104a646780571a15046e085810d1ba20b7c6e940d9801a20fc1419125043e0bcc0fe80d90666107206cc4750745031e19883a2801b0b240069193018e0b6c8f88bd8818f00341de80068017005400540859232198c20e400d818e0b2430182f303fa001c05480d9010a022c08d82c305060c040d08191001a324c1e140d9818e0b2400382c305020bcc0fe828303420362063c007059203bc89182830c060bcc0fe874d0786068406341219efa45bc8294045808a2eca08dc67d077e0262047cb79011e2eba08cc6f50c51044e09784de822304bc0a34101888e080a062c6650189038e3fc8103119d03665ec809105b6012463a40d79cd20bb47a340c99e960bb473640c7a29e03bc140828305e607f416a800d08be057c1a640bd9e6e0b8c71f40b7893e38ec1718f34815f13ec29240a98726481a04fc3d5030207c2047c377145501fe10b822503e606c203dc21904560482030c30f141a2d041b78a1880ab0404187805480af233418e8055a542289a029c6ef0ace1484348404596fa0ddc517403f84e200240c94039808a1dca005c0210a85001e01f80070016448c01c844b00a500e63aa803902aa01941824053800e002c01f80530c06183441f9123216a2c1c02a867c80a7002c00382c50c0645e489180532169002e01f844b007e001c00580690c06203c01c914b0226015a01cc047003a024406b824502c20362005c03f000e002c2e7860d00b61834003860307aa173c00e841d024e048c01f8453101e00e403080d5042e01b40e4802e807300fc0038603101e46d41a7400b807e1144005807f1bca3d4c7ac8f61007204342d982bb0afa3d5403d807280ff001c3019179001600fc228806317ba0114170880f0c2610fc06a847100e601fc16d81bf025a378479b8f31007216cc2be407f803a424445c8331083a0a24017406380c606bc5434063876a0ecc54b40618c060074892841d0cfa0734083405b803a1074301914b084a041c33e4037815600dc8da40578c06203c023854307aa007433e815d03a2060c09e8179073e1b0c30940438086067201fc03f091e00fc0058199000e0f5400e811d00ae180c099912280af00fc00380ef023e091c4df811d015e002c00e811900b638bc1d381df0c06184c361839f0662117c02b405b800e180c30986ef0d861b1401f912300160bbc7ac811901de047c1268247137e047412a80fd0332016c7a98439089a06b47af854100e603742ba80630e75016e2d9805a80af015c59e83b3076a297202bc00b057238b201fc03f000e0f54301860d00c2015c85a4061803a173c088841c807f002c01f82ef00c20594005803f05de38fc0478dd100fe031c714407f801600fc1778e3f0b6601840478dd1057621f43c986ff00fe318c719408f80c2002c01f82ef1c7e001c17984431c6216cc0478e290a3a2f0a047c00b00c2023c01f82ef1c7e110c71885b31c66184404f8c6310161e641fc409f852a01148988096811f018403fc48300e5) (ReplayFast.packedGroup 6 0xcac1d1402585520092006cc8d001900560ea83c2802707c46aa400da3e61462005c3d3083a0314091818c800f02cc16d82d903a2180c2a1400180ae001c0098097001a001c00583cf0c16183400985eb07c6005429280c102460004093865f135a475c1a64007800e015e8c9800a800f015c003800d0c1a002c8738217224a031a034c18f044a1d6a02bc00d0bd217ac003800b079e182c306801300360f8c8738215042e449400a8525058210742b1812302960d9c0724015800e0034306800b21ce085c89283e30bd6005403480b6808b03141b34007801601148f7824f001a001c009801b042e42d42e78215083a015c305860d012217b4505819513f9015e00690b50b9e09c400583e3079e0054305860d0c1e004c00d85dd0bd620948ba807d02961494400871512ba270c4d1883313810116003800b077a0b5a01cc0c522c1002e00980390192011400a800d0c1e004c2f5800b224a20fc1fa82bf04fe342c08d81f31199002e005800d008a032402b81f322e9015e005804505820a0400380c9008a004c00d816302ae059c01782d50785002e00680130c16011406480570016475a02bc00d008a17ac160827104fe001c00a800d0c1e004c1d2808300ae035c6ea89b51386071c4d140c9802600e40068013003601142f4841d0c1a0f5430580d881230f5430680e1024a17b203ec3d50c161834307816901f6471403e85d080cb149417f8362802b0034305860d0026006c003801500ca203c06d8111019203a404841118b96173c08940c982220322089c113029d04460038013001a01942f4860b101e036c1ea860d0036107406cc12301b1030600d804080cb00340038013002a0114032862281230f3c305860d0bda0c943438137005a159404886ac80cb183c22991c10c1617ac2f4919300ca149406080e988a61144305860d00360104033c3cf0002049c26f4015801a004c003806701d2044400a85ed223a0a94089c35d107d005600a91ee8223031c074c00700260034033860b0bd21144074845300360d1426b8001083903a600680130c16019c22885e9079e183400d80890839038e091811080cf004c01c800d0c16004c00380e3008a203c06d806681c7001c0068013008a182c40780db00ca17ac160827f01c6015c0418df705be05f2071c007001a004c3058045101e036c1ea85e90c1a006c16d841d071e0366093834c80cf019c02381b681970b6c50285cf13f9005610b86f30036179c3019125216a06540fd80150f7903260098038818f004c31140bd8a3619a4057c1270225020e0098a27063a2572034c013017a01a4287808280d3004c0574065919e01a403580650006111423940c181b60cfc00f90cf21a102f6009895d0622284a057c9c106222d62054c055078501ee10c8227036101166c9801380f60034003801307aa03bc5f391230c06183c87a811d023e067c12383c28027004c022407ba3e201ec009800d000e03bc305830b229e44741ae80e0813f00b41e1409182460d3203dcd79002747c4009808d00f614c2047c16709dd01ee0068013049a183c306917b049a02343e8807b026a44e43d9820d009a0ce2044c127025e1372036c5cd141d01561e884750145004e00984a90026034c05d800d0bd6030c2f480070f6a01b4292860d08a610fc094915107a2015420e807d88ea2462036c01301a61ed405d800d0bd6030c2f480070c1a1144229843f025245441e88055083a049c09784d680ab001c1d281fd061e245c48f8913112e1b94514403182be00ba009c531001a17ac06182bf1586022430784690062177c075801300aa05741b1832d092100c6006860f08d203042f580c3057e2b0c0368d0b006204fc02a406d82ba0034003814505ae0e3c05283630ac601544008525019100c668580551362027c29280b6801b04b4018800d07d600c40068045a3e235e2018c045025a00c40038451001a01f4034c0bb17b201a406d80a080d3011c0fb8bd901c500c60188507008a04b4006806900da464c5ec82d901960034041cb5b0622270a034c0310a0e04b400682c300d204aa018c031008a04b400680b705b22f6403ed1931b2501b6022813a8063011400d800d1b2600c48bc85af018500c6003800d025a01146c983cf00fa02f48c9829508860364041806d00d60244241803117a216f40ce4083800e003409680451b260f3c03e80bd088603642d9829518c6202c3cc9193058601a40488031080101f616c80a916aa01860a48bd8808b001c096804502aa030c08a9179008600348f18089010602ba022c07d245e0554096808d011e1bdc030807d011e1b140dc80450a06003405b858f157e01cc1614061801a054c030830f16b2143c5ad406192222e72022c08f000e031c09486c50372184437b86e100fa48bc0aa812d011a01d400683a510020bec05b858f1a762afc1b380e922a201140a980610fbe1cd2074c12d100201d40068007074a054c02a87df0e6a155c03040c780fa04b4044824710aa023c36286110372047c06385030a0222f42528490818f0034123811f01d60b6403e922f02aa04b40468801016d01f60aa80c3025a0224041800d000e01f408a91e3008645e4057c15d018d01f62838155018604b4046800d000e05ec2c7814505b202a489782d7157e03ac69d85df0a4a059403e86e10d8a)) (q (ReplayFast.packedGroup 6 0x1243a083bd13be01242f5811b007a0392024c2c10092000407e404980920b1c63281288093183c024813b822e001c000898280930004306860b000e260c024883f15d60c541608aac8093006c8f1867d239204ec00880488283254c4c6898b10ee25f2024c2c1009201dc4b6413f800e006c080882c827703b4062839906c904e611a895e8237141c08d8139058e038209cc5070bd6038203cc6f5091633b2036c06d083a158c03c413785560adc6f340bf8c0602fa08fd11d05a101be03784148077001c00d811f0262047c003801b0075047e08f8137011e046209bc11f0dea001c307911d07c642ac096c217054d037606e899081fb03f4556412b859e2b6a056c601000e46d424180ac82530004556411f915e038208ed12522ad03f6500837f1649035e0a18741077a035a070c0e100022ab409b80fd056e04da070c0010192193c070865b0dde1a4a01ec049007a318208bcdd511d504561de87408227173c5444101818a0d92018c173006103fe13b875a81fb0aac6f440fb873a0e7c16a822e81df159429f409d85ea0272076c3d3020103ae8228e9f03ce3c52074c48923c9031e063811f15ee0dcc4ff40e781d22c3a072c00101af29545588ab500862aa2069c5390a6e1152068cfd904a23a72067c007012d00de8978036805b1bbc016409f83de107204ec2e70139010604f804081971bac1a540918dd6024205fd2390ad102e611c88428167075c14d40a3883a027e003801a812b175c05140918a1a19c2047c00101cd023606b8970810f313c64a4085802e18f2041cdf9055a3d1a040c1ff0a4901e609785008077179c01d406b830e474c36c809080bb08dc3738a7080b705441a74013825e02fa006cb25161e0dc457c4007891e0034003808d0f66093489c80eb01da023c1064007838a001c8f8800110ae001c07291f10002004c00088c90229015e0008a00800f016c0038001091e015a02dc5eb0019015e377861309ea27a44534045810a028a021c3b104f1004e5338b27164633bc587400d80022ab4003c295001a001c02280430b9e2aec0094049807a378c1508f1e8027123c1388009049a10940094045800e21e201ec297055a0aac6f7400584be00143668084800f00340438081049a0a54021803d03361ef48a580ef000e081a01ec2950086490c130800d010e020401e8185008a01248a580ef03e202cc04a82da8093123c01e804304c20a540068039030a09340408087248601241038175028202e2024c29522ba199413080eb0909011614a8043001a09340408087248600f40c281b504c200e409c8491005e081c09a848f137d00f614a804301062774006824d0102015c01e91f100020a4406e80490bae06a40028128807b0a54021808324860034043803d0bce066c55d804480af29240394049852a490c006808701020a2c022d14b000e07c2021d1f1224600046b3403d8dde32ca006c00101ce016c065800d007a123c08e87d10952039414a8573122a0f4c30685ed223a03141b5812502fe03fc6ac86ac807b003401e85cf052a016c2f6403d891e032c14a899f018a47cc01e80470a3100f60658295133e03142348368801b123c02d80e5001a27740009179023a2c945938b23161e0b940698a66801b123c14a8aed008a0034023864b191a01ac2ed400d852a032c02d89dd00862bb48bc8001013e011400691f301fa11a44df8057191a0a1c2ec804905b227dc2bf83a1007a05846ac8432807b0a541d3803c80af0a545768045019e176a006d1f3001a011c23489bf06d20a1c16c807900ad01168bc82950086277406591f3008a01748ae8c8d2296011c16d89bf1fa5017602d80e5013e032c613852500ba2ada022c29523e645e404f8aed01960034023846906d245748a582db071e011204fc29506e9016e14a80cb01a2179c90d865d0dde183c30580fb023a1f4406983df013e016c00540fb8dde19741e9860b0c1e179c8f9899f09ee01f409182db1846452c147864b10e1034624780d081e7073c07d40d181a21bbc30985ff019619743e883df01e5034637786130bfe032c32e8295133e03ca065c0cb000247c458740cb891e0a541eb80cb022e0004068922f0efe1bd4283870513ae17741898ad315e2297c572823711ad034614a80cb022e000408f8113025604b48918129223a149414a9123214627dc8a58aed242247cc64682db01a2012c250846918ee10d2096c31307ae0a5409641379bf60ab47a5412d95a62bc41728a5e8257032c08dc0010191044e06581170002044c08d40cb891e0a5406591230255032e37782610e0a452c301914500fa032a095c0011abd04a614a911d1b3d047e1bc836d13f5046e0008a07166a2bf40e3827104e6448c577411787ae0a541ba8115891e01e2089cd6f166d04460ad816d005d03ee1c281cd0d5903a659383b714cd03960008507245e032201ec0c923e6413473e8f5d04de00f43a882d90e3e49bc7e740e1940236ac59140058a0e001206ec96316320db457f409587a2025206bc0d716320de450440d786f60dfc4ff40158a660052064c8f31649031e55589eb06de2a9a012c5b10049016e306860f2246173c02d40c181ba090454b85491795025604a81d50291017e110805e816f37f481382b51e9902460a58a0f0839020e301895a80fb148401640578786) (ReplayFast.packedGroup 6 0xe2c5338e6903d23b92016c005089a17a430589cb0c1a001c00d802d0a4a163410a8104808f0014265807b008e13241a640478c16183402e4045800a132c305860d0992000c21c8041069a017c09140238002182c30680070036008c023804d0bce00e4022404d808e008c80c804d2326033c70582b702510136000811f0119011e0118db10c16183400280071396011c026805900bb048c020405993622874032404d84fe03f2023c5e90c16272c306800523260f8c019c525005b26c401f90ce804700cc80c80011b620014283860b0c1a001c01689cb0bd2008c1c583e321ce05042928215022a011c16b804d11c2043a023c9f5238a027c039814a804700b42f4860b139600cc80c80011b6218340028007211e008c023805900ba05e403f80f9013e449407080d480bb0c1c92a80d501d5016600080231b6202d418b8af7009a3eec1aa82f51fda3f6c09180ea808f001c000860b1396183484780230bd2011c16b80b51fb60bd47dd804d82f20a4c52180f8808f182c4fa817900fe03e433e9124805b4064000860b000a001c00d8047232603744ca8687005a0132023c001000e011606780771c1500ce80c8001008a011c0198143018d00ce0238045203200043058007232603744ca8033009b044c4fa40479b62183402290190002182c003801b139617a40a1841d0716049c091816306990116003801b018a4064000860d008a001c00d85cf0bce17a443f80bf011901166d8860d049600043058005000e006c20e8039025e049c091810106ce433c10e821500e20624292816f0cd617ac3c2802f101e054200ec44b098e00740b891b5238201340538099224a03f200ec1710896131c8da80ad009a057c07084b50166029c521809917b2132c2638049003a0b2402085eb0102011200ec049023a030400e80b702550116892830901ce0a4a01bca7302ad00ce122852302c606d48f680070036033200ed0891c163dfc0d99054803300740ea8106800b01e4023801902be183c306860b000e006c020812f000a011403484fc800b182c306815f0032011c2f485eb052a183c003806f08da00cc22680010036001400881208067011c30780190bd2182c037846d0c1a057c0208127024604bc2f58295000e00cc02c84d708a2000c000871500220342019c0190082182c023860d000e006c2f4860f00de057c0938123025e17ac01b847515c60b6c33e82bf013600ca01bc0190082182c023860d0c1e17a4037846d02be049c091812f0bd600dc04d80ab08aa000c019c03300b30644400403388da017474e906720e6382483f8feb210a00cc02c405d800e055201bc0470032182c306815f0082049c091800700360b6402e834d006e036c02680f680bb183c00c85e90c1601bc236860d02be0104093812f000e115400182c10502006c01884da808f00640af860b0c1a001c00d85e9083a04bc093843901f50066003803b012e05ac30780070076025c00c815f014a1a6c36681610c1a182c00d8089014613dc02385cf0b9a01ac16891931326034c26c85450abe0172023c085012e011c8ef809301e60914081405d80020172052c60d000e006c05281250a4217b2089c7bd0236044a0b0c007064600ea0afc3d5079e01b600380fc80d31734037806900d903ee21e84d681cf17a416440e18356001c07040b581ce03ea030c0b500c1057637486e5167103460688f7c82b734445034093800e024a01bc301006d01760318a67164e0174587415580020042010c1551401006600c8021012504e610f813882ab055459241579662152c59b415595f217dc587403594522c82012c035004904fe66c8ca4816f04fc05b413b828a1412072c0e502762a5c1d78a8481cb03945934153a4420b6a09cc225028e021a09bc233027103ee00088ba81ef0c2c07b80fb13e9043e5798a5f15ce010c57740d381a612b201cc039017d020e09b8082821b08ec0874095851a174c87b809481f3043407c4039807e00e209fc13f1c1a0acc6f540eb84c61072002c005019102f636280bc80fb1bbc03e40678dee019a01fc265007d00ae01580ea821b04340858dda828b1b140a241519efe422c74f862521010416062828480bf08ac36e875a8027168c02f801280570414015414f8032327a0a4c08708e504f60178087027904160f581ed1c3d03e674f81051c15016602c857881eb0b34859408781ea03e2022c6c50d9a1b54022405b869e137c043805a828b1b3436a86d9008904fe15882bd1f1d04ee1d683b9172104d60fa8ad0825b001c00d84f51391046e00f82da81fb000444540e795d20dc457240bf818a457a024c2c10092464c00380e702ae059c05f899481cf0b040249193000e083415340d5824e0cda066c0d5019a0602070c1a7026a46d2024c049058e0382031c06301cd0386024838902510126160804881af2be41d38b2511aa2c3a024c04901c2035c02483e30c16183c41683d30dea001c00d813f01da0314091832b0d5a0da42aa82fe81c30f8c30586f5000e006c03e80fc81af183c09d860f00920f8c37a800708a604b42c6404981c20b1c00080490236001c06b82a7044a0f240638c651559035e1638001028a035c15b829f057237d20a2c2c70002319406b40e594ce0ec458240e18092039430585eb000e006c0708687005a03f64fa899481cb))) (q (q (ReplayFast.packedGroup 6 0x3c6ef89df022a04b423b80291305003e0a18001022a299c1f186f7001e11dc0008983004a2c8a008ca67164e2c8c00b8b0e800b001c00d8004801704a400581150029002e000800b14ce050c00a400b800e004c00a800b04ae122c229917c8017007c00a9193000201dc4c180012326002c06481db01760c5400e80111646002c0008021041e037c595837f22750086119800b0002043439187f502ba161200fc0152326015a009c0150002464c50080070042007c00a808f03c600b40ed8013062a00760008483238a043a009c01500161774000919300ee004c4c6898b003a0dfc374897d106e261c88e89b0803f00040038021005a007c4bf898b0086263a00fc021005e0dfc0168315002a464c06786f703b6002c04780011baa00f4873803b04e208540398525003e028c0878287005500be00a86f7001600044c68b0b166a2cac18a847915e2439c10b912505960e3459c402d802a141c0dd80150002464c00580c880430f8c00ac0070029002e14a862b019e21e401782950c56033c37980310036023c8738217005a179c850800b00fa008401e402d811e00bc14a848323921bcc074802d0f2900c601782950c56033c0788253155d00be003802f052a18ac067800107c60044041402f852a18ac067860f10f100b62e7803e805728045928af919ae2c8a014cb2314ce00965829185164d00764a9850f047e007401287f3131e269c2a280b90a8e299c4c481cf04910096329837702ee1ba428787330ee2208c8ff8361199a1d7403a82710bba0b1c4b7401d9302263c1bb850f19de299c0b880251312151c5fb9119074a1fcc3b88823003900961bb850f19de299c0e78559004a14fc40180290926261c0999118804b194c1bb81770dd2143c11f86ab12fe0eac351873511aa2dec0e387890e6600940d140298a1e33bc5338559039e14fc4018493130e024490b86b3110e1f52013c00700210026003800913822e6c18e8b228013001c004854d164e271418e8b9e801f030c007402394ce08dc11a89808043057c04a401f82be052a00ec9b3242a032a00cc2830585005e2a6814c802b00043028aac800b00140984013847204da007c0030c2500260008a668007002422980028013001400184c70006001422685eb0012013c15f808b001e26c400983cf070200041c5813e801f156c29240098082000c21e860b0c1e1834003801b00121d6c02f821f044a038c04340098006156c0208003089a182c307860d052a001c00780510026002489780a10002004465d809d1a1d004e306860b01b20102007c5570abe05540008a67001e0e9400c80e4801f2c9c590869f22b22c8a001c0050bd6182c307860d000e006c0108003002e007c0138041027a443400784cb08a210e400980150002004453380370045005600f80170396165c3d391550432052c292400f800e006c002860d0c1617a42f580210006007c00b80270c1e04f40208295002a04bc059802901ea003c00e4029998a02ac22a401d80521154058806100910056003801b0c1e009c00f80170c1604f41c08001000e183c008916f1975003e14980390065000e0208003004217ac2f4800f0c16183c3068005000e006c015801d02d6005422a85250866158c025402b8c9a182c3068067015e137c1e983d1225e128c1e1805a802b001c00d816b005600c2007c0070036001420184cb004217ac30780150a4a00b40c5800f0736055200ac60f008a011a001c5e90c1618340208171005e114421c8209002a01348aa8003026901362f480410c1a182c0108171005e10e400a800702aa00b63078001005900ae1cd8524802b182c307860d000a001c00d846d00be1d6c03784f90826049c10f82170222248426f400f800e006c2f4841d0c161834002800f0176114400a91b50142036200ac4510176001c00d841d00520444050400f801e001c00d85e9083a182c307860d02220054251813b083200ac017c5a9015d00ae20184392456165a00ac00f000e006c08885e9083a00842f5860b0c1a0014292824522aa165c1108403015d003e003801b0bd2107401085eb000a003c00a84a3096a12ac2588525005e022c0274015800e006c2f4841d004217ac305860d000a00ac292908f02b2013436c86610c6202f4201802f002a051a026c60d211e17a43058007003602a2015c007003617a420e860b0c1e18342b1813b00aa1064018802b078610e407f402b80ce0f0a007c02b0c1a001c00d860b0bd21594076841d004217ac00284a721ca012c0a9800f043e08840a28403224a02bc08492550a4900ae003801b0bd2107432685e9004217ac306800700361074305860f000a013426584b1080610e40008a670056004402f875b024604e2026c0070036107421a804d0a4a128c01884de809b056428d80af08361202010c5eb0c1e18342c680590042001410982312382092c30585dd00821984083804c80430e9402c800700360314010402988a2007405740218c1e18348e08029000a141c2f5800100410166307860d0b1a0854003801b020a001430585e900aa08c48e0824b0bd61774026c5070002035a025c565070a4392016c5e90c16272c3068005000e006c2268451004600b40268141096201640a7804b231205240014059800e006c08b815b0716439c0a1821301de29ca026c3e30496) (ReplayFast.packedGroup 2 0x3c0368603000200140068b0f16462c9c58289f5100e0a0c59087e101450036007806d000211dc0084005801e01b40008005001a00468e28026801b000c007806d142233ac0008008800b000c007806d19d6000423b8005001300340084005801e00040028b0f16462c9c0048b050a0e0bf2007c0010006)) (q (ReplayFast.packedGroup 1 0x3c036800319d600145938b0f0dce299c03180231306006c00685a300a6002423b80270216454c01a4005800a003c03688b9001b000c00c80a2800b) (ReplayFast.packedGroup 0 0x1c005800f00da180c00181190002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28843 : (runProg 6 (evenMask 217) (s28843,get4 s28843 0) p28843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  intro h24 h36 h82 h88 h90 h92 h100 h102 h106 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u120 (R u118 (R u102 Z2782 102) 118) 120)
  have u114 := (R u120 (R u118 (R u102 Z2791 102) 118) 120)
  have u126 := (R u120 (R u118 (R u102 Z2793 102) 118) 120)
  have u86 := (R u120 (R u118 (R u102 Z2795 102) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R Z7653 u92 92),(R u1 Z3 1)⟩,⟨Z718,(R (R (R Z4942 u36 36) u86 86) u100 100),Z718,Z718⟩,⟨(R (R Z1737 u38 38) u42 42),Z5958,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6829,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z172,Z4104,Z7819,Z172⟩,⟨Z949,Z5116,Z949,Z949⟩,⟨(R u102 Z2058 102),Z6140,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3092,Z6989,Z3092,Z3092⟩⟩,⟨⟨(R u24 Z356 24),Z4470,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1167,(R (R Z5351 u86 86) u126 126),Z1167,Z1167⟩,⟨Z2238,Z6292,Z2238,Z2238⟩,⟨Z3323,Z7139,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z539 79),(R Z4788 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1415 u26 26),(R (R Z5612 u36 36) u100 100),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2477,Z6566,Z2477,Z2477⟩,⟨Z3603,(R Z7277 u82 82),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R Z7678 u92 92),(R u65 Z25 65)⟩,⟨(R u79 Z749 79),Z4987,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,Z6002,Z1885,Z1885⟩,⟨(R u49 Z2929 49),Z6895,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4176,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z976 24),Z5179,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u106 Z2110 106),(R Z6182 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3128 63),Z7021,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4551 u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R u24 Z1207 24) u56 56),(R (R (R Z5377 u36 36) u86 86) u100 100),(R (R u24 Z1207 24) u56 56),(R (R u24 Z1207 24) u56 56)⟩,⟨(R u106 Z2281 106),Z6410,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3380,(R Z7177 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z585,Z4827,Z585,Z585⟩,⟨Z1497,Z5728,Z1497,Z1497⟩,⟨(R u49 Z2524 49),Z6620,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3647,Z7343,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,Z7709,(R u1 Z43 1)⟩,⟨(R u15 Z767 15),Z5042,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1961 102),Z6040,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2986 u42 42),(R Z6916 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4266 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5218,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2172 106),(R Z6210 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3247 63),(R Z7048 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4688,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1321 90),Z5441,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2345,(R Z6458 u92 92),Z2345,Z2345⟩,⟨Z3463,(R (R Z7228 u82 82) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4864 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1538 90),(R (R Z5775 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2596 49),Z6670,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3696,Z7391,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4034,Z7771,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5075 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1984,Z6092,Z1984,Z1984⟩,⟨(R u127 Z3057 127),Z6966,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4326,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1078 24),Z5299,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u106 Z2188 106),Z6250,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3264,(R Z7109 u92 92),Z3264,Z3264⟩⟩,⟨⟨Z496,Z4749,Z496,Z496⟩,⟨Z1366,Z5486,Z1366,Z1366⟩,⟨Z2401,Z6504,Z2401,Z2401⟩,⟨Z3536,(R Z7245 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z680,(R (R Z4911 u36 36) u100 100),Z680,Z680⟩,⟨(R Z1656 u88 88),(R Z5859 u126 126),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2669 u56 56),(R Z6749 u82 82),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3737,(R Z7567 u92 92),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3797,(R Z7659 u92 92),(R u1 Z7 1)⟩,⟨Z722,(R Z4950 u86 86),Z722,Z722⟩,⟨(R Z1787 u36 36),Z5968,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2852 127),Z6864,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z179,(R Z4120 u126 126),Z7827,Z179⟩,⟨Z962,Z5143,Z962,Z962⟩,⟨(R u120 Z2066 120),Z6144,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3109,Z7002,Z3109,Z3109⟩⟩,⟨⟨(R u24 Z367 24),Z4508,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R Z1179 u88 88),(R Z5359 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2248,Z6312,Z2248,Z2248⟩,⟨Z3327,Z7146,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z550 79),(R Z4794 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,Z5648,Z1452,Z1452⟩,⟨Z2502,Z6574,Z2502,Z2502⟩,⟨Z3616,(R Z7283 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R Z7684 u92 92),(R u65 Z29 65)⟩,⟨(R u79 Z753 79),Z5007,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),Z6012,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),(R Z6901 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4192 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z980,(R Z5196 u86 86),Z980,Z980⟩,⟨(R u106 Z2116 106),(R Z6190 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3163 127),Z7027,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4565 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1260 u26 26),(R Z5393 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,Z6420,Z2300,Z2300⟩,⟨Z3415,(R Z7185 u82 82),Z3415,Z3415⟩⟩,⟨⟨Z600,(R Z4837 u126 126),Z600,Z600⟩,⟨Z1503,Z5743,Z1503,Z1503⟩,⟨(R u113 Z2537 113),Z6633,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3663,Z7348,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3980,Z7718,(R u65 Z63 65)⟩,⟨(R u79 Z787 79),Z5047,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1965 102),(R Z6056 u92 92),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u106 Z2994 106),Z6924,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z275,(R (R (R Z4274 u36 36) u86 86) u100 100),Z275,Z275⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5245,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2176 106),(R Z6218 u82 82),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3251 127),Z7061,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z459,(R Z4708 u126 126),Z459,Z459⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5450,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2352,(R Z6466 u92 92),Z2352,Z2352⟩,⟨Z3488,(R (R Z7232 u82 82) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z645 79),Z4879,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5781 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z6688,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3703,Z7435,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,Z7781,(R u65 Z117 65)⟩,⟨(R Z886 u26 26),(R Z5080 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2002,Z6106,Z2002,Z2002⟩,⟨Z3068,(R Z6975 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z320 15),Z4352,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1084,(R Z5316 u86 86),Z1084,Z1084⟩,⟨Z2193,Z6260,Z2193,Z2193⟩,⟨(R u63 Z3270 63),(R Z7113 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4758 u36 36) u100 100),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1392 u92 92),Z5499,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6536,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3559,(R Z7259 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z689,(R Z4920 u126 126),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5886 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2680 120),(R Z6759 u82 82),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3746,Z7606,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R Z7663 u92 92),(R u1 Z15 1)⟩,⟨(R u15 Z741 15),Z4955,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R Z5982 u92 92),Z1808,Z1808⟩,⟨(R u120 (R u118 Z2899 118) 120),Z6885,(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨(R Z189 u100 100),Z4132,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z967,(R (R Z5152 u36 36) u100 100),Z967,Z967⟩,⟨(R u120 Z2076 120),Z6156,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3119 u92 92),Z7008,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z380,Z4531,Z380,Z380⟩,⟨(R u24 Z1185 24),(R Z5365 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6330,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3352,Z7152,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z557 79),Z4800,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,(R (R (R Z5671 u36 36) u100 100) u126 126),Z1479,Z1479⟩,⟨(R u49 Z2509 49),Z6590,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3632,(R Z7289 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z7694,Z35⟩,⟨Z758,(R (R Z5013 u36 36) u100 100),Z758,Z758⟩,⟨(R u102 Z1906 102),Z6020,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2953 113),(R Z6907 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4214 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z984,(R Z5204 u86 86),Z984,Z984⟩,⟨(R u106 Z2164 106),(R Z6197 u82 82),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3189,(R Z7038 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4576 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1267 90),(R Z5408 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2313,Z6430,Z2313,Z2313⟩,⟨Z3432,(R Z7193 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R Z612 u92 92),Z4847,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1510,(R Z5749 u126 126),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6638,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3670,Z7357,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z3992,Z7743,Z88⟩,⟨(R u79 Z791 79),(R Z5053 u126 126),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6068,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u63 Z3024 63),(R Z6934 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4292 u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1046,Z5266,Z1046,Z1046⟩,⟨(R u106 Z2180 106),(R Z6230 u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3255 127),Z7074,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4733,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5460,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6480 u92 92),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3495,(R (R Z7237 u82 82) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z656 79),(R Z4897 u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5824,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6714 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3719,Z7440,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4072,Z7797,(R u65 Z128 65)⟩,⟨Z917,(R Z5086 u86 86),Z917,Z917⟩,⟨Z2027,(R Z6124 u92 92),Z2027,Z2027⟩,⟨Z3082,(R Z6981 u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z335 79),Z4426,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1093,(R Z5325 u86 86),Z1093,Z1093⟩,⟨Z2204,Z6268,Z2204,Z2204⟩,⟨(R u127 Z3296 127),Z7120,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4769,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1401,Z5587,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6544,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3575,(R Z7265 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z695,(R (R Z4927 u36 36) u100 100),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5915,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),Z6768,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3759,(R Z7633 u92 92),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R Z7669 u92 92),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),Z4964,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1814 u100 100),Z5994,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2917 49),Z6890,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z193 u100 100),(R (R Z4152 u36 36) u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z972,Z5166,Z972,Z972⟩,⟨(R Z2104 u42 42),(R Z6170 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3123 u92 92),Z7015,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R Z400 u88 88),Z4540,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u24 Z1193 24),(R Z5371 u86 86),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u106 Z2271 106),Z6340,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3372,Z7159,Z3372,Z3372⟩⟩,⟨⟨Z578,Z4809,Z578,Z578⟩,⟨Z1491,(R (R Z5712 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6609,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3639,(R Z7335 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7701,(R u1 Z39 1)⟩,⟨(R u15 Z762 15),(R (R Z5019 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6032,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z2961,(R Z6911 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z244,(R Z4254 u86 86),Z244,Z244⟩,⟨(R u24 Z988 24),Z5210,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u106 Z2168 106),(R Z6204 u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3200,(R Z7044 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z440 65),Z4636,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1277,(R (R Z5417 u86 86) u126 126),Z1277,Z1277⟩,⟨Z2338,Z6448,Z2338,Z2338⟩,⟨Z3452,(R (R Z7215 u82 82) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R Z616 u92 92),Z4857,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1520,(R (R Z5764 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2550 49),Z6652,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3688,Z7378,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4004,Z7759,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5062,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,Z6080,Z1978,Z1978⟩,⟨(R u127 Z3049 127),Z6939,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,(R (R Z4310 u86 86) u126 126),Z300,Z300⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5272 u36 36) u100 100),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u106 Z2184 106),Z6242,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u127 Z3259 127),Z7100,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4739,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1349,(R (R Z5469 u36 36) u100 100),Z1349,Z1349⟩,⟨(R u106 Z2381 106),Z6494,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3505,(R Z7241 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z660 79),(R Z4905 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u24 Z1617 24),Z5833,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2636 113),Z6726,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3726,Z7469,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4081 u36 36) u100 100),Z7807,(R Z163 u36 36)⟩,⟨Z939,(R (R Z5092 u36 36) u100 100),Z939,Z939⟩,⟨Z2039,Z6132,Z2039,Z2039⟩,⟨Z3086,Z6985,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),Z4452,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1136 24),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2217,Z6276,Z2217,Z2217⟩,⟨(R u127 Z3300 127),Z7124,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4779,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1411,Z5604,Z1411,Z1411⟩,⟨Z2467,Z6554,Z2467,Z2467⟩,⟨Z3582,(R Z7271 u82 82),Z3582,Z3582⟩⟩,⟨⟨Z708,(R Z4937 u86 86),Z708,Z708⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5938,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2820 63),(R Z6822 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3763,(R Z7647 u92 92),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R Z7654 u92 92),(R u1 Z4 1)⟩,⟨Z719,(R Z4944 u86 86),Z719,Z719⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5960,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6830,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z173,Z4108,Z7822,Z173⟩,⟨Z950,Z5125,Z950,Z950⟩,⟨(R u120 (R u102 Z2059 102) 120),Z6141,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨Z3094,Z6991,Z3094,Z3094⟩⟩,⟨⟨Z364,(R (R Z4476 u36 36) u100 100),Z364,Z364⟩,⟨Z1168,(R Z5352 u86 86),Z1168,Z1168⟩,⟨Z2240,Z6298,Z2240,Z2240⟩,⟨Z3324,Z7141,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1416 u26 26),(R (R Z5613 u36 36) u100 100),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2478,Z6568,Z2478,Z2478⟩,⟨Z3613,(R Z7278 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R Z7679 u92 92),(R u65 Z26 65)⟩,⟨(R u79 Z750 79),Z4989,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,Z6006,Z1886,Z1886⟩,⟨(R u49 Z2930 49),Z6896,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4184,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z977 24),(R Z5182 u126 126),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u106 Z2112 106),(R Z6184 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3136 63),Z7022,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4552 u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1235,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1235,Z1235⟩,⟨(R u106 Z2284 106),Z6412,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3395,(R Z7180 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z588,(R (R Z4828 u36 36) u100 100),Z588,Z588⟩,⟨Z1499,(R Z5731 u126 126),Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6628,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3649,Z7345,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,Z7713,(R u1 Z44 1)⟩,⟨(R u15 Z768 15),Z5043,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z6042,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6917,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4268 u86 86),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z5221 u126 126),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2173 106),(R Z6212 u82 82),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u127 Z3248 127),(R Z7049 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4692 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1324 90),(R Z5442 u126 126),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2347,(R Z6460 u92 92),Z2347,Z2347⟩,⟨Z3464,(R (R Z7229 u82 82) u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4866 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5777 u36 36) u100 100),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2597 49),Z6672,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3697,(R Z7423 u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z113,Z4036,Z7775,Z113⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5076 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,Z6098,Z1989,Z1989⟩,⟨(R u127 Z3061 127),(R Z6971 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4328,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1079 24),Z5308,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2189,Z6252,Z2189,Z2189⟩,⟨(R u63 Z3265 63),(R Z7110 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4750 u126 126),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1388 u92 92),(R Z5487 u126 126),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6512,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3551,(R Z7252 u82 82),Z3551,Z3551⟩⟩,⟨⟨Z682,Z4916,Z682,Z682⟩,⟨(R (R Z1657 u88 88) u92 92),Z5864,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6752 u82 82) u92 92),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3739,Z7583,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R Z7660 u92 92),(R u1 Z8 1)⟩,⟨Z723,(R (R Z4951 u86 86) u126 126),Z723,Z723⟩,⟨(R Z1788 u36 36),Z5970,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 (R u118 Z2886 118) 120),Z6865,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨Z181,(R Z4126 u86 86),Z7829,Z181⟩,⟨Z964,Z5144,Z964,Z964⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6148,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z3111,Z7003,Z3111,Z3111⟩⟩,⟨⟨(R u24 Z369 24),(R Z4512 u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1180 u88 88),(R Z5361 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2249,Z6314,Z2249,Z2249⟩,⟨Z3328,Z7147,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z551 79),(R Z4795 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R (R Z5653 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2503,Z6580,Z2503,Z2503⟩,⟨Z3618,(R Z7284 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7688,(R u65 Z30 65)⟩,⟨(R u79 Z754 79),Z5008,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),Z6014,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),(R Z6902 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4196,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z981 24),(R Z5197 u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u106 Z2119 106),(R Z6192 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3166 127),Z7030,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4568 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1262 90),(R Z5395 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2302,Z6424,Z2302,Z2302⟩,⟨Z3417,(R (R Z7190 u82 82) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z604,Z4838,Z604,Z604⟩,⟨Z1504,Z5745,Z1504,Z1504⟩,⟨(R u113 Z2538 113),Z6634,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3665,Z7349,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,Z7723,(R u65 Z65 65)⟩,⟨(R u79 Z788 79),Z5049,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u118 (R u102 Z1966 102) 118),Z6062,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u90 Z2995 90),Z6927,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u102 Z277 102),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1023,(R (R Z5258 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u106 Z2177 106),(R Z6220 u82 82),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z3252 127),Z7063,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4716,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5452,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2358,(R Z6472 u92 92),Z2358,Z2358⟩,⟨Z3489,(R (R Z7233 u82 82) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z646 79),(R Z4882 u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5782 u36 36) u100 100) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z6692,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3704,Z7436,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4058 u86 86),Z7782,(R u65 Z118 65)⟩,⟨Z887,(R Z5082 u86 86),Z887,Z887⟩,⟨Z2003,Z6108,Z2003,Z2003⟩,⟨Z3071,(R Z6976 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z328 79),Z4354,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1087 24),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2197,Z6262,Z2197,Z2197⟩,⟨(R u63 Z3271 63),(R Z7114 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4764,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1393,Z5504,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6538,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3560,(R Z7260 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z690,(R Z4921 u86 86),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5890,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2691 120),(R Z6760 u82 82),(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3749,Z7613,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7666 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z742 79),(R (R Z4956 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,(R Z5984 u92 92),Z1809,Z1809⟩,⟨(R u120 (R Z2910 u88 88) 120),Z6886,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨(R Z190 u100 100),Z4140,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z969,(R (R Z5153 u36 36) u100 100),Z969,Z969⟩,⟨Z2083,Z6160,Z2083,Z2083⟩,⟨(R Z3120 u92 92),Z7009,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z390,Z4534,Z390,Z390⟩,⟨(R u24 Z1187 24),(R Z5367 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6332,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3355,Z7153,Z3355,Z3355⟩⟩,⟨⟨Z565,Z4801,Z565,Z565⟩,⟨Z1481,Z5683,Z1481,Z1481⟩,⟨(R u49 Z2510 49),Z6592,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3633,(R Z7295 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z7697,(R u1 Z36 1)⟩,⟨(R u15 Z759 15),(R (R Z5015 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1923 u117 117),Z6026,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u113 Z2955 113),(R Z6908 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4216 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z985,(R Z5206 u86 86),Z985,Z985⟩,⟨(R u106 Z2165 106),(R Z6198 u82 82),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3196,(R Z7040 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4584 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1268 90),(R (R Z5411 u86 86) u126 126),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2317,Z6432,Z2317,Z2317⟩,⟨Z3434,(R Z7195 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z613,(R Z4848 u126 126),Z613,Z613⟩,⟨Z1514,(R Z5752 u126 126),Z1514,Z1514⟩,⟨(R u49 Z2544 49),Z6640,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3680,Z7372,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4000,Z7749,(R u1 Z89 1)⟩,⟨(R u79 Z792 79),(R Z5056 u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6070,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u63 Z3025 63),Z6935,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4296 u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1048,(R Z5267 u126 126),Z1048,Z1048⟩,⟨(R u106 Z2181 106),(R Z6232 u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3256 127),Z7075,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4735 u86 86),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1341,Z5462,Z1341,Z1341⟩,⟨(R u106 Z2375 106),(R Z6484 u92 92),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3496,(R Z7238 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z657 79),Z4899,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5826,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6716,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3722,Z7441,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,Z7798,(R u65 Z130 65)⟩,⟨Z922,(R (R Z5087 u86 86) u126 126),Z922,Z922⟩,⟨Z2028,Z6125,Z2028,Z2028⟩,⟨Z3083,Z6982,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z340 79),Z4428,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1129,(R (R Z5326 u86 86) u126 126),Z1129,Z1129⟩,⟨Z2210,Z6270,Z2210,Z2210⟩,⟨(R u127 Z3297 127),Z7121,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4773,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1402,Z5596,Z1402,Z1402⟩,⟨Z2454,Z6548,Z2454,Z2454⟩,⟨Z3578,(R Z7266 u82 82),Z3578,Z3578⟩⟩,⟨⟨Z702,Z4932,Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5918,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6774,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3760,(R Z7635 u92 92),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R Z7672 u92 92),(R u65 Z22 65)⟩,⟨(R u79 Z746 79),(R Z4965 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1815 u100 100),Z5996,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2920 49),Z6892,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z194,Z4160,Z194,Z194⟩,⟨Z973,Z5167,Z973,Z973⟩,⟨(R Z2105 u42 42),(R Z6172 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3124,Z7016,Z3124,Z3124⟩⟩,⟨⟨Z401,Z4546,Z401,Z401⟩,⟨(R u24 Z1194 24),(R (R Z5372 u86 86) u126 126),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u106 Z2272 106),(R Z6402 u92 92),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3375,Z7162,Z3375,Z3375⟩⟩,⟨⟨Z579,Z4811,Z579,Z579⟩,⟨Z1494,(R (R Z5713 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u49 Z2515 49),Z6612,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3641,(R Z7336 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z7702,(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z5031,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1957 102),(R Z6034 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2965,(R Z6912 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z247,(R Z4256 u86 86),Z247,Z247⟩,⟨(R u24 Z989 24),Z5211,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u106 Z2169 106),(R Z6206 u82 82),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3201 u54 54),(R Z7045 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4648 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1280,Z5431,Z1280,Z1280⟩,⟨Z2342,(R Z6450 u92 92),Z2342,Z2342⟩,⟨Z3458,(R Z7218 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4860 u36 36) u100 100),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1526 u26 26),(R (R Z5766 u36 36) u100 100),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2551 49),Z6656,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3690,Z7379,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4010 u36 36) u100 100),Z7760,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5063 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1980,Z6084,Z1980,Z1980⟩,⟨(R u127 Z3050 127),Z6941,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4312 u86 86) u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1074 u86 86) u117 117),(R (R Z5273 u36 36) u100 100),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R u106 Z2185 106),Z6244,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u127 Z3260 127),Z7102,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4740,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1350,(R (R Z5471 u36 36) u100 100),Z1350,Z1350⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6496,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3506,(R Z7242 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z671,Z4906,Z671,Z671⟩,⟨Z1629,Z5853,Z1629,Z1629⟩,⟨Z2645,Z6727,Z2645,Z2645⟩,⟨Z3729,Z7470,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4084 u36 36) u100 100),Z7808,(R Z164 u36 36)⟩,⟨Z940,Z5094,Z940,Z940⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z6134,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨Z3087,Z6986,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z346 79),Z4462,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1142,(R Z5344 u86 86),Z1142,Z1142⟩,⟨Z2225,Z6278,Z2225,Z2225⟩,⟨Z3317,Z7133,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z524 15),(R Z4784 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1412,Z5606,Z1412,Z1412⟩,⟨Z2469,Z6556,Z2469,Z2469⟩,⟨Z3589,(R Z7272 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z711,(R Z4939 u86 86),Z711,Z711⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5942,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2821 63),(R Z6824 u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3764,(R Z7648 u92 92),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R Z7655 u92 92),(R u1 Z5 1)⟩,⟨Z720,(R Z4946 u86 86),Z720,Z720⟩,⟨Z1783,(R Z5962 u82 82),Z1783,Z1783⟩,⟨(R u127 Z2849 127),Z6836,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z175,Z4114,Z7823,Z175⟩,⟨Z952,(R (R Z5128 u36 36) u100 100),Z952,Z952⟩,⟨(R u102 Z2060 102),Z6142,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3096,Z6996,Z3096,Z3096⟩⟩,⟨⟨(R u24 Z365 24),Z4496,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1176 u88 88),(R (R (R Z5353 u36 36) u86 86) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2241,(R Z6302 u92 92),Z2241,Z2241⟩,⟨Z3325,Z7144,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z544 79),(R Z4791 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1418 u26 26),(R (R Z5615 u36 36) u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2479,Z6570,Z2479,Z2479⟩,⟨Z3614,(R Z7279 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R Z7681 u92 92),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R Z4990 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),Z6008,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),Z6897,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4188 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z978,(R Z5193 u86 86),Z978,Z978⟩,⟨(R u106 Z2113 106),(R (R Z6186 u82 82) u92 92),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3138 63),Z7023,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z406,(R (R Z4557 u36 36) u100 100),Z406,Z406⟩,⟨(R Z1257 u26 26),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2293 u100 100),Z6414,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3412,(R Z7181 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z590,Z4834,Z590,Z590⟩,⟨Z1500,Z5739,Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z6629,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3651,Z7346,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,Z7714,(R u1 Z45 1)⟩,⟨(R u79 Z785 79),Z5045,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1963 102),Z6050,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6920 u92 92),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4270 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5236,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u106 Z2174 106),(R Z6214 u82 82),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 Z3249 127),(R Z7052 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4696,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1333 90),Z5443,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2348,(R Z6461 u92 92),Z2348,Z2348⟩,⟨Z3465,(R (R Z7230 u82 82) u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4867 u36 36) u100 100) u126 126),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1553,(R (R (R Z5778 u36 36) u100 100) u126 126),Z1553,Z1553⟩,⟨(R u49 Z2598 49),Z6676,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3699,(R Z7429 u92 92),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4046 u126 126),Z7776,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5077 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1990,(R Z6102 u82 82),Z1990,Z1990⟩,⟨(R u127 Z3062 127),(R Z6973 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4330 u36 36) u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1081,(R Z5314 u86 86),Z1081,Z1081⟩,⟨Z2191,Z6254,Z2191,Z2191⟩,⟨(R u63 Z3267 63),(R Z7111 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4752 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1389 u92 92),Z5494,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6520,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3553,(R Z7257 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z686,Z4917,Z686,Z686⟩,⟨Z1659,Z5874,Z1659,Z1659⟩,⟨(R Z2671 u36 36),(R Z6753 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3741,Z7584,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R Z7661 u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z728 15),Z4953,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u36 36),Z5978,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u120 (R u118 Z2896 118) 120),Z6878,(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩⟩,⟨⟨Z184,(R Z4128 u86 86),Z7834,Z184⟩,⟨Z965,(R Z5147 u126 126),Z965,Z965⟩,⟨(R u102 Z2071 102),Z6150,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3114,Z7004,Z3114,Z3114⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4514 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1183 24),(R (R Z5362 u86 86) u126 126),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2252,Z6316,Z2252,Z2252⟩,⟨Z3345,Z7148,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z555 79),(R Z4797 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,Z5659,Z1471,Z1471⟩,⟨Z2504,Z6584,Z2504,Z2504⟩,⟨Z3619,(R Z7286 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z7690,(R u65 Z32 65)⟩,⟨(R u79 Z755 79),Z5010,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),Z6016,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2947 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4204,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z982 24),(R (R (R Z5198 u36 36) u86 86) u100 100),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2135,(R Z6194 u82 82),Z2135,Z2135⟩,⟨(R (R Z3175 u117 117) u126 126),Z7033,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4570 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1264 90),(R (R Z5396 u86 86) u126 126),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2303,Z6426,Z2303,Z2303⟩,⟨Z3418,(R Z7191 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z606,Z4841,Z606,Z606⟩,⟨Z1508,(R Z5746 u126 126),Z1508,Z1508⟩,⟨(R u113 Z2539 113),Z6635,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3666,Z7350,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3984,Z7724,(R u65 Z66 65)⟩,⟨(R u79 Z789 79),(R Z5050 u126 126),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6064,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6929,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4282 u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1025,Z5260,Z1025,Z1025⟩,⟨(R u106 Z2178 106),(R Z6222 u82 82),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3253 127),(R Z7070 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4720 u126 126),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z5454 u36 36) u100 100),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2364,(R Z6474 u92 92),Z2364,Z2364⟩,⟨Z3491,(R (R Z7234 u82 82) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z647 79),Z4890,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5784 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z6700,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3706,Z7437,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4060 u86 86),Z7786,(R u65 Z126 65)⟩,⟨(R Z888 u26 26),(R Z5083 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2024,Z6120,Z2024,Z2024⟩,⟨Z3073,(R Z6977 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z331 79),Z4356,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1088 24),(R Z5319 u86 86),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2198,Z6264,Z2198,Z2198⟩,⟨(R u63 Z3274 63),(R Z7117 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4766,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1399,(R Z5505 u126 126),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6540,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3561,(R Z7261 u82 82),Z3561,Z3561⟩⟩,⟨⟨Z691,Z4924,Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5891,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2697 u100 100) u114 114),(R Z6761 u82 82),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3756,Z7614,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R Z7667 u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4958,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1812 u100 100),Z5990,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2912,Z6888,Z2912,Z2912⟩⟩,⟨⟨(R Z191 u100 100),Z4144,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z970,(R (R Z5155 u36 36) u100 100),Z970,Z970⟩,⟨Z2095,Z6166,Z2095,Z2095⟩,⟨(R Z3121 u92 92),Z7010,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z392,Z4536,Z392,Z392⟩,⟨(R u24 Z1188 24),(R Z5368 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6336,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3357,Z7154,Z3357,Z3357⟩⟩,⟨⟨Z568,Z4802,Z568,Z568⟩,⟨Z1482,(R (R Z5709 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u49 Z2511 49),Z6600,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3635,Z7302,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,Z7698,(R u1 Z37 1)⟩,⟨(R u15 Z760 15),(R (R Z5016 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1951 102),Z6028,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2956 113),(R Z6909 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4224,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z986,(R (R Z5207 u86 86) u126 126),Z986,Z986⟩,⟨(R u106 Z2166 106),(R Z6200 u82 82),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3198 u54 54),(R (R Z7041 u82 82) u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4586 u36 36) u100 100) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1271 90),(R Z5413 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2318,Z6436,Z2318,Z2318⟩,⟨Z3437,(R Z7197 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4849 u36 36) u100 100),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1515,(R (R Z5762 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u49 Z2545 49),Z6642,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3684,Z7376,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4001,Z7750,(R u1 Z90 1)⟩,⟨(R u79 Z793 79),(R Z5057 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1972 102),Z6072,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u63 Z3037 63),Z6936,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4298 u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1063,(R (R Z5269 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u106 Z2182 106),Z6234,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3257 127),Z7077,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z486,Z4736,Z486,Z486⟩,⟨Z1343,(R Z5463 u126 126),Z1343,Z1343⟩,⟨(R u102 Z2376 102),(R Z6490 u92 92),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3498,(R Z7239 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z658 79),(R Z4900 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5828,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6719 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3724,Z7448,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z141,Z4078,Z7803,Z141⟩,⟨Z935,Z5089,Z935,Z935⟩,⟨Z2029,Z6128,Z2029,Z2029⟩,⟨Z3084,Z6983,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4432 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1130 24),(R Z5340 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2212,Z6272,Z2212,Z2212⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7122,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z512,(R (R Z4774 u36 36) u100 100),Z512,Z512⟩,⟨Z1403,(R (R Z5598 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2465,Z6550,Z2465,Z2465⟩,⟨Z3579,(R Z7267 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z703,Z4933,Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5922,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2724 u54 54),Z6776,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3761,(R Z7637 u92 92),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3849,(R Z7673 u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4980,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,Z5998,Z1817,Z1817⟩,⟨(R u49 Z2921 49),Z6893,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4168,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z974,Z5170,Z974,Z974⟩,⟨(R Z2107 u42 42),(R Z6174 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3126 63),Z7017,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4548,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u24 Z1196 24),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2278,(R Z6404 u92 92),Z2278,Z2278⟩,⟨Z3376,Z7169,Z3376,Z3376⟩⟩,⟨⟨Z580,(R Z4812 u126 126),Z580,Z580⟩,⟨Z1495,(R (R Z5715 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u49 Z2518 49),Z6616,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3642,(R Z7338 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,Z7706,(R u1 Z41 1)⟩,⟨(R u15 Z764 15),Z5032,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6036 u82 82),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨Z2966,(R Z6913 u82 82),Z2966,Z2966⟩⟩,⟨⟨Z261,(R Z4262 u86 86),Z261,Z261⟩,⟨Z990,(R (R Z5212 u36 36) u100 100),Z990,Z990⟩,⟨(R u106 Z2170 106),(R Z6207 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3203 u54 54),(R Z7046 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z446 65),Z4676,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1287,Z5432,Z1287,Z1287⟩,⟨Z2343,(R Z6454 u92 92),Z2343,Z2343⟩,⟨Z3460,(R Z7222 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z618,(R (R Z4862 u36 36) u100 100),Z618,Z618⟩,⟨(R u90 Z1527 90),(R (R (R Z5767 u36 36) u100 100) u126 126),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2594,Z6660,Z2594,Z2594⟩,⟨Z3691,Z7383,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4012 u36 36) u100 100),Z7762,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5072 u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1981,Z6088,Z1981,Z1981⟩,⟨(R u127 Z3051 127),Z6943,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4320,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1075 u117 117),(R (R Z5275 u36 36) u100 100),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u106 Z2186 106),(R Z6246 u92 92),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3261 127),Z7103,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4741 u36 36) u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1356,(R (R (R Z5472 u36 36) u100 100) u126 126),Z1356,Z1356⟩,⟨(R u102 Z2389 102),Z6497,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3517,(R Z7243 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z676,Z4908,Z676,Z676⟩,⟨(R (R Z1653 u88 88) u92 92),Z5855,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2647,(R Z6731 u82 82),Z2647,Z2647⟩,⟨Z3733,Z7474,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4098,Z7811,(R Z165 u36 36)⟩,⟨Z941,Z5098,Z941,Z941⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6136,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨Z3088,Z6987,Z3088,Z3088⟩⟩,⟨⟨Z353,Z4464,Z353,Z353⟩,⟨Z1148,(R Z5348 u86 86),Z1148,Z1148⟩,⟨Z2236,Z6280,Z2236,Z2236⟩,⟨Z3318,Z7137,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z525 15),(R Z4786 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1413,(R Z5607 u126 126),Z1413,Z1413⟩,⟨Z2470,Z6558,Z2470,Z2470⟩,⟨Z3591,(R Z7273 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z714,(R Z4940 u86 86),Z714,Z714⟩,⟨(R (R Z1735 u36 36) u38 38),Z5950,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R Z6825 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3765,(R Z7649 u92 92),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3794,(R Z7656 u92 92),(R u1 Z6 1)⟩,⟨Z721,(R Z4948 u86 86),Z721,Z721⟩,⟨(R Z1786 u36 36),(R Z5964 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2850 127),Z6843,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z178,Z4116,Z7826,Z178⟩,⟨Z961,(R (R Z5138 u36 36) u100 100),Z961,Z961⟩,⟨Z2065,Z6143,Z2065,Z2065⟩,⟨Z3105,Z7001,Z3105,Z3105⟩⟩,⟨⟨Z366,Z4500,Z366,Z366⟩,⟨(R Z1177 u88 88),(R Z5357 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2242,Z6310,Z2242,Z2242⟩,⟨Z3326,Z7145,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z545 79),(R Z4793 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1447,Z5645,Z1447,Z1447⟩,⟨Z2501,Z6572,Z2501,Z2501⟩,⟨Z3615,(R Z7282 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7682 u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z752 79),(R (R Z5002 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),Z6010,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),Z6900,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4190 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z979,(R Z5195 u86 86),Z979,Z979⟩,⟨(R u106 Z2115 106),(R (R Z6188 u82 82) u92 92),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3162 127),Z7026,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4560 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1259 u26 26),(R (R (R (R Z5381 u36 36) u86 86) u100 100) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨Z3413,(R Z7183 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z595,Z4836,Z595,Z595⟩,⟨Z1502,(R Z5742 u126 126),Z1502,Z1502⟩,⟨(R u113 Z2533 113),Z6632,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3661,Z7347,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3976,Z7715,(R u65 Z62 65)⟩,⟨(R u79 Z786 79),(R Z5046 u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z6054 u92 92),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6921,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4272 u86 86),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5237 u36 36) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2175 106),(R Z6216 u82 82),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 Z3250 127),Z7060,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z455,Z4704,Z455,Z455⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5446,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2351,(R Z6464 u92 92),Z2351,Z2351⟩,⟨Z3467,(R (R Z7231 u82 82) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),Z4878,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5779 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z6680,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3701,Z7434,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4048 u126 126),Z7777,(R u65 Z116 65)⟩,⟨(R Z885 u26 26),(R (R (R Z5078 u36 36) u86 86) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2001,(R Z6104 u82 82),Z2001,Z2001⟩,⟨(R u127 Z3063 127),(R Z6974 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4332 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1082,(R Z5315 u86 86),Z1082,Z1082⟩,⟨Z2192,Z6256,Z2192,Z2192⟩,⟨(R u63 Z3268 63),(R Z7112 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4753,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1390 u92 92),Z5495,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6534,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3555,(R Z7258 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z688,Z4919,Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5882,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2678 120),(R Z6757 u82 82),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3745,Z7592,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R Z7662 u92 92),(R u1 Z12 1)⟩,⟨(R u15 Z735 15),Z4954,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,Z5980,Z1791,Z1791⟩,⟨(R u120 (R u118 Z2897 118) 120),(R Z6884 u82 82),(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨Z188,Z4130,Z188,Z188⟩,⟨Z966,(R (R Z5151 u36 36) u100 100),Z966,Z966⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6152,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z3118,Z7005,Z3118,Z3118⟩⟩,⟨⟨Z375,(R (R Z4516 u36 36) u100 100),Z375,Z375⟩,⟨(R u24 Z1184 24),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2261,Z6322,Z2261,Z2261⟩,⟨Z3351,Z7151,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4798 u86 86) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,(R Z5662 u126 126),Z1478,Z1478⟩,⟨Z2505,Z6588,Z2505,Z2505⟩,⟨Z3620,(R Z7287 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,Z7692,(R u65 Z34 65)⟩,⟨(R u79 Z757 79),(R Z5011 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1901 102),Z6018,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2952 113),(R Z6906 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4210,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z983 24),(R Z5202 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u106 Z2163 106),(R Z6196 u82 82),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3183,(R Z7037 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4572 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1265 90),(R Z5404 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2304,Z6428,Z2304,Z2304⟩,⟨Z3420,(R Z7192 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z609,Z4845,Z609,Z609⟩,⟨Z1509,Z5748,Z1509,Z1509⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z6636,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3668,Z7352,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3986 u86 86),Z7736,(R Z87 u82 82)⟩,⟨(R u79 Z790 79),Z5052,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1968 102),Z6066,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6933,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨Z284,(R Z4284 u86 86),Z284,Z284⟩,⟨Z1026,Z5264,Z1026,Z1026⟩,⟨(R u106 Z2179 106),(R Z6224 u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3254 127),Z7071,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4732 u126 126),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5459,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6476 u92 92),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3493,(R (R Z7235 u82 82) u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z648 79),Z4892,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5785 u36 36) u100 100) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z6708,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3716,Z7439,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4070,Z7793,(R u65 Z127 65)⟩,⟨(R Z889 u26 26),(R Z5084 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2025,(R Z6122 u92 92),Z2025,Z2025⟩,⟨Z3075,(R Z6978 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z334 79),(R Z4368 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1090 24),(R Z5323 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2203,Z6266,Z2203,Z2203⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7119,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4768 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1400,(R Z5508 u126 126),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6542,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3572,(R Z7264 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z694,Z4926,Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5914,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2712 49),(R Z6767 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3758,Z7623,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R Z7668 u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),Z4962,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1813 u100 100),Z5992,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2914 49),(R Z6889 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z192 u100 100),Z4146,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u24 Z971 24),(R (R (R Z5156 u36 36) u100 100) u126 126),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2096,Z6168,Z2096,Z2096⟩,⟨(R Z3122 u92 92),Z7011,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z397,Z4538,Z397,Z397⟩,⟨(R u24 Z1190 24),(R Z5369 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 Z2269 106),Z6338,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3359,Z7157,Z3359,Z3359⟩⟩,⟨⟨Z577,(R (R Z4803 u36 36) u100 100),Z577,Z577⟩,⟨Z1490,(R (R Z5711 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u49 Z2512 49),Z6608,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3637,(R Z7334 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z7700,(R u1 Z38 1)⟩,⟨(R u15 Z761 15),(R (R Z5017 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z6030,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u113 Z2958 113),(R Z6910 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4248,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z987 24),Z5209,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u106 Z2167 106),(R Z6202 u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3199 u54 54),(R Z7042 u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4588 u36 36) u100 100) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1274,(R (R Z5414 u86 86) u126 126),Z1274,Z1274⟩,⟨Z2327,Z6440,Z2327,Z2327⟩,⟨Z3439,(R Z7199 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R Z615 u92 92),Z4851,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1516,(R (R Z5763 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2549 49),Z6644,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3686,Z7377,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4003,Z7754,(R u1 Z91 1)⟩,⟨(R u79 Z794 79),Z5058,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,Z6074,Z1977,Z1977⟩,⟨(R u127 Z3045 127),Z6937,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4300 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1071 u86 86) u117 117),(R (R Z5271 u36 36) u100 100),(R (R Z1071 u86 86) u117 117),(R (R Z1071 u86 86) u117 117)⟩,⟨(R u106 Z2183 106),Z6236,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u127 Z3258 127),Z7078,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4738,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1344,(R (R Z5465 u36 36) u100 100),Z1344,Z1344⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6492 u92 92),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3500,(R Z7240 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z659 79),(R Z4903 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,(R Z5831 u126 126),Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6720,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3725,Z7456,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z158,Z4080,Z7804,Z158⟩,⟨Z938,Z5091,Z938,Z938⟩,⟨Z2030,Z6130,Z2030,Z2030⟩,⟨Z3085,Z6984,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z343 79),Z4440,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1135 24),(R Z5341 u86 86),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2214,Z6274,Z2214,Z2214⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7123,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4776,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,Z5603,Z1404,Z1404⟩,⟨Z2466,Z6552,Z2466,Z2466⟩,⟨Z3581,(R Z7268 u82 82),Z3581,Z3581⟩⟩,⟨⟨Z705,Z4935,Z705,Z705⟩,⟨Z1712,Z5930,Z1712,Z1712⟩,⟨Z2806,(R Z6781 u92 92),Z2806,Z2806⟩,⟨Z3762,(R Z7639 u92 92),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R Z7677 u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),Z4986,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z6000,Z1871,Z1871⟩,⟨(R u49 Z2926 49),Z6894,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4172,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z975 24),Z5178,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2108 u42 42),(R Z6176 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3127 63),Z7018,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4550 u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u24 Z1199 24),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u106 Z2280 106),Z6408,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3378,(R (R Z7176 u82 82) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z581,Z4826,Z581,Z581⟩,⟨Z1496,(R (R (R Z5716 u36 36) u100 100) u126 126),Z1496,Z1496⟩,⟨(R u49 Z2520 49),Z6618,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3644,(R Z7340 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,Z7707,(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z5034,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6038,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨Z2976,(R Z6914 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R Z269 u38 38),(R Z4264 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1006,Z5214,Z1006,Z1006⟩,⟨(R u106 Z2171 106),(R Z6208 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3237 63),(R Z7047 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4680,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1320 90),Z5439,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2344,(R Z6456 u92 92),Z2344,Z2344⟩,⟨Z3462,(R (R Z7227 u82 82) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4863 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1532 90),(R (R Z5774 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2595 49),Z6664,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3694,Z7389,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,Z7770,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5073 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1983,Z6090,Z1983,Z1983⟩,⟨(R u127 Z3056 127),Z6960,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4324,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1077 24),(R (R (R Z5276 u36 36) u100 100) u126 126),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u106 Z2187 106),(R Z6248 u92 92),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3263 127),(R Z7108 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4747,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1364,Z5484,Z1364,Z1364⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6500,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3519,(R Z7244 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z678,Z4910,Z678,Z678⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5856 u126 126),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6748 u82 82),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3735,Z7480,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4100,Z7818,(R Z167 u36 36)⟩,⟨Z948,Z5100,Z948,Z948⟩,⟨(R (R Z2054 u38 38) u56 56),Z6137,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3091,Z6988,Z3091,Z3091⟩⟩,⟨⟨Z354,(R Z4468 u126 126),Z354,Z354⟩,⟨Z1155,(R Z5350 u86 86),Z1155,Z1155⟩,⟨Z2237,Z6290,Z2237,Z2237⟩,⟨Z3320,Z7138,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z531 15),(R Z4787 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1414,(R (R Z5611 u36 36) u100 100),Z1414,Z1414⟩,⟨Z2476,Z6560,Z2476,Z2476⟩,⟨Z3596,(R Z7274 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z717,(R Z4941 u86 86),Z717,Z717⟩,⟨(R (R Z1736 u36 36) u42 42),Z5954,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6826 u92 92),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3771,(R Z7652 u92 92),Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28843 ok28843)
